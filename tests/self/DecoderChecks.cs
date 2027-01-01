using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;

static class DecoderChecks
{
    sealed class Sample
    {
        public Sample() { }
        public Sample(int value) => Value = value;
        public int Value { get; }
    }

    // Corrupt only a temporary copy, so the CLI must identify which
    // overload ends with a truncated two-byte opcode.
    public static void WriteInvalidConstructors(string destination)
    {
        var ctor = typeof(Sample).GetConstructor([typeof(int)]);
        byte[] image = File.ReadAllBytes(typeof(Sample).Assembly.Location);
        using var pe = new PEReader(new MemoryStream(image, writable: false));
        var handle = (MethodDefinitionHandle)MetadataTokens.EntityHandle(ctor.MetadataToken);
        int rva = pe.GetMetadataReader().GetMethodDefinition(handle).RelativeVirtualAddress;
        var section = pe.PEHeaders.SectionHeaders[pe.PEHeaders.GetContainingSectionIndex(rva)];
        int header = section.PointerToRawData + rva - section.VirtualAddress;
        int start = header + ((image[header] & 3) == 2 ? 1 : (image[header + 1] >> 4) * 4);
        int last = start + pe.GetMethodBody(rva).GetILReader().Length - 1;
        if (image[last] != 0x2a) throw new Exception("Expected a final ret in Sample(int)");
        image[last] = 0xfe;
        File.WriteAllBytes(destination, image);

        // The instance constructor has this and one explicit argument.
        image[last] = 0x2a;
        if (image[start] != (byte)ILOpCode.Ldarg_0) throw new Exception("Expected a receiver load");
        image[start] = (byte)ILOpCode.Ldarg_2;
        File.WriteAllBytes(Path.ChangeExtension(destination, "slot.dll"), image);
    }

    // One assembly per invalid case so each diagnostic is exercised
    // through the CLI. The control reads the last valid slot in each body.
    public static void WriteSlotFixtures(string destination)
    {
        foreach (string test in new[] { "valid", "generic", "empty", "locals" })
        {
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Slots"), typeof(object).Assembly);
            var type = assembly.DefineDynamicModule("Slots").DefineType("SlotCases",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            const MethodAttributes flags = MethodAttributes.Public | MethodAttributes.Static;

            // One type parameter, two ordinary parameters.
            var generic = type.DefineMethod("Generic", flags, typeof(int), [typeof(int), typeof(int)]);
            generic.DefineGenericParameters("T");
            var il = generic.GetILGenerator();
            il.Emit(test == "generic" ? OpCodes.Ldarg_2 : OpCodes.Ldarg_1);
            il.Emit(OpCodes.Ret);

            il = type.DefineMethod("Empty", flags, typeof(int), Type.EmptyTypes).GetILGenerator();
            il.Emit(test == "empty" ? OpCodes.Ldloc_0 : OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ret);

            il = type.DefineMethod("Locals", flags, typeof(int), Type.EmptyTypes).GetILGenerator();
            il.DeclareLocal(typeof(int));
            il.DeclareLocal(typeof(int));
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Stloc_1);
            il.Emit(test == "locals" ? OpCodes.Ldloc_2 : OpCodes.Ldloc_1);
            il.Emit(OpCodes.Ret);

            type.CreateType();
            string path = Path.ChangeExtension(destination, test + ".dll");
            assembly.Save(path);
            if (test != "valid") continue;
            using var pe = new PEReader(File.OpenRead(path));
            var metadata = pe.GetMetadataReader();
            foreach (var handle in metadata.MethodDefinitions)
            {
                var method = metadata.GetMethodDefinition(handle);
                IlDecoder.ValidateBody(metadata, method, pe.GetMethodBody(method.RelativeVirtualAddress));
            }
        }
    }

    static HashSet<int> Decode(byte[] bytes)
    {
        using var image = new PEReader(ImmutableArray.CreateRange(bytes));
        return IlDecoder.BranchTargets(image.GetEntireImage().GetReader());
    }

    static void Reject(params byte[] bytes)
    {
        try { Decode(bytes); }
        catch (BadImageFormatException) { return; }
        throw new Exception($"Accepted invalid IL {Convert.ToHexString(bytes)}");
    }

    static void CheckSlots(OpCode code)
    {
        int op = (ushort)code.Value;
        string[] parts = code.Name.Split('.');
        bool load = parts[0] == "ldloc";
        bool store = parts[0] == "stloc";
        bool local = load || store || parts[0] == "ldloca";
        bool argument = parts[0] == "ldarg";
        bool anyArgument = argument || parts[0] is "starg" or "ldarga";
        if (IlOperands.LoadsLocal(op) != load || IlOperands.StoresLocal(op) != store)
            throw new Exception($"Wrong local access for {code}");

        // The suffix encodes either a fixed slot or a short operand.
        // Unrelated operations must leave the reader at its original offset.
        int width = code.OperandType switch
        {
            OperandType.InlineVar => 2, OperandType.ShortInlineVar => 1, _ => 0
        };
        if (InstructionStream.LocalBytes(op) != (local ? width : -1) ||
            InstructionStream.LocalAction((ushort)op) != (load ? 1 : store ? -1 : 0) ||
            InstructionStream.IsArgument((ushort)op) != anyArgument)
            throw new Exception($"Wrong slot access for {code}");
        foreach (int operand in new[] { 0, 1, 3, 4, 127, 128, 255, 256, 32767, 32768, 65535 })
        {
            if (width == 1 && operand > 255) continue;
            int index = parts.Length == 2 && int.TryParse(parts[1], out int n) ? n : operand;
            if (IlOperands.ArgumentLoad(op, operand) != (argument ? index : -1) ||
                IlOperands.ArgumentIndex(op, operand) != (anyArgument ? index : -1) ||
                IlOperands.LocalIndex(op, operand) != (local ? index : -1) ||
                InstructionStream.Argument((ushort)op, operand) != (argument ? index : -1) ||
                InstructionStream.Local((ushort)op, operand) != (local ? index : -1))
                throw new Exception($"Wrong slot for {code} with operand {operand}");

            // Use the actual encoded index and a distinct valid index.
            // Replacing the saved awaiter must stop the spill scan.
            if (local || argument)
            {
                int arg = argument ? index : -1;
                int slot = local ? index : -1;
                bool machine = arg == 0 || parts[0] == "ldloca";
                if (!InstructionEffects.AsyncSetup(op, arg, slot) ||
                    ScheduleSteps.SpillTarget(false, arg, op) ||
                    ScheduleSteps.SpillTarget(true, arg, op) != machine)
                    throw new Exception($"Wrong async machine slot for {code} with operand {operand}");
                foreach (int saved in new[] { index, index ^ 1 })
                {
                    if (ScheduleSteps.AwaiterAddress(op, slot, saved) != (parts[0] == "ldloca" && index == saved) ||
                        InstructionEffects.AwaitSpill(op, store, slot, saved, arg) != (arg == 0 || store && index != saved))
                        throw new Exception($"Wrong awaiter access for {code} with operand {operand} and saved slot {saved}");
                }
            }

            using var image = new PEReader(ImmutableArray.Create((byte)operand, (byte)(operand >> 8), (byte)0x2a));
            var il = image.GetEntireImage().GetReader();
            if (IlDecoder.ReadLocal(op, ref il) != (local ? index : -1) || il.Offset != (local ? width : 0))
                throw new Exception($"Wrong local read for {code} with operand {operand}");
            if (local || anyArgument)
            {
                // A frame with index + 1 entries admits this slot. Removing
                // the last entry must reject exactly the same instruction.
                var bytes = new byte[code.Size + width + 1];
                if (code.Size == 2) bytes[0] = 0xfe;
                bytes[code.Size - 1] = (byte)op;
                if (width > 0) bytes[code.Size] = (byte)operand;
                if (width == 2) bytes[code.Size + 1] = (byte)(operand >> 8);
                bytes[^1] = 0x2a;
                using var body = new PEReader(ImmutableArray.CreateRange(bytes));
                var reader = body.GetEntireImage().GetReader();
                IlDecoder.BranchTargets(reader, local ? (0, index + 1) : (index + 1, 0));
                try { IlDecoder.BranchTargets(reader, local ? (0, index) : (index, 0)); }
                catch (BadImageFormatException error) when (error.Message.Contains(
                    $"invalid {(local ? "local" : "argument")} {index} at IL_0000")) { continue; }
                throw new Exception($"Accepted undeclared slot {index} for {code}");
            }
        }
    }

    // Classify the runtime's mnemonics and operand kinds independently
    // of the prover's numeric ranges and System.Reflection.Metadata enum.
    static void CheckEffects(OpCode code)
    {
        int op = (ushort)code.Value;
        string name = code.Name!;
        string family = name.Split('.')[0];
        bool field = code.OperandType == OperandType.InlineField;
        bool method = code.OperandType == OperandType.InlineMethod;
        bool pointer = name is "ldftn" or "ldvirtftn";
        bool instance = field && code.StackBehaviourPop != StackBehaviour.Pop0 && name != "stsfld";
        bool write = family is "starg" or "stfld" or "stsfld" or "stelem" or "stind" or "stobj"
            or "cpobj" or "initobj" or "cpblk" or "initblk";
        if (InstructionEffects.InstanceField(op) != instance ||
            InstructionEffects.FieldMutation(op) != (instance && name != "ldfld") ||
            InstructionEffects.InteriorAddress(op) != (name is "ldflda" or "ldsflda" or "ldelema") ||
            InstructionEffects.MethodPointer(op) != pointer ||
            InstructionEffects.ReferencesMethod(op) != (method && name is not ("jmp" or "ldvirtftn")) ||
            InstructionEffects.RecoversCapture(op) != (name is "castclass" or "isinst" or "unbox.any") ||
            InstructionEffects.ReadsThroughPointer(op) != (family is "ldind" or "ldobj") ||
            InstructionEffects.ContractWrite(op) != write ||
            InstructionEffects.DroppedOrThrown(op) != (code.FlowControl == FlowControl.Throw || name == "pop") ||
            InstructionEffects.FinallyTransfer(op) != (family is "leave" or "endfinally") ||
            InstructionEffects.FoldControl(op) != (family is "switch" or "ret" or "ldarga") ||
            InstructionEffects.MayUseComparer(op) != (name is "ldarg" or "ldarg.s" or "ldarga" or "ldarga.s" or "jmp" or "calli"))
            throw new Exception($"Wrong instruction effect for {code}");
    }

    public static void Run()
    {
        // The runtime's operand descriptions are independent of both the
        // named opcode switch and the numeric ranges in its contract.
        var codes = typeof(OpCodes).GetFields().Select(f => f.GetValue(null)).OfType<OpCode>()
            .ToDictionary(op => (ushort)op.Value);
        foreach (var op in codes.Values) CheckSlots(op);
        foreach (var code in Enum.GetValues<ILOpCode>())
        {
            var op = codes[(ushort)code];
            CheckEffects(op);
            int width = op.OperandType switch
            {
                OperandType.InlineNone => 0,
                OperandType.ShortInlineBrTarget or OperandType.ShortInlineI or OperandType.ShortInlineVar => 1,
                OperandType.InlineVar => 2,
                OperandType.InlineI8 or OperandType.InlineR => 8,
                OperandType.InlineSwitch => IlOperands.SwitchSize(0),
                OperandType.InlineBrTarget or OperandType.InlineField or OperandType.InlineI or OperandType.InlineMethod
                    or OperandType.InlineSig or OperandType.InlineString or OperandType.InlineTok or OperandType.InlineType
                    or OperandType.ShortInlineR => 4,
                _ => throw new Exception($"Unhandled operand of {op}")
            };
            if (code != ILOpCode.Switch && DecodeRules.FixedOperandSize((int)code) != width)
                throw new Exception($"Wrong operand size for {op}");
            if (InstructionStream.Operand((ushort)code) != (code == ILOpCode.Switch ? -1 : width) ||
                InstructionStream.Next(0, (ushort)code, 0, op.Size + width) != op.Size + width)
                throw new Exception($"Wrong instruction boundary for {op}");
            var bytes = new byte[op.Size + width + 1];
            if (op.Size == 2) bytes[0] = 0xfe;
            bytes[op.Size - 1] = (byte)op.Value;
            bytes[^1] = 0x2a;
            var targets = Decode(bytes);
            bool branch = op.OperandType is OperandType.InlineBrTarget or OperandType.ShortInlineBrTarget;
            if (IlRules.DirectBranch((int)code) != branch ||
                IlRules.Prefix((int)code) != (op.OpCodeType == OpCodeType.Prefix))
                throw new Exception($"Wrong branch or prefix classification for {op}");
            if (!targets.SetEquals(branch ? [bytes.Length - 1] : Array.Empty<int>()))
                throw new Exception($"Wrong branch target for {op}");
            for (int n = 1; n < bytes.Length - 1; n++)
                Reject(bytes[..n]);
        }

        Reject();
        Reject(0x17);                               // missing return
        Reject(0x16, 0x2d, 0xfd);                   // conditional fallthrough
        Reject(0x16, 0x45, 0, 0, 0, 0);             // switch default falls off
        Reject(0xfe);
        Reject(0x24);
        Reject(0xfe, 0xff);
        Reject(0xfe, 0x13);                         // dangling volatile.
        Reject(0x2b, 0);                            // one past the end
        Reject(0x2b, 0xfd, 0x2a);                   // before the beginning
        Reject(0x38, 0xfc, 0xff, 0xff, 0xff, 0x2a); // inside a branch operand
        Reject(0x2b, 2, 0xfe, 0x13, 0x4a, 0x2a);   // after a prefix
        Reject(0x45, 1, 0, 0, 0, 0, 0, 0);          // incomplete table
        Reject(0x45, 0, 0, 0, 0x40, 0x2a);          // count times four wraps
        Reject(0x45, 0xff, 0xff, 0xff, 0xff, 0x2a);
        Reject(0x45, 1, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0x2a);
        if (!Decode([0x2b, 0xfe]).SetEquals([0]) ||
            !Decode([0x2b, 0, 0xfe, 0x13, 0x4a, 0x2a]).SetEquals([2]) ||
            !Decode([0, 0x45, 2, 0, 0, 0, 0xf2, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0x2a]).SetEquals([0, 14]))
            throw new Exception("Wrong relative branch base");
        // The switch above ends at 14. Its backward edge is valid IL,
        // but a forward-only fold must reject it. Byte 15 is past the ret.
        if (InstructionStream.FoldTarget(14, -14, 15) != -1 ||
            InstructionStream.FoldTarget(14, 0, 15) != 14 ||
            InstructionStream.FoldTarget(14, 1, 15) != -1 ||
            InstructionStream.ValidTarget(15, 15))
            throw new Exception("Wrong switch target boundary");
        if (IlOperands.SwitchSize(536870910) != 2147483644 || IlOperands.SwitchSize(536870911) != -1 ||
            ControlFlow.BranchTarget(1, int.MaxValue, int.MaxValue) != -1 ||
            ControlFlow.BranchTarget(int.MaxValue, int.MinValue, int.MaxValue) != -1 ||
            IlOperands.InstructionEnd(int.MaxValue, 2, 0, int.MaxValue) != -1)
            throw new Exception("Wrong decoder bounds");
        Console.WriteLine("ok   self IL decoder");
    }
}
