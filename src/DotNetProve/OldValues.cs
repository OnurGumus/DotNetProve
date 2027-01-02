using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    readonly record struct ContractInstruction(int Start, int End, int Pops, int Pushes,
        string? Contract, int[] Targets, bool Unconditional);

    // Find a single entry from which every path supplies all arguments
    // consumed by a marker. A jump to the call itself can carry the result of
    // another arm. Include its producer before accepting a zero stack depth.
    static int OperandStart(List<ContractInstruction> code, int call, int lowerBound, int arguments = 1)
    {
        int end = code[call].Start;
        var incoming = new Dictionary<int, int>();
        foreach (var x in code)
            foreach (int target in x.Targets)
                if (target > lowerBound && target <= end)
                    incoming[target] = target <= x.Start ? -1 : Math.Min(x.Start, incoming.GetValueOrDefault(target, end));

        var depth = new Dictionary<int, long> { [end] = arguments };
        int earliest = end;
        for (int i = call - 1; i >= 0 && code[i].Start >= lowerBound; i--)
        {
            var x = code[i];
            earliest = Math.Min(earliest, incoming.GetValueOrDefault(x.End, end));
            // A join must have the same stack depth along both edges.
            long need = depth.GetValueOrDefault(x.Unconditional ? x.Targets[0] : x.End, -1);
            if (x.Pops < 0 || x.Pushes < 0 || need < x.Pushes ||
                x.Targets.Any(t => t <= x.Start || depth.GetValueOrDefault(t, -1) != need))
                return -1;
            long before = need == 0 ? x.Pops : ControlFlow.PreviousDepth(need, x.Pops, x.Pushes);
            if (before == 0 && x.Start <= earliest) return x.Start;
            depth[x.Start] = before;
        }
        return -1;
    }

    // Quantifier indices exist only after the body. Mark just the operand's
    // reads so the interpreter and replay can read the arrays at entry while
    // evaluating the predicate, including its guards, in the post-state.
    HashSet<int> LambdaOldSites(Module m, BlobReader il)
    {
        var sites = new HashSet<int>();
        var code = new List<ContractInstruction>();
        bool changedArg = false;
        while (il.RemainingBytes > 0)
        {
            int pc = il.Offset;
            int op = il.ReadByte();
            if (op == 0xFE) op = 0xFE00 | il.ReadByte();
            var instruction = (ILOpCode)op;
            var operand = il;
            int[] targets = [];
            if (instruction == ILOpCode.Switch)
            {
                int n = IlDecoder.ReadSwitch(ref il, out int end);
                targets = new int[n];
                for (int i = 0; i < n; i++) targets[i] = InstructionStream.Target(end, il.ReadInt32(), il.Length);
            }
            else if (instruction.IsBranch())
            {
                int delta = instruction.GetBranchOperandSize() == 1 ? il.ReadSByte() : il.ReadInt32();
                targets = [InstructionStream.Target(il.Offset, delta, il.Length)];
            }
            else il.Offset += OperandSize(instruction);
            changedArg |= InstructionEffects.ChangesArgument(op);
            bool old = instruction == ILOpCode.Call &&
                CalleeName(m, MetadataTokens.EntityHandle(operand.ReadInt32())) == ContractType + "OldValue";
            bool allowed = IlRules.OldValueInstruction(op) || instruction is ILOpCode.Nop or ILOpCode.Switch
                or >= ILOpCode.Ceq and <= ILOpCode.Clt_un or >= ILOpCode.Br_s and <= ILOpCode.Blt_un
                || instruction == ILOpCode.Ldfld && ClosureModelled(FieldOwner(FieldName(m, operand.ReadInt32())));
            var (pops, pushes) = allowed ? StackEffect(instruction) : (-1, -1);
            code.Add(new(pc, il.Offset, pops, pushes, old ? "OldValue" : null, targets,
                instruction is ILOpCode.Br or ILOpCode.Br_s));
        }
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Contract != "OldValue") continue;
            int first = OperandStart(code, i, 0);
            if (first < 0)
                throw new Unsupported("a quantified Contract.OldValue needs a self-contained operand over arguments and captured arrays");
            for (int j = i; j >= 0 && code[j].Start >= first; j--) sites.Add(code[j].Start);
        }
        if (changedArg && sites.Count > 0)
            throw new Unsupported("a quantified Contract.OldValue in a predicate with writable arguments");
        return sites;
    }
}
