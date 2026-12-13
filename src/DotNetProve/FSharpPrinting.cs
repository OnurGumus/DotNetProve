using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Resolution can find an unrelated definition with the same signature.
    // Require both the original reference and any resolved owner to match.
    static bool DefinedBy(Callee call, string assembly) =>
        call.Def is null || call.Def.M.R.IsAssembly
            && call.Def.M.R.StringComparer.Equals(call.Def.M.R.GetAssemblyDefinition().Name, assembly);

    static bool ConsoleMember(Callee call) =>
        call.ReferencedAssembly is "System.Console" or "netstandard" && DefinedBy(call, "System.Console");

    static bool FSharpMember(Callee call) =>
        call.ReferencedAssembly == "FSharp.Core" && DefinedBy(call, "FSharp.Core");

    // F# compiles a standalone printf into a format constructor, a temporary,
    // Console.Out, PrintFormat[Line]ToTextWriter and (for one value) Invoke.
    // Match the whole sequence so no user formatter or argument code is skipped.
    bool FSharpPrint(Module m, Frame frame, int literal, ref BlobReader next)
    {
        var il = next;
        if (il.RemainingBytes < 18 || il.ReadByte() != (byte)ILOpCode.Newobj || !m.IsFSharp)
            return false;

        const string unit = "Microsoft.FSharp.Core.Unit";
        const string writer = "System.IO.TextWriter";
        const string intPrinter = "Microsoft.FSharp.Core.FSharpFunc`2<Int32," + unit + ">";
        const string signature = "(" + writer + ",Microsoft.FSharp.Core.PrintfFormat`4<!!0," + writer + "," + unit + "," + unit + ">)!!0`1";
        const string printf = "Microsoft.FSharp.Core.PrintfModule::PrintFormatToTextWriter" + signature;
        const string printfn = "Microsoft.FSharp.Core.PrintfModule::PrintFormatLineToTextWriter" + signature;
        Callee Target() => world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        var ctor = Target();
        if (!FSharpMember(ctor)
            || ctor.Key != "Microsoft.FSharp.Core.PrintfFormat`5::.ctor(String)Void"
            || ctor.TypeArgs is not [var printer, writer, unit, unit, var input]
            || !(printer == unit && input == unit || printer == intPrinter && input == "Int32"))
            return false;

        // Accept plain text, %% and at most one integer conversion. In
        // particular %a, %t and %A on user-defined types can run user code.
        string format = m.R.GetUserString(MetadataTokens.UserStringHandle(literal & 0xFFFFFF));
        int count = 0;
        for (int i = 0; i < format.Length; i++)
        {
            if (format[i] != '%') continue;
            if (++i == format.Length) return false;
            if (format[i] == '%') continue;
            if (format[i] is not ('A' or 'd' or 'i')) return false;
            count++;
        }
        if (count != (printer == unit ? 0 : 1)) return false;

        // Require the compiler's unmodelled temporary.
        int Local(bool store)
        {
            var op = (ILOpCode)il.ReadByte();
            var first = store ? ILOpCode.Stloc_0 : ILOpCode.Ldloc_0;
            if (op >= first && op - first <= 3) return op - first;
            if (op == (store ? ILOpCode.Stloc_s : ILOpCode.Ldloc_s)) return il.ReadByte();
            return -1;
        }
        // FSharp.Core can reference Console.Out through the netstandard facade.
        int index = Local(true);
        if (index < 0 || index >= frame.LocalSlots.Length || frame.LocalSlots[index].StackWidth >= 0
            || il.ReadByte() != (byte)ILOpCode.Call
            || Target() is not { Key: "System.Console::get_Out()" + writer } output || !ConsoleMember(output)
            || Local(false) != index || il.RemainingBytes < 6 || il.ReadByte() != (byte)ILOpCode.Call)
            return false;
        var print = Target();
        if (!FSharpMember(print)
            || print.Key is not (printf or printfn) || print.MethodArgs is not [var result] || result != printer)
            return false;

        if (printer == intPrinter)
        {
            var load = (ILOpCode)il.ReadByte();
            if (load is not (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4
                or >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 or ILOpCode.Ldarg_s
                or >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 or ILOpCode.Ldloc_s))
                return false;
            int size = OperandSize(load);
            if (il.RemainingBytes < size + 6) return false;
            il.Offset += size;
            if (il.ReadByte() != (byte)ILOpCode.Callvirt) return false;
            var invoke = Target();
            if (!FSharpMember(invoke)
                || invoke.Key != "Microsoft.FSharp.Core.FSharpFunc`2::Invoke(!0)!1" || invoke.TypeArgs is not ["Int32", unit])
                return false;
        }
        if (il.RemainingBytes == 0 || il.ReadByte() != (byte)ILOpCode.Pop) return false;
        next = il;
        return true;
    }
}
