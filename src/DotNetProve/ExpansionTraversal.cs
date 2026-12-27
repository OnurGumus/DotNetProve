using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record ExpansionPlan(int Loop, int Radix, bool Swapped, bool Advances);

    sealed partial class TraversalReader
    {
        public ExpansionPlan ReadDecoder()
        {
            const string pair = "System.ValueTuple`2<String,Int32>";
            Collection(Newobj, Stack + "::.ctor()Void", pair); int stack = Bind();
            TextLiteral(""); int text = Bind();
            Literal(0); int count = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
            Input(); Load(i); Library(Callvirt, true, "System.String::get_Chars(Int32)Char"); int c = Bind();
            Load(c); Library(ILOpCode.Call, false, "System.Char::IsAsciiDigit(Char)Boolean");
            int open = Jump(Brfalse, Brfalse_s);
            Load(count); Load(c); int radix = Helper("Int32", "Int32", "Char").ReadDigit();
            Assign(count); int next = Jump(Br, Br_s);

            Target(open); Load(c); Literal('['); int close = Jump(Bne_un, Bne_un_s);
            Load(stack); Load(text); Load(count);
            Library(Newobj, true, "System.ValueTuple`2::.ctor(!0,!1)Void", "String", "Int32");
            Collection(Callvirt, Stack + "::Push(!0)Void", pair);
            TextLiteral(""); Assign(text); Literal(0); Assign(count); Back(next, Br, Br_s);

            Target(close); Load(c); Literal(']'); int letter = Jump(Bne_un, Bne_un_s);
            Load(stack); Collection(Callvirt, Stack + "::Pop()!0", pair);
            var saved = Items(2, pair);
            bool swapped = Here.LoadsLocal && Here.Local == text;
            Load(swapped ? text : saved[0]); Load(swapped ? saved[0] : text); Load(saved[1]);
            bool advances = Helper("String", "String", "String", "Int32").ReadClose();
            Assign(text); Back(next, Br, Br_s);

            Target(letter); Load(text); Load(c);
            Library(ILOpCode.Call, false, "System.Char::ToString(Char)String");
            Library(ILOpCode.Call, false, "System.String::Concat(String,String)String"); Assign(text);
            Target(next); Advance(i); Target(test); Load(i); Input(); TextLength(); Back(loop, Blt, Blt_s);
            Load(text); EndBody();
            return new(loop, radix, swapped, advances);
        }

        int ReadDigit()
        {
            Arg(0); int radix = Constant(); Op(Mul); Arg(1);
            if (Here.Code == Conv_i4) Op(Conv_i4);
            Op(Add); Literal('0');
            if (Here.Code == Conv_i4) Op(Conv_i4);
            Op(Sub); EndBody();
            return radix;
        }

        bool ReadClose()
        {
            Arg(0); TextLength(); Arg(1); TextLength(); Arg(2);
            var capacity = Helper("Int32", "Int32", "Int32", "Int32");
            capacity.Arg(0); capacity.Arg(2); capacity.Arg(1); capacity.Op(Mul); capacity.Op(Add); capacity.EndBody();
            if (Here.Code == Newarr)
            {
                if (Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "System.Char")
                    throw Bad("expected a character array");
            }
            else if (ResolveCall(ILOpCode.Call) is not { HasThis: false, ReferencedAssembly: "FSharp.Core",
                     MethodArgs: ["Char"], Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1" })
                throw Bad("expected a fresh character array");
            int buffer = Bind();
            Load(buffer); Literal(0); Arg(0);
            var append = Helper("Int32", "Char[]", "Int32", "String");
            bool advances = append.ReadAppend();
            int offset = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
            Load(buffer); Load(offset); Arg(1);
            if (Helper("Int32", "Char[]", "Int32", "String").Method != append.Method)
                throw Bad("expected the same block copy for parent and child");
            Assign(offset); Advance(i); Target(test); Load(i); Arg(2); Back(loop, Blt, Blt_s);
            Load(buffer); Library(Newobj, true, "System.String::.ctor(Char[])Void"); EndBody();
            return advances;
        }

        bool ReadAppend()
        {
            Arg(2); Library(ILOpCode.Call, false, StringAsSpan); int block = Bind();
            if (Address() != block) throw Bad("wrong block source");
            Arg(0); Arg(1);
            var slice = ResolveCall(ILOpCode.Call);
            proof.RequireFrameworkMember(slice);
            if (slice is not { HasThis: false, Key: ArrayAsSpanTail, MethodArgs: ["Char"], TypeArgs: [] })
                throw Bad("expected the destination suffix");
            Library(ILOpCode.Call, true, "System.ReadOnlySpan`1::CopyTo(System.Span`1<!0>)Void", "Char");
            Arg(1);
            bool advances = Here.Code != Ret;
            if (advances) { Arg(2); TextLength(); Op(Add); }
            EndBody();
            return advances;
        }
    }
}
