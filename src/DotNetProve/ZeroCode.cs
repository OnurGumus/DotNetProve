using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    List<Instruction>? ZeroBody(Module m, string key)
    {
        if (world.ByKey(key) is not { } fn || fn.M != m ||
            m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress is not (> 0 and var rva)) return null;
        var body = m.Pe.GetMethodBody(rva);
        return body.ExceptionRegions.IsEmpty
            ? Instructions(new Frame { Method = fn, Il = body.GetILReader() }, annotated: true) : null;
    }

    // Read a recognized SDK method in order. Require branch destinations,
    // member identities and the end of the body as well as the opcodes.
    class ZeroCode(Proof proof, Module m, string method, string feature)
    {
        readonly List<Instruction>? code = proof.ZeroBody(m, method);
        int pos;
        Unsupported Bad() => new("unrecognized Zero " + feature + " in " + method + " at instruction " + pos);
        public bool NextIs(ILOpCode op) => code != null && pos < code.Count && code[pos].Code == op;
        public int Pc => code != null && pos < code.Count ? code[pos].Pc : throw Bad();
        public void At(int target) { if (Pc != target) throw Bad(); }
        public void End() { if (code == null || pos != code.Count) throw Bad(); }
        Instruction Take(ILOpCode op)
        {
            if (code == null || pos >= code.Count || code[pos].Code != op) throw Bad();
            return code[pos++];
        }
        public void Ops(params ILOpCode[] ops) { foreach (var op in ops) Take(op); }
        public int Jump(ILOpCode op) => Take(op).Target;
        public void Back(ILOpCode op, int target) { if (Jump(op) != target) throw Bad(); }
        public void Operand(ILOpCode op, long operand) { if (Take(op).RawOperand != operand) throw Bad(); }
        public void Field(ILOpCode op, string field)
        {
            var h = MetadataTokens.EntityHandle(Take(op).Operand);
            if (h.Kind is not (HandleKind.FieldDefinition or HandleKind.MemberReference) ||
                FieldName(m, MetadataTokens.GetToken(h)) != field) throw Bad();
        }
        public void Invoke(string key, ILOpCode op = Call, string? argument = null, string? ownerArgument = null)
        {
            var callee = proof.world.Resolve(m, MetadataTokens.EntityHandle(Take(op).Operand));
            if (callee.Key != key || callee.Def?.M != m ||
                ownerArgument != null && (callee.TypeArgs is not [var owner] || owner != ownerArgument) ||
                (argument == null ? callee.MethodArgs.Length != 0 : callee.MethodArgs is not [var type] || type != argument))
                throw Bad();
        }
        public void Core(string key, params string[] arguments) => CoreCall(Call, key, arguments);
        public void CoreCall(ILOpCode op, string key, params string[] arguments)
        {
            var callee = proof.world.Resolve(m, MetadataTokens.EntityHandle(Take(op).Operand));
            if (callee.Key != key || callee.Def?.M != proof.world.Types["System.Object"]?.M ||
                !callee.MethodArgs.SequenceEqual(arguments)) throw Bad();
        }
        public void Indirect(string result, params string[] parameters)
        {
            var h = MetadataTokens.EntityHandle(Take(Calli).Operand);
            if (h.Kind != HandleKind.StandaloneSignature) throw Bad();
            var sig = m.R.GetStandaloneSignature((StandaloneSignatureHandle)h).DecodeMethodSignature(new TypeText(m), null);
            if (sig.Header.IsInstance || sig.Header.CallingConvention != SignatureCallingConvention.Default ||
                sig.Header.IsGeneric || !sig.ParameterTypes.SequenceEqual(parameters) || sig.ReturnType != result) throw Bad();
        }
        public void Word() => Type(Sizeof, "System.IntPtr");
        public void Type(ILOpCode op, string type)
        {
            if (m.TypeName(MetadataTokens.EntityHandle(Take(op).Operand)) != type) throw Bad();
        }
    }
}
