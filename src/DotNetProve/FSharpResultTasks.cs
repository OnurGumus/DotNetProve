using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    static bool IsResultTask(string type) => type.StartsWith(TaskType + "`1<" + ResultType + "<", StringComparison.Ordinal);

    // Inline F# task expressions put the child's kickoff inside the parent's
    // MoveNext. Accept only field/local captures and the compiler's exact
    // Create / Start / get_Task sequence, followed by the parent's await.
    bool NestedResultTask(Activation parent, State st, BodyChecks checks, out List<Return> tasks, out int end)
    {
        tasks = [];
        end = 0;
        var m = parent.Code.Frame.Method.M;
        string type = m.TypeName(MetadataTokens.EntityHandle(parent.Next.Operand));
        if (!world.Types.TryGetValue(type, out var definition) || definition is not var (module, handle) || module != m)
            return false;
        var td = m.R.GetTypeDefinition(handle);
        if (!td.GetInterfaceImplementations().Any(h =>
            m.TypeName(m.R.GetInterfaceImplementation(h).Interface) == CompilerServices + "IAsyncStateMachine"))
            return false;
        Unsupported Invalid() => new("unsupported nested F# task kickoff in " + type);
        var code = parent.Code.Instructions;
        int pc = parent.Next.End;
        Instruction Read()
        {
            if (!code.TryGetValue(pc, out var x)) throw Invalid();
            pc = x.End;
            return x;
        }
        string Field(Instruction x, ILOpCode op) => x.Code == op ? FieldName(m, x.Operand) : throw Invalid();
        Callee BuilderMethod(string name)
        {
            var x = Read();
            if (x.Code != ILOpCode.Call) throw Invalid();
            var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            return BuilderCall(call, name) ? call : throw Invalid();
        }
        if (TakeAsync(st) is not { Smt: "async local", Held: { } local } ||
            Read() is not { Code: ILOpCode.Ldloca_s or ILOpCode.Ldloca } address || address.Local != local.Index ||
            Read() is not { StoresLocal: true } alias) throw Invalid();
        void Receiver()
        {
            if (Read() is not { LoadsLocal: true } load || load.Local != alias.Local) throw Invalid();
        }
        void Data()
        {
            if (Field(Read(), ILOpCode.Ldflda) != type + "::Data") throw Invalid();
        }
        var captures = new Dictionary<string, int>();
        var values = new List<Val>();
        while (true)
        {
            Receiver();
            if (code[pc].Code == ILOpCode.Ldflda) break;
            var load = Read();
            Val value;
            if (load.LoadsLocal && load.Local != alias.Local && load.Local != local.Index)
                value = Use(st.Locals[load.Local]);
            else if (load.Argument == 0 && parent.Machine!.Fields.TryGetValue(Field(Read(), ILOpCode.Ldfld), out var captured))
                value = captured;
            else throw Invalid();
            string field = Field(Read(), ILOpCode.Stfld);
            if (FieldOwner(field) != type || !captures.TryAdd(field, values.Count)) throw Invalid();
            values.Add(value);
        }
        Data();
        var create = BuilderMethod("Create");
        if (create.TypeArgs is not [var result] || OpenName(result) != ResultType) throw Invalid();
        string builder = Field(Read(), ILOpCode.Stfld);
        if (!TaskDataField(builder) || !builder.EndsWith("::MethodBuilder", StringComparison.Ordinal)) throw Invalid();
        void BuilderAddress()
        {
            Receiver();
            Data();
            if (Field(Read(), ILOpCode.Ldflda) != builder) throw Invalid();
        }
        BuilderAddress();
        Receiver();
        var start = BuilderMethod("Start");
        if (start.MethodArgs is not [var started] || started != type || !start.TypeArgs.SequenceEqual(create.TypeArgs))
            throw Invalid();
        BuilderAddress();
        if (!BuilderMethod("get_Task").TypeArgs.SequenceEqual(create.TypeArgs)) throw Invalid();
        if (!FSharpTaskAwait(parent, code[pc])) throw Invalid();
        end = pc;
        MoveNextBody(m, td, out var frame, out var instructions);
        if (_calls.Count >= MaxDepth || _calls.Contains(frame.Method.Key)) throw Invalid();
        var body = new AsyncBody(type, captures.Count, captures);
        tasks = RunTaskBody(frame.Method, TaskType + "`1<" + result + ">", values.ToArray(), st.Path, st.Mem,
            checks, root: false, managed: true, frame, instructions, body,
            trackPoints: parent.Code.Frame.TracksAt(parent.Next.Pc));
        return true;
    }
}
