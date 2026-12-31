using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    // Advice is never fed into the solver, a callee summary or an edit.
    sealed record Advice(string Level, string Text, string? Spec = null);

    // A direct input, literal or a fact about the value if it is returned.
    // Unknown instructions and control-flow joins discard provenance.
    readonly record struct HintValue(int? Parameter = null, int? Literal = null,
        int? Min = null, int? Max = null, string? Relation = null, string? ArrayLength = null)
    {
        public int Arg => Parameter ?? -1;
    }

    List<Advice> SafetyHints(MethodRef method, bool incomplete, bool includeNullChecks)
    {
        const int maxHints = 8;
        var hints = new List<Advice>();
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        var names = md.GetParameters().Select(m.R.GetParameter).Where(p => p.SequenceNumber > 0)
            .ToDictionary(p => p.SequenceNumber - 1, p => m.R.GetString(p.Name));
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        var code = Instructions(new Frame { Method = method, Il = il }, annotated: true) ?? throw new Unsupported("unrecognized control flow");
        bool fs = m.IsFSharp;
        string ne = fs ? "<>" : "!=", eq = fs ? "=" : "==";
        string? Type(int arg) => (uint)arg < sig.ParameterTypes.Length ? sig.ParameterTypes[arg] : null;
        string? Name(int arg) => names.TryGetValue(arg, out var name) &&
            Regex.IsMatch(name, @"\A[A-Za-z_][A-Za-z_0-9]{0,79}\z") ? SourceName(name, fs) : null;
        string? Number(HintValue value) => value.Literal?.ToString(System.Globalization.CultureInfo.InvariantCulture)
            ?? (Type(value.Arg) == "Int32" ? Name(value.Arg) : null);
        void Suggest(string kind, string condition)
        {
            var hint = new Advice("Suggested", $"Contract.{kind}({condition})" + (fs ? "" : ";"));
            if (hints.Count < maxHints && !hints.Contains(hint)) hints.Add(hint);
        }
        void Require(string condition) => Suggest("Requires", condition);
        bool NeedsGuard(int arg)
        {
            if (Type(arg) is not string type || type.StartsWith("System.Span`1<") || type.StartsWith("System.ReadOnlySpan`1<"))
                return false;
            // The proof engine does not model every generic list type. The
            // indexers recognized below all belong to reference types.
            if (type.StartsWith("System.Collections.Generic.")) return m.Nullness(method.H, arg + 1) != 1;
            return !DeclaredNonNull(method, arg + 1, type);
        }
        void NonNull(int arg)
        {
            if (!includeNullChecks || Name(arg) is not string name || !NeedsGuard(arg) || Type(arg) is not string type) return;
            if (type is "String" or "Object" || type.EndsWith("[]") ||
                world.Types.TryGetValue(type, out var d) && d is var (module, handle)
                && !IsValueType(module, module.R.GetTypeDefinition(handle)))
                Require(fs ? $"not (isNull {name})" : $"{name} != null");
        }

        // Guard the collection before using Length or Count, even when standalone
        // null hints are disabled. Never leave just the guard at the hint limit.
        bool conditional = false;
        var inspected = new HashSet<int>();
        void Bounds(int arg, string member, HintValue index, bool allowEnd = false, HintValue? count = null)
        {
            if (conditional || inspected.Contains(arg)) return;
            if (Name(arg) is not string a || Number(index) is not string i ||
                count is { } n && Number(n) == null || index.Literal < 0 || count?.Literal < 0) return;
            if (index.Literal == 0 && count == null && allowEnd) return;
            if (NeedsGuard(arg))
            {
                if (hints.Count >= maxHints - 1) return;
                Require(fs ? $"not (isNull {a})" : $"{a} != null");
            }
            string start = index.Literal == null ? $"{i} >= 0 && " : "";
            if (count is { } length)
            {
                string len = Number(length)!;
                string positive = length.Literal == null ? $"{len} >= 0 && " : "";
                string remaining = index.Literal == 0 ? "" : $" - {i}";
                Require($"{start}{positive}{len} <= {a}.{member}{remaining}");
            }
            else if (index.Literal != null)
                Require($"{a}.{member} {(allowEnd ? ">=" : ">")} {i}");
            else
                Require($"{start}{i} {(allowEnd ? "<=" : "<")} {a}.{member}");
        }

        var returns = new List<HintValue>();
        int helpers = 0;
        HintValue Call(Callee target, HintValue receiver, HintValue[] args, bool root)
        {
            string key = Short(target.Key);
            int obj = receiver.Arg;
            string? a = Name(obj);
            if (key is "System.String::StartsWith" or "System.String::get_Length" && obj >= 0)
                inspected.Add(obj);
            if (key == "System.String::get_Chars" && args.Length == 1)
                Bounds(obj, "Length", args[0]);
            if (key is "System.String::Substring" or "System.Span`1::Slice" or "System.ReadOnlySpan`1::Slice"
                && args.Length is 1 or 2)
                Bounds(obj, "Length", args[0], true, args.Length == 2 ? args[1] : null);
            if (key == "System.MemoryExtensions::AsSpan" && args.Length is 2 or 3 &&
                (Type(args[0].Arg) == "String" || Type(args[0].Arg)?.EndsWith("[]") == true))
                Bounds(args[0].Arg, "Length", args[1], true, args.Length == 3 ? args[2] : null);
            if (key == "System.Array::Copy" && args.Length == 3)
            {
                Bounds(args[0].Arg, "Length", args[2], true);
                Bounds(args[1].Arg, "Length", args[2], true);
            }
            if (key == "System.Array::Clear" && args.Length == 3)
                Bounds(args[0].Arg, "Length", args[1], true, args[2]);
            string owner = key.Split("::")[0];
            string member = MethodName(target.Key);
            if (owner is "System.Collections.Generic.List`1" or "System.Collections.Generic.IList`1"
                or "System.Collections.Generic.IReadOnlyList`1" or "System.Collections.Generic.ICollection`1"
                or "System.Collections.Generic.IReadOnlyCollection`1")
            {
                if (args.Length > 0 && member is "get_Item" or "set_Item" or "RemoveAt" or "Insert")
                    Bounds(obj, "Count", args[0], member == "Insert");
                if (args.Length == 2 && member is "GetRange" or "RemoveRange")
                    Bounds(obj, "Count", args[0], true, args[1]);
                if (member == "get_Count") return Length(obj, "Count");
                if (member == "IndexOf") return new(Min: -1, Relation: a != null && !NeedsGuard(obj) ? $"< {a}.Count" : null);
            }
            if (key == "System.String::get_Length") return Length(obj, "Length");
            if (key == "System.String::IndexOf") return new(Min: -1, Relation: a != null && !NeedsGuard(obj) ? $"<= {a}.Length" : null);
            if (target.Key == "System.Math::Clamp(Int32,Int32,Int32)Int32" &&
                Number(args[1]) is string low && Number(args[2]) is string high)
            {
                if (args[1].Arg >= 0 || args[2].Arg >= 0) Require($"{low} <= {high}");
                return new(Relation: $">= {low} && Contract.Result<int>() <= {high}");
            }
            if (key is "System.Math::Min" or "System.Math::Max" && args.Length == 2 &&
                Number(args[0]) is string x && Number(args[1]) is string y)
            {
                string op = member == "Min" ? "<=" : ">=";
                return new(Relation: $"{op} {x} && Contract.Result<int>() {op} {y}");
            }
            if (owner == "System.ArgumentOutOfRangeException" && args.Length > 0 && Name(args[0].Arg) is string value
                && Type(args[0].Arg) == "Int32")
            {
                if (member == "ThrowIfNegative") Require($"{value} >= 0");
                if (member == "ThrowIfNegativeOrZero") Require($"{value} > 0");
                if (args.Length >= 2 && Number(args[1]) is string limit)
                {
                    string? op = member switch
                    {
                        "ThrowIfLessThan" => ">=", "ThrowIfGreaterThan" => "<=",
                        "ThrowIfLessThanOrEqual" => ">", "ThrowIfGreaterThanOrEqual" => "<", _ => null
                    };
                    if (op != null) Require($"{value} {op} {limit}");
                }
            }
            // Follow one local call edge only. Map actual arguments by position,
            // including reordered arguments, never by substituting source text.
            if (root && !conditional && helpers < 8 && target.Def is { } callee && callee != method && callee.M == m &&
                args.Any(v => v.Arg >= 0) && !Overridable(callee) && target.MethodArgs.Length == 0)
            {
                var def = m.R.GetMethodDefinition(callee.H);
                if (def.RelativeVirtualAddress != 0)
                {
                    var body = m.Pe.GetMethodBody(def.RelativeVirtualAddress).GetILReader();
                    if (body.Length <= 256)
                    {
                        helpers++;
                        try
                        {
                            var nested = Instructions(new Frame { Method = callee, Il = body }, annotated: true) ?? throw new Unsupported("unrecognized control flow");
                            // A conditional helper can protect a dereference or
                            // accept inputs for which it never calls its own helper.
                            if (!nested.Any(i => i.Target >= 0))
                                Scan(nested, target.HasThis ? [receiver, .. args] : args);
                        }
                        catch (Unsupported) { /* Keep independent hints from the caller. */ }
                    }
                }
            }
            return default;
        }

        HintValue Length(int arg, string member)
            => new(Min: 0, Relation: Name(arg) is string name && !NeedsGuard(arg) ? $"{eq} {name}.{member}" : null);

        void Scan(List<Instruction> body, HintValue[]? actual)
        {
            var assigned = new HashSet<int>();
            var stack = new Stack<HintValue>();
            var locals = new Dictionary<int, HintValue>();
            var targets = body.Where(i => i.Target >= 0).Select(i => i.Target).ToHashSet();
            HintValue Pop() => stack.TryPop(out var v) ? v : default;
            int skippedUntil = -1;
            foreach (var op in body)
            {
                // A forward conditional jump over an access often means
                // the method already handles the short or missing input.
                if (op.Target > op.Pc && op.Code is not (ILOpCode.Br or ILOpCode.Br_s))
                    skippedUntil = Math.Max(skippedUntil, op.Target);
                conditional = op.Pc < skippedUntil;
                if (targets.Contains(op.Pc)) { stack.Clear(); locals.Clear(); }
                if (op.Argument >= 0)
                {
                    stack.Push(assigned.Contains(op.Argument) ? default : actual == null ? new(Parameter: op.Argument - (sig.Header.IsInstance ? 1 : 0))
                        : op.Argument < actual.Length ? actual[op.Argument] : default);
                    continue;
                }
                if (op.LoadsLocal) { stack.Push(locals.GetValueOrDefault(op.Local)); continue; }
                if (op.StoresLocal) { locals[op.Local] = Pop(); continue; }
                switch (op.Code)
                {
                    case ILOpCode.Nop: case ILOpCode.Conv_i4: case ILOpCode.Tail: break;
                    case ILOpCode.Dup: stack.Push(stack.TryPeek(out var top) ? top : default); break;
                    case ILOpCode.Pop: Pop(); break;
                    case ILOpCode.Starg: case ILOpCode.Starg_s:
                        assigned.Add(op.Operand);
                        Pop();
                        break;
                    case ILOpCode.Ldarga: case ILOpCode.Ldarga_s:
                        assigned.Add(op.Operand);
                        stack.Push(default);
                        break;
                    case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4:
                        int k = InstructionEffects.IntegerLiteral((int)op.Code, op.Operand);
                        stack.Push(new(Literal: k, Min: k, Max: k));
                        break;
                    case ILOpCode.Ldstr: case ILOpCode.Ldnull:
                    case >= ILOpCode.Ldc_i8 and <= ILOpCode.Ldc_r8:
                        stack.Push(default);
                        break;
                    case ILOpCode.Ldlen: case ILOpCode.Ldfld: case ILOpCode.Ldflda:
                        int obj = Pop().Arg;
                        NonNull(obj);
                        if (op.Code == ILOpCode.Ldlen && obj >= 0) inspected.Add(obj);
                        stack.Push(op.Code == ILOpCode.Ldlen ? Length(obj, "Length") : default);
                        break;
                    case ILOpCode.Stfld:
                        Pop();
                        NonNull(Pop().Arg);
                        break;
                    case ILOpCode.Newarr:
                        var size = Pop();
                        if (!conditional && Number(size) is string n && size.Arg >= 0) Require($"{n} >= 0");
                        stack.Push(new(ArrayLength: Number(size)));
                        break;
                    case ILOpCode.Add: case ILOpCode.Sub: case ILOpCode.Mul: case ILOpCode.And:
                        var b = Pop();
                        var a = Pop();
                        stack.Push(op.Code == ILOpCode.And && (b.Literal ?? a.Literal) is >= 0 and int mask
                            ? new(Min: 0, Max: mask) : default);
                        break;
                    case ILOpCode.Call: case ILOpCode.Callvirt: case ILOpCode.Newobj:
                        var target = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
                        var args = new HintValue[target.Sig.ParameterTypes.Length];
                        for (int j = args.Length - 1; j >= 0; j--) args[j] = Pop();
                        var receiver = target.HasThis && op.Code != ILOpCode.Newobj ? Pop() : default;
                        if (target.HasThis) NonNull(receiver.Arg);
                        var value = Call(target, receiver, args, actual == null);
                        if (target.Sig.ReturnType != "Void" || op.Code == ILOpCode.Newobj) stack.Push(value);
                        break;
                    case >= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref: case ILOpCode.Stelem:
                    case >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref: case ILOpCode.Ldelem: case ILOpCode.Ldelema:
                        bool store = op.Code is >= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref or ILOpCode.Stelem;
                        if (store) Pop();
                        var index = Pop();
                        int array = Pop().Arg;
                        if (Type(array)?.EndsWith("[]") == true && Number(index) != null)
                            Bounds(array, "Length", index);
                        else NonNull(array);
                        if (!store) stack.Push(default);
                        break;
                    case ILOpCode.Div: case ILOpCode.Div_un: case ILOpCode.Rem: case ILOpCode.Rem_un:
                        int divisor = Pop().Arg, dividend = Pop().Arg;
                        if (Type(divisor) is "Int32" or "Int64" && Name(divisor) is string y)
                        {
                            string suffix = Type(divisor) == "Int64" ? "L" : "";
                            Require($"{y} {ne} 0{suffix}");
                            if (Type(dividend) == Type(divisor) && Name(dividend) is string x)
                            {
                                string t = fs ? "System." + Type(divisor) : suffix == "" ? "int" : "long";
                                Require($"{x} {ne} {t}.MinValue || {y} {ne} -1{suffix}");
                            }
                        }
                        stack.Push(default);
                        break;
                    case ILOpCode.Add_ovf: case ILOpCode.Sub_ovf: case ILOpCode.Mul_ovf:
                        int right = Pop().Arg, left = Pop().Arg;
                        if (Type(left) == "Int32" && Type(right) == "Int32" && Name(left) is string l && Name(right) is string r)
                        {
                            string Cast(string v) => fs ? $"int64 {v}" : $"(long){v}";
                            string symbol = op.Code == ILOpCode.Add_ovf ? "+" : op.Code == ILOpCode.Sub_ovf ? "-" : "*";
                            string expr = $"{Cast(l)} {symbol} {Cast(r)}";
                            Require($"{expr} >= -2147483648L && {expr} <= 2147483647L");
                        }
                        stack.Push(default);
                        break;
                    case ILOpCode.Ret:
                        if (actual == null && sig.ReturnType != "Void") returns.Add(Pop());
                        stack.Clear();
                        break;
                    default:
                        stack.Clear();
                        locals.Clear();
                        break;
                }
            }
        }

        // Even an unused parameter can shadow a name in generated contracts.
        // Keep the independent loop and recursion advice below.
        if (!names.Values.Any(name => SuggestionRules.Reserved(name, fs))) Scan(code, null);
        if (returns.Count > 0 && sig.ReturnType == "Int32")
        {
            const string result = "Contract.Result<int>()";
            string? relation = returns.All(v => v.Relation == returns[0].Relation) ? returns[0].Relation : null;
            if (relation != null) Suggest("Ensures", $"{result} {relation}");
            if (relation == null || relation.StartsWith('<'))
            {
                if (returns.All(v => v.Min != null)) Suggest("Ensures", $"{result} >= {returns.Min(v => v.Min)}");
                if (returns.All(v => v.Max != null)) Suggest("Ensures", $"{result} <= {returns.Max(v => v.Max)}");
            }
        }
        if (returns.Count > 0 && returns[0].ArrayLength is string length && returns.All(v => v.ArrayLength == length))
        {
            string? arrayType = sig.ReturnType switch
            {
                "Int32[]" => "int[]", "Int64[]" => fs ? "int64[]" : "long[]", "Byte[]" => "byte[]", _ => null
            };
            if (arrayType != null) Suggest("Ensures", $"Contract.Result<{arrayType}>().Length {eq} {length}");
        }
        if (incomplete && code.Any(i => i.Target >= 0 && i.Target <= i.Pc))
            hints.Add(new("Required for proof", "Review the loop bounds and supply an invariant for an inductive proof."));
        if (incomplete && code.Any(i => i.Call == method.Key))
            hints.Add(new("Required for proof", "Review the recursive calls and supply a decreasing measure for induction."));
        return hints;
    }
}
