using System.Globalization;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

enum RuleType { Boolean, Int32, String }

// The input is a flat valuation of independent members, not a call to a
// constructor. Check the getter IL so a computed property cannot masquerade
// as another free input. Never load the application into the tool process.
sealed class RuleInput(TypeDefinition type)
{
    public sealed record Variable(string Name, string Symbol, RuleType Type);

    public readonly Dictionary<string, Variable> Variables = new();
    readonly HashSet<FieldDefinition> storage = new();

    // For equality against literals, null, each literal and one fresh string
    // partition the entire string domain. Member/member comparisons would
    // need more classes, so reject them below.
    readonly Dictionary<string, int> strings = new(StringComparer.Ordinal);
    public int Other => strings.Count + 1;
    public int Intern(string literal)
    {
        if (!strings.TryGetValue(literal, out int id)) strings.Add(literal, id = Other);
        return id;
    }

    public object? Decode(Variable variable, object value)
    {
        if (variable.Type != RuleType.String) return value;
        int id = (int)value;
        if (id == 0) return null;
        if (id < 0 || id > Other) throw new SolverFailure("Invalid string witness.");
        if (id != Other) return strings.Single(p => p.Value == id).Key;
        string other = "other";
        while (strings.ContainsKey(other)) other += "_";
        return other;
    }

    public static RuleInput Bind(ModuleDefinition module, string name)
    {
        var type = module.GetType(name) ?? throw new Unsupported($"Unknown input type '{name}'.");
        if (type.HasGenericParameters || type.IsAbstract || type.IsExplicitLayout ||
            type.BaseType?.FullName is not ("System.Object" or "System.ValueType"))
            throw new Unsupported("Expected a concrete, flat input type without inheritance or explicit layout.");
        return new(type);
    }

    public Variable Member(string name)
    {
        if (Variables.TryGetValue(name, out var variable)) return variable;
        bool Named(IMemberDefinition member) => member.Name.Equals(name, StringComparison.OrdinalIgnoreCase);
        var fields = type.Fields.Where(f => f.IsPublic && Named(f)).ToArray();
        var properties = type.Properties.Where(p => p.GetMethod?.IsPublic == true && Named(p)).ToArray();
        FieldDefinition? field = null;
        if (fields is [var f] && properties.Length == 0 && f.Name == name)
            field = f;
        if (properties is [var p] && fields.Length == 0 && p.Name == name &&
            p.GetMethod is { IsStatic: false, HasBody: true, HasParameters: false } getter &&
            (!getter.IsVirtual || getter.IsFinal || type.IsSealed) &&
            getter.Body.Instructions.Where(i => i.OpCode.Code != Code.Nop).ToArray() is
                [{ OpCode.Code: Code.Ldarg_0 }, { OpCode.Code: Code.Ldfld, Operand: FieldDefinition backing }, { OpCode.Code: Code.Ret }] &&
            backing.DeclaringType == type && backing.FieldType.FullName == p.PropertyType.FullName)
            field = backing;

        if (field == null || field.IsStatic ||
            field.FieldType.MetadataType is not (MetadataType.Int32 or MetadataType.Boolean or MetadataType.String) || !storage.Add(field))
            throw new Unsupported($"input1.{name} needs an independent public Int32, Boolean or String field or field-backed property on {type.FullName} (exact spelling).");
        return Variables[name] = new(name, $"v{Variables.Count}", field.FieldType.MetadataType switch
        {
            MetadataType.Boolean => RuleType.Boolean,
            MetadataType.Int32 => RuleType.Int32,
            _ => RuleType.String
        });
    }
}

// Only this grammar is translated. In particular, neither schema strings nor
// user identifiers become SMT symbols, and no Dynamic LINQ code is executed.
sealed class RulesEngineExpression(string expression, RuleInput input)
{
    readonly record struct Term(string Smt, RuleType Type, bool Member = false);
    static readonly Regex Token = new(@"\G\s*(""[^""\\\x00-\x1f]*""|[A-Za-z_][A-Za-z_0-9]*|-?[0-9]+|&&|\|\||==|!=|<=|>=|[!<>().])");
    int position, tokens;
    string current = "";

    Unsupported Error(string message) => new($"{message} at offset {position} in '{expression}'.");
    void Advance()
    {
        if (expression.AsSpan(position).TrimStart().IsEmpty) { current = ""; return; }
        if (++tokens > 512) throw Error("Expression exceeds 512 tokens");
        var match = Token.Match(expression, position);
        if (!match.Success) throw Error("Unsupported syntax");
        current = match.Groups[1].Value;
        position += match.Length;
    }

    bool Take(string token)
    {
        if (current != token) return false;
        Advance();
        return true;
    }

    public string Parse()
    {
        Advance();
        var term = Or();
        if (current != "") throw Error($"Unexpected token '{current}'");
        return Predicate(term);
    }

    string Predicate(Term term) => term.Type == RuleType.Boolean ? term.Smt : throw Error("Expected a Boolean condition");

    Term Or()
    {
        var term = And();
        while (Take("||") || Take("OR") || Take("or"))
            term = new($"(or {Predicate(term)} {Predicate(And())})", RuleType.Boolean);
        return term;
    }

    Term And()
    {
        var term = Comparison();
        while (Take("&&") || Take("AND") || Take("and"))
            term = new($"(and {Predicate(term)} {Predicate(Comparison())})", RuleType.Boolean);
        return term;
    }

    Term Comparison()
    {
        var left = Atom();
        var op = current;
        if (op is not ("==" or "!=" or "<" or ">" or "<=" or ">=")) return left;
        Advance();
        var right = Atom();
        if (left.Type != right.Type || left.Type != RuleType.Int32 && op is not ("==" or "!="))
            throw Error("Incompatible comparison");
        if (left.Type == RuleType.String && left.Member == right.Member)
            throw Error("Compare a string member with a quoted literal or null");
        string symbol = op switch { "==" => "=", "!=" => "distinct", _ => op };
        return new($"({symbol} {left.Smt} {right.Smt})", RuleType.Boolean);
    }

    Term Atom()
    {
        if (Take("!")) return new($"(not {Predicate(Atom())})", RuleType.Boolean);
        if (Take("("))
        {
            var inner = Or();
            if (!Take(")")) throw Error("Expected ')'");
            return inner;
        }
        var token = current;
        if (Take("true") || Take("false")) return new(token, RuleType.Boolean);
        if (Take("null")) return new("0", RuleType.String);
        if (token.StartsWith('"'))
        {
            Advance();
            return new(input.Intern(token[1..^1]).ToString(CultureInfo.InvariantCulture), RuleType.String);
        }
        if (Take("input1"))
        {
            if (!Take(".") || current.Length == 0 || !(char.IsAsciiLetter(current[0]) || current[0] == '_'))
                throw Error("Expected an input1 member");
            var variable = input.Member(current);
            Advance();
            return new(variable.Symbol, variable.Type, Member: true);
        }
        if (!int.TryParse(token, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out int value))
            throw Error("Expected input1.Member or a supported literal");
        Advance();
        return new(value < 0 ? $"(- {-(long)value})" : $"{value}", RuleType.Int32);
    }
}
