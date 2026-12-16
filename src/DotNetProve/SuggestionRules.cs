using System.Diagnostics.Contracts;

// Evidence required to infer, minimize and publish a contract.
[Pure]
static class SuggestionRules
{
    public static bool Eligible(int returns, bool bounded, int aliases, int obligations)
    {
        Contract.Ensures(!Contract.Result<bool>() == (returns <= 0 || returns > 24 || bounded || aliases != 1 ||
            obligations > 100));
        return returns is >= 1 and <= 24 && aliases == 1 && !bounded && obligations <= 100;
    }

    public static bool SimpleTheory(int quantifiers, bool mixed, int values, int memories)
    {
        Contract.Ensures(!Contract.Result<bool>() == (mixed || values != 0 || memories != 0 || quantifiers != 0));
        return quantifiers == 0 && !mixed && values == 0 && memories == 0;
    }

    public static bool Reserved(string name, bool fsharp)
    {
        Contract.Ensures(Contract.Result<bool>() == (name == "Contract" || fsharp &&
            (name == "System" || name == "not" || name == "isNull" || name == "int64")));
        return name == "Contract" || fsharp && name is "int64" or "not" or "isNull" or "System";
    }

    public static bool CanPost(bool existing, string type)
    {
        Contract.Ensures(!Contract.Result<bool>() == (existing || type == "Void" || type == "UInt32" || type == "UInt64"));
        return !existing && type is not ("UInt32" or "UInt64" or "Void");
    }

    public static bool LengthThreshold(long value)
    {
        Contract.Ensures(!Contract.Result<bool>() == (value < 0 || value >= int.MaxValue));
        return (ulong)value < int.MaxValue;
    }

    public static bool SignedConstant(long value, int bits)
    {
        Contract.Requires(bits == 32 || bits == 64);
        Contract.Ensures(Contract.Result<bool>() == (bits == 64 || value >= int.MinValue && value <= int.MaxValue));
        return bits == 64 || (int)value == value;
    }

    public static string ArithmeticSymbol(string op)
    {
        Contract.Ensures(Contract.Result<string>() == (op == "bvadd" ? "+" : op == "bvsub" ? "-" :
            op == "bvmul" ? "*" : op == "bvsdiv" ? "/" : op == "bvsrem" ? "%" : ""));
        return op switch
        {
            "bvadd" => "+", "bvsub" => "-", "bvmul" => "*", "bvsdiv" => "/", "bvsrem" => "%", _ => ""
        };
    }

    // A pair of Int32 operands has an exact product in Int64.
    public static bool WideGuard(bool constantLeft, bool constantRight, int bits)
    {
        Contract.Ensures(!Contract.Result<bool>() == (constantLeft || constantRight || bits != 32));
        return bits == 32 && !constantLeft && !constantRight;
    }

    public static bool GuardSet(int count, bool minimized, bool includeNull, bool onlyNull)
    {
        Contract.Ensures(!Contract.Result<bool>() == (count < 1 || count > 32 || minimized && count > 4 || onlyNull &&
            !includeNull));
        return count > 0 && count <= (minimized ? 4 : 32) && (includeNull || !onlyNull);
    }

    // Require a legal execution and exclude every failing execution.
    public static bool ValidDomain(string witness, string violation)
    {
        Contract.Requires(witness != null && violation != null);
        Contract.Ensures(Contract.Result<bool>() == (witness == "sat" && violation == "unsat"));
        return SolverRules.ParseAnswer(witness!) == SolverAnswer.Sat &&
            SolverRules.ParseAnswer(violation!) == SolverAnswer.Unsat;
    }

    // The first two solver responses cover the proposed domain.
    public static int PostIndex(int index, int count)
    {
        Contract.Requires(count >= 0 && count <= int.MaxValue - 2);
        Contract.Requires(index >= 0 && index < count);
        Contract.Ensures(Contract.Result<int>() > 1 && Contract.Result<int>() < 2L + count && Contract.Result<int>() - 2 ==
            index);
        return index + 2;
    }

    public static bool Verified(string result, int relies, int boundaries, int diagnostics)
    {
        Contract.Ensures(!Contract.Result<bool>() == (result != "proved" || relies != 0 || boundaries != 0 || diagnostics
            != 0));
        return result == "proved" && relies == 0 && boundaries == 0 && diagnostics == 0;
    }

    public static bool ExcludedCaller(bool expectedFailure, bool noEscape, bool initializer)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!expectedFailure && !noEscape && !initializer));
        return expectedFailure || noEscape || initializer;
    }

    public static bool SameSuggestion(bool exists, int boundaries, int diagnostics, bool conflict)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!exists || boundaries != 0 || diagnostics != 0 || conflict));
        return exists && !conflict && diagnostics == 0 && boundaries == 0;
    }

    public static bool WithholdGuard(bool existing, bool dispatch, bool indirect, int callers, bool obligations)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!existing && !dispatch && !indirect && (callers <= 0 ||
            !obligations)));
        return existing || dispatch || indirect || callers > 0 && obligations;
    }

    // A successful last width alone cannot establish the whole body.
    public static bool NeedsHints(bool scope, int verified, int requested, bool callerFailed, bool blocked, bool contract)
    {
        Contract.Ensures(!Contract.Result<bool>() == (scope || requested > 0 && verified == requested || callerFailed ||
            blocked || contract));
        return !scope && (requested <= 0 || verified != requested) &&
            !callerFailed && !blocked && !contract;
    }

    public static bool ReportMethod(bool blocked, int lines, int advice)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!blocked && lines == 0 && advice == 0));
        return blocked || lines != 0 || advice != 0;
    }

    public static bool Change(int lines, bool suggested)
    {
        Contract.Ensures(!Contract.Result<bool>() == (lines <= 0 && !suggested));
        return lines > 0 || suggested;
    }
}
