static class Rules
{
    static bool Eligible(decimal income) => income <= 10000m;
    [Prove] static bool RejectsHighIncome(decimal income) => income <= 10000m || !Eligible(income);

    static bool Exact(int income) => income <= 10000;
    [Prove] static bool Cutoff(int income) => Exact(income) == (income <= 10000);

    static int Adjust(int x, int y) => x + y;
    [Prove] static bool Zero(int x) => Adjust(x, 0) == x;

    static int Cancel(int x, int y) => x + (y - y);
    [Prove] static bool Cancels(int x, int y) => Cancel(x, y) == x;

    static bool Equal(int x, int y) => x == y;
    [Prove] static bool BothCalls(int x, int y) => Equal(x, y) == Equal(y, x);
    [Prove] static bool Reflexive(int x) => Equal(x, x);

    static uint Max(uint x, uint y) => x < y ? y : x;
    [Prove] static bool UpperBound(uint x, uint y) => Max(x, y) >= x && Max(x, y) >= y;

    static int Divide(int x) => 100 / (x == 0 ? 1 : x);
    [Prove] static bool Bounded(int x) => Divide(x) <= 100;

    // The implicit constant ldc.i4.8 has no operand bytes. Use a shift
    // so the spec does not depend on decoding the same literal twice.
    static uint WholeBytes(uint bits) => bits / 8;
    [Prove] static bool CountsBytes(uint bits) => WholeBytes(bits) == bits >> 3;

    static bool Wrapper(int x) => Exact(x);

    static bool Uncovered(int x) => x > 10000;

    static bool Broken(int x) => x > 10;
    [Prove] static bool BadSpec(int x) => Broken(x);

    static bool Vacuous(int x) => x > 10;
    [Prove] static bool Impossible(int x) { Prove.Assume(x > 0); Prove.Assume(x < 0); return Vacuous(x); }
}

#nullable enable
static class DependencyCases
{
    sealed class Box { public int Value = 0; }
    static int Next(int x) => x + 1;

    static bool Distinct(Box first, Box second, int x)
    {
        System.Diagnostics.Contracts.Contract.Ensures(System.Diagnostics.Contracts.Contract.Result<bool>());
        return first == second || Next(x) == x + 1;
    }

    [Prove]
    static bool CheckDistinct(Box first, Box second, int x)
    {
        _ = Next(x);
        return Distinct(first, second, x);
    }

    static bool Enabled(int n) => n > 0;

    static bool Invalid()
    {
        System.Diagnostics.Contracts.Contract.Ensures(System.Diagnostics.Contracts.Contract.Result<bool>());
        return false;
    }

    [Prove] static bool ConditionalCall() => Enabled(1) || Invalid();

    static bool Active(int n) => n > 0;

    static bool AlreadyBroken()
    {
        System.Diagnostics.Contracts.Contract.Ensures(System.Diagnostics.Contracts.Contract.Result<bool>());
        _ = Active(2);
        return false;
    }

    [Prove] static bool ConditionalEdit() => Active(1) || AlreadyBroken();

    // The first change is inconclusive before the wrong indirect spec is tried.
    static bool Ready(int n) => n > 0;
    [Prove] static bool ReadyAtZero() => !Ready(0) || Invalid();
    static bool ViaReady(int n) => Ready(n);
    [Prove] static bool WrongReady(int n) => ViaReady(n);
}
