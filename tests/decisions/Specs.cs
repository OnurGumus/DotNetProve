using System.Diagnostics.Contracts;

static class Decisions
{
    static bool CanApprove(bool reviewer, bool ownRequest) => ownRequest ? false : reviewer;

    [DecisionTable]
    static bool Approval(bool reviewer, bool ownRequest)
    {
        Prove.Rule("not a reviewer", !reviewer);
        Prove.Rule("own request", reviewer && ownRequest);
        Prove.Rule("approve", reviewer && !ownRequest);
        return CanApprove(reviewer, ownRequest) == (reviewer && !ownRequest);
    }

    [DecisionTable]
    static void Gap(bool reviewer, bool ownRequest)
    {
        Prove.Rule("not a reviewer", !reviewer);
        Prove.Rule("approve", reviewer && !ownRequest);
    }

    [DecisionTable]
    static void Conflict(bool reviewer, bool ownRequest)
    {
        Prove.Rule("deny", !reviewer || ownRequest);
        Prove.Rule("approve", reviewer);
    }

    [DecisionTable]
    static void ImpossibleRows(bool reviewer, bool suspended)
    {
        Prove.Assume(!suspended);
        Prove.Rule("active", !suspended);
        Prove.Rule("suspended reviewer", suspended && reviewer);
        Prove.Rule("suspended applicant", suspended && !reviewer);
    }

    [DecisionTable]
    static void Contradiction(bool flag)
    {
        Prove.Assume(flag);
        Prove.Assume(!flag);
        Prove.Rule("anything", true);
    }

    [DecisionTable]
    static void Aliases(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null);
        Prove.Rule("same", a == b);
        Prove.Rule("different", a != b);
    }

    [DecisionTable]
    static void Guarded(bool flag)
    {
        if (flag) Prove.Rule("yes", true);
        else Prove.Rule("no", true);
    }

    [DecisionTable]
    static void EarlyReturn(bool flag)
    {
        if (!flag) return;
        Prove.Rule("yes", true);
    }

    [DecisionTable]
    static void LateAssumption(bool flag)
    {
        Prove.Rule("yes", flag);
        Prove.Assume(flag);
    }

    [DecisionTable]
    static void DuplicateNames(bool flag)
    {
        Prove.Rule("row", flag);
        Prove.Rule("row", !flag);
    }

    [DecisionTable]
    static void Empty() { }

    [DecisionTable]
    static void Dynamic(string name) => Prove.Rule(name, true);

    [DecisionTable]
    static void Repeated()
    {
        for (int i = 0; i < 2; i++) Prove.Rule("yes", true);
    }

    [DecisionTable]
    static void Mutation(int[] flags)
    {
        Prove.Assume(flags != null && flags.Length > 0);
        flags[0] = 0;
        Prove.Rule("zero", flags[0] == 0);
    }

    static bool Weak(bool flag)
    {
        Contract.Ensures(true);
        return false;
    }

    [DecisionTable]
    static void AbstractWitness(bool flag)
    {
        bool result = Weak(flag);
        Prove.Rule("yes", result);
        Prove.Rule("no", !result);
    }

    [DecisionTable]
    static void WarningBeforeUnreachableRule(bool flag)
    {
        Prove.Assume(flag);
        Prove.Assume(flag);
        Prove.Rule("yes", flag);
        Prove.Rule("no", !flag);
    }
}
