static class Expenses
{
    static Expense New() => new Draft();
    static Expense Apply(Expense e, Command c) => (e, c) switch
    {
        (Draft, Submit s) =>
            new Pending(Owner: s.User, SubmittedBy: s.User),
        (Pending p, Reject) =>
            new Rejected(p.Owner),
        (Rejected r, Resubmit s) =>
            new Pending(r.Owner, SubmittedBy: s.User),
        (Pending p, Approve a) when a.User != p.SubmittedBy
                               && a.User != p.Owner =>
            new Approved(p.Owner, ApprovedBy: a.User),
        _ => e
    };
    [StateMachine(nameof(Apply), nameof(New))]
    static bool NobodyApprovesTheirOwn(Expense expense) =>
        expense is not Approved a || a.ApprovedBy != a.Owner;
}
