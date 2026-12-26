union Expense(Draft, Pending, Rejected, Approved);
sealed record Draft;
sealed record Pending(ulong Owner, ulong SubmittedBy);
sealed record Rejected(ulong Owner);
sealed record Approved(ulong Owner, ulong ApprovedBy);

union Command(Submit, Reject, Resubmit, Approve);
sealed record Submit(ulong User);
sealed record Reject;
sealed record Resubmit(ulong User);
sealed record Approve(ulong User);
