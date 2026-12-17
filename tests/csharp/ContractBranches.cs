using System.Diagnostics.Contracts;

static class ContractBranches
{
    // Each OldValue has one straight-line operand. The branch chooses
    // between the snapshots, and both elements are cleared before returning.
    public static int ChooseSnapshot(bool first, int[] pair)
    {
        Contract.Requires(pair != null && pair.Length == 2);
        Contract.Ensures(Contract.Result<int>() ==
            (first ? Contract.OldValue(pair[0]) : Contract.OldValue(pair[1])));
        int result = pair[first ? 0 : 1];
        pair[0] = pair[1] = 0;
        return result;
    }

    // Moving the choice into OldValue creates two ways to reach the
    // call. Walking backwards from the call would find just one of them.
    [ProveFails("skipped: a Contract.OldValue of an expression with branches")]
    public static int ChooseInsideSnapshot(bool first, int[] pair)
    {
        Contract.Requires(pair != null && pair.Length == 2);
        Contract.Ensures(Contract.Result<int>() == Contract.OldValue(first ? pair[0] : pair[1]));
        int result = pair[first ? 0 : 1];
        pair[0] = pair[1] = 0;
        return result;
    }

    // Delaying this write until the postcondition would let the body
    // return zero. In program order the body always returns one.
    [ProveFails("skipped: a contract block with a statement that writes memory")]
    public static int StoreBeforeEnsures(int[] cell)
    {
        Contract.Requires(cell != null && cell.Length == 1 && cell[0] == 0);
        cell[0] = 1;
        Contract.Ensures(Contract.Result<int>() == 0);
        return cell[0];
    }

    // Discarding the quotient still evaluates the division. Running it
    // after the body would hide the exception for an initial zero.
    [ProveFails("skipped: a contract block with a throw or a dropped value")]
    public static void DivideBeforeEnsures(int[] cell)
    {
        Contract.Requires(cell != null && cell.Length == 1);
        _ = 1 / cell[0];
        Contract.Ensures(cell[0] == 1);
        cell[0] = 1;
    }
}
