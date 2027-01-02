using System;
using System.Diagnostics.Contracts;
using System.Threading.Tasks;

// The generated MoveNext is checked separately because it contains a contract.
// A setup must not use its own response to bypass that contract.
static class AsyncSetup
{
    static async Task<int> GuardedRead(int id)
    {
        if (id <= 0) throw new ArgumentOutOfRangeException(nameof(id));
        Contract.EndContractBlock();
        await Task.Yield();
        return id;
    }

    [ProveFails("skipped: cannot check async state machine preconditions")]
    static async Task<bool> HiddenGuard()
    {
        Prove.Setup(Prove.Call("AsyncSetup::GuardedRead", 0).Returns(42));
        return await GuardedRead(0) == 42;
    }
}
