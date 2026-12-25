using System.Collections.Generic;
using System.Threading.Tasks;

static class Requests
{
    static List<int> saved;

    static async Task<int> Read(int id)
    {
        var items = new List<int> { id };
        await Task.Yield();
        return items[0];
    }

    [NoEscape]
    static async Task<int> Count(int id)
    {
        int first = await Read(id);
        return await Read(first);
    }

    static async Task<int> Store(int id)
    {
        var items = new List<int> { id };
        await Task.Yield();
        if (id < 0) saved = items;
        return items[0];
    }

    [NoEscape]
    static async Task<int> Publish(int id) => await Store(id);

    [NoEscape]
    static async Task<int> Drop(int id)
    {
        int first = await Read(id);
        _ = Read(first);
        return first;
    }

    [NoEscape]
    static async Task<int> Later(int id)
    {
        var pending = Read(id);
        await Task.Yield();
        return await pending;
    }

    [NoEscape]
    static async Task<int> Echo(int id)
    {
        await Temporary.Delay(10);
        return id;
    }

    [NoEscape]
    static async Task<int> Leak(int id)
    {
        var items = new List<int> { id };
        await Temporary.Delay(10);
        saved = items;
        return id;
    }

    // Avoid a delegate constructor so the checker reaches the registration.
    [NoEscape]
    static async Task<int> Register(int id)
    {
        await Task.Yield();
        Temporary.Delay(10).OnCompleted(null);
        return id;
    }

    [NoEscape]
    static async Task<int> Untracked(int id)
    {
        _ = Task.Delay(10);
        await Task.Yield();
        return id;
    }
}
