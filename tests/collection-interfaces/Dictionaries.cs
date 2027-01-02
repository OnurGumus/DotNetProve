using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

static class Dictionaries
{
    [Prove] static void Add(IDictionary<string, int> map, string key)
    {
        Requires(!map.IsReadOnly && !map.ContainsKey(key) && map.Count < 100);
        Ensures(map.ContainsKey(key) && map[key] == 3);
        Ensures(map.Count == OldValue(map.Count) + 1);
        map.Add(key, 3);
    }

    [ProveFails("adds a duplicate dictionary key")] static void AddExisting(IDictionary<string, int> map, string key)
    {
        Requires(!map.IsReadOnly && map.Count < 100);
        map.Add(key, 3);
    }

    [ProveFails("changes a collection that may be read-only")] static void AddUnchecked(IDictionary<string, int> map, string key)
    {
        Requires(!map.ContainsKey(key) && map.Count < 100);
        map.Add(key, 3);
    }

    [Prove] static void Set(IDictionary<int, int> map, int key)
    {
        Requires(!map.IsReadOnly && map.Count < 100);
        Ensures(map[key] == 4);
        map[key] = 4;
    }

    [ProveFails("breaks its Ensures")] static void SetAlwaysGrows(IDictionary<int, int> map, int key)
    {
        Requires(!map.IsReadOnly && map.Count < 100);
        Ensures(map.Count == OldValue(map.Count) + 1);
        map[key] = 4;
    }

    [Prove] static int Get(IReadOnlyDictionary<int, int> map, int key)
    {
        Requires(map.ContainsKey(key));
        return map[key];
    }

    [ProveFails("KeyNotFoundException|missing")] static int GetUnchecked(IReadOnlyDictionary<int, int> map, int key) => map[key];

    [Prove] static int TryGet(IDictionary<int, int> map, int key)
    {
        Ensures(map.ContainsKey(key) || Result<int>() == -1);
        return map.TryGetValue(key, out int value) ? value : -1;
    }

    [Prove] static void Remove(IDictionary<int, int> map, int key)
    {
        Requires(!map.IsReadOnly);
        Ensures(!map.ContainsKey(key));
        map.Remove(key);
    }

    [Prove] static void StartTwo(IDictionary<string, Car> cars, string a, string b)
    {
        Requires(cars.ContainsKey(a) && cars.ContainsKey(b) && !cars[a].IsRunning && !cars[b].IsRunning);
        Requires(cars[a] != cars[b]);
        cars[a].Start();
        cars[b].Start();
    }

    // Different keys can lead to the same car.
    [ProveFails("breaks the Requires of Car::Start")] static void StartTwoKeys(IDictionary<string, Car> cars, string a, string b)
    {
        Requires(a != b && cars.ContainsKey(a) && cars.ContainsKey(b));
        Requires(!cars[a].IsRunning && !cars[b].IsRunning);
        cars[a].Start();
        cars[b].Start();
    }

    [Prove] static void CarKeys(IDictionary<Car, int> spaces, Car a, Car b)
    {
        Requires(!spaces.IsReadOnly && spaces.Count < 50 && a != b);
        spaces[a] = 1;
        spaces[b] = 2;
        Assert(spaces[a] == 1);
    }

    [ProveFails("fails a Contract.Assert")] static void SameCarKey(IDictionary<Car, int> spaces, Car a, Car b)
    {
        Requires(!spaces.IsReadOnly && spaces.Count < 50);
        spaces[a] = 1;
        spaces[b] = 2;
        Assert(spaces[a] == 1);
    }

    [ProveFails("breaks its Ensures")] static void SameMap(IDictionary<int, int> map, IDictionary<int, int> other)
    {
        Requires(!map.IsReadOnly && map.Count < 9);
        Ensures(other.Count == OldValue(other.Count));
        map[1] = 1;
    }

    [ProveFails("ArgumentNullException|null")] static void NullKey(IDictionary<string, int> map, string? key)
    {
        Requires(!map.IsReadOnly && map.Count < 100);
        map[key!] = 3;
    }

    [Prove] static void EachKey(IDictionary<int, int> map)
    {
        foreach (int key in map.Keys) Assert(map.ContainsKey(key));
    }

    [ProveFails("fails a Contract.Assert")] static void EachValue(IDictionary<int, int> map)
    {
        foreach (int key in map.Keys) Assert(map[key] > 0);
    }

    [Prove] static void KeyRule(IDictionary<int, int> map, int key)
    {
        Requires(ForAll(map.Keys, k => k > 0) && map.ContainsKey(key));
        Assert(key > 0);
    }

    [ProveFails("fails a Contract.Assert")] static void KeyRuleWithoutKey(IDictionary<int, int> map, int key)
    {
        Requires(ForAll(map.Keys, k => k > 0));
        Assert(key > 0);
    }

    [Prove] static void ValueRule(IDictionary<int, int> map)
    {
        Requires(ForAll(map.Keys, k => map[k] > 0));
        foreach (int key in map.Keys) Assert(10 / map[key] >= 0);
    }

    // A key appears once, so each car starts once.
    [Prove] static void StartKeys(IDictionary<Car, int> spaces)
    {
        Requires(ForAll(spaces.Keys, c => !c.IsRunning));
        foreach (var car in spaces.Keys) car.Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void StartValues(IDictionary<int, Car> cars)
    {
        Requires(ForAll(cars.Keys, k => !cars[k].IsRunning));
        foreach (int key in cars.Keys) cars[key].Start();
    }

    [Prove] static void StartParkedValues(IDictionary<int, Car> cars)
    {
        foreach (int key in cars.Keys)
            if (!cars[key].IsRunning) cars[key].Start();
    }

    [Prove] static void KeyCount(IDictionary<int, int> map) => Assert(map.Keys.Count == map.Count);

    [Prove] static void KeysContain(IDictionary<int, int> map, int key) => Assert(map.Keys.Contains(key) == map.ContainsKey(key));

    // Keys is a live view. Reading an old one after a change isn't supported.
    [ProveFails("skipped: reading the keys of a dictionary that may have changed")] static void OldKeys(IDictionary<int, int> map)
    {
        Requires(!map.IsReadOnly && map.Count < 9 && !map.ContainsKey(3));
        var keys = map.Keys;
        int count = keys.Count;
        map.Add(3, 3);
        Assert(keys.Count == count);
    }

    static void Put(IDictionary<int, int> map)
    {
        Requires(!map.IsReadOnly && map.Count < 50);
        Ensures(map.ContainsKey(1));
        map[1] = 2;
    }

    [Prove] static void PassMap()
    {
        var map = new Dictionary<int, int>();
        Put(map);
        Assert(map.ContainsKey(1));
    }

    [ProveFails("fails a Contract.Assert")] static void PassMapCount()
    {
        var map = new Dictionary<int, int>();
        Put(map);
        Assert(map.Count == 1);
    }
}
