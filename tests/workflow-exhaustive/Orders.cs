using System;
using System.Collections.Generic;

static class Orders
{
    sealed record State(byte Id, byte _Id);
    sealed record Put(byte Id);

    static State Initial() => new(0, 0);
    static State Apply(State s, Put p) => p.Id <= 3 ? new(p.Id, s.Id) : s;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Bounded(State s) => s.Id <= 3 && s._Id <= 3;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Strict(State s) => s.Id < 3;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Copies(State s, Put p, State t) => p.Id > 3 || t._Id == s.Id;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Preserves(State s, Put p, State t) => t.Id == s.Id;

    [StateMachine(nameof(Apply), nameof(Initial)), Invariant(nameof(Strict))]
    static bool BadHelper(State s) => Bounded(s);

    // Run the same IL as the prover, exploring the reachable graph to closure.
    static void Main()
    {
        var reached = new HashSet<State> { Initial() };
        var todo = new Queue<State>(reached);
        while (todo.TryDequeue(out var s))
        {
            for (int i = 0; i <= byte.MaxValue; i++)
            {
                var p = new Put((byte)i);
                var t = Apply(s, p);
                if (reached.Add(t)) todo.Enqueue(t);
                Console.WriteLine($"{s.Id}.{s._Id}|Put({i})|{t.Id}.{t._Id}|" +
                    $"{Bounded(t)}|{Strict(t)}|{Copies(s, p, t)}|{Preserves(s, p, t)}|{Strict(t) && BadHelper(t)}");
            }
        }
    }
}
