using System.Numerics;
using Network = System.Collections.Generic.Dictionary<string,
    System.Collections.Generic.List<(string, System.Numerics.BigInteger, System.Numerics.BigInteger)>>;

/// <summary>LeetCode 399. Use exact fractions until a path reaches the requested variable.</summary>
public class Solution
{
    private static void Add(Network graph, string from, string to, BigInteger num, BigInteger den)
    {
        if (!graph.ContainsKey(from)) graph[from] = new();
        graph[from].Add((to, num, den));
    }

    // GetBitLength gives the binary exponent to within one. Correct it
    // before choosing the unit, which cannot be smaller than 2^-1074.
    private static double Rounded(BigInteger num, BigInteger den)
    {
        int e = (int)(num.GetBitLength() - den.GetBitLength());
        var a = num << Math.Max(0, -e);
        var b = den << Math.Max(0, e);
        if (a.CompareTo(b) < 0) e--;
        int unit = Math.Max(-1074, e - 52);
        var dividend = num << Math.Max(0, -unit);
        var divisor = den << Math.Max(0, unit);
        var q = BigInteger.DivRem(dividend, divisor, out var remainder);
        int comparison = (remainder << 1).CompareTo(divisor);
        if (comparison > 0 || (comparison == 0 && !q.IsEven)) q += BigInteger.One;
        return Math.ScaleB((double)q, unit);
    }

    private static double Query(Network graph, string source, string target)
    {
        double answer = -1.0;
        if (graph.ContainsKey(source))
        {
            var seen = new HashSet<string>();
            var work = new Queue<(string, BigInteger, BigInteger)>();
            seen.Add(source);
            work.Enqueue((source, BigInteger.One, BigInteger.One));
            while (work.Count > 0)
            {
                var (name, a, b) = work.Dequeue();
                if (name == target) answer = Rounded(a, b);
                var edges = graph[name];
                for (int i = 0; i < edges.Count; i++)
                {
                    var (next, num, den) = edges[i];
                    if (seen.Add(next)) work.Enqueue((next, a * num, b * den));
                }
            }
        }
        return answer;
    }

    public double[] CalcEquation(IList<IList<string>> equations, double[] values, IList<IList<string>> queries)
    {
        var graph = new Network();
        for (int i = 0; i < values.Length; i++)
        {
            var edge = equations[i];
            double value = values[i];
            int shift = 52 - Math.ILogB(value);
            var num = new BigInteger(Math.ScaleB(value, shift));
            var den = BigInteger.One << shift;
            Add(graph, edge[0], edge[1], num, den);
            Add(graph, edge[1], edge[0], den, num);
        }
        var answers = new double[queries.Count];
        for (int j = 0; j < queries.Count; j++)
        {
            var pair = queries[j];
            answers[j] = Query(graph, pair[0], pair[1]);
        }
        return answers;
    }
}
