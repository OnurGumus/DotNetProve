using System.Numerics;

/// <summary>LeetCode 399. Represent each known ratio as a directed edge and add its reciprocal.</summary>
public class Solution
{
    /// <summary>An unknown name has no ratio, even to itself. A known name divided by itself is one.</summary>
    internal static int Initial(bool known, bool same) => !known ? -1 : same ? 1 : 0;

    // Store each positive binary64 value as an exact fraction. Even an
    // unrepresentable intermediate reciprocal can later cancel out.
    private static (BigInteger, BigInteger) Fraction(double value)
    {
        int shift = 52 - Math.ILogB(value);
        return (new BigInteger(Math.ScaleB(value, shift)), BigInteger.One << shift);
    }

    internal static int UnitExponent(int exponent) => Math.Max(-1074, exponent - 52);

    internal static bool RoundUp(int comparison, bool even) =>
        comparison > 0 || (comparison == 0 && !even);

    private static double Rounded(BigInteger numerator, BigInteger denominator)
    {
        int exponent = (int)(numerator.GetBitLength() - denominator.GetBitLength());
        if ((numerator << Math.Max(0, -exponent)) < (denominator << Math.Max(0, exponent)))
            exponent--;
        int unit = UnitExponent(exponent);
        numerator <<= Math.Max(0, -unit);
        denominator <<= Math.Max(0, unit);
        var significand = BigInteger.DivRem(numerator, denominator, out var remainder);
        if (RoundUp((2 * remainder).CompareTo(denominator), significand.IsEven)) significand++;
        return Math.ScaleB((double)significand, unit);
    }

    /// <summary>Multiply along a path. Consistency lets the search stop at the first path found.</summary>
    public double[] CalcEquation(IList<IList<string>> equations, double[] values, IList<IList<string>> queries)
    {
        var graph = new Dictionary<string, List<(string, BigInteger, BigInteger)>>();
        void Add(string a, string b, BigInteger num, BigInteger den)
        {
            if (!graph.TryGetValue(a, out var edges)) graph[a] = edges = new();
            edges.Add((b, num, den));
        }
        for (int i = 0; i < values.Length; i++)
        {
            var e = equations[i];
            var (num, den) = Fraction(values[i]);
            Add(e[0], e[1], num, den);
            Add(e[1], e[0], den, num);
        }
        double Query(IList<string> q)
        {
            int answer = Initial(graph.ContainsKey(q[0]) && graph.ContainsKey(q[1]), q[0] == q[1]);
            if (answer != 0) return answer;
            var seen = new HashSet<string> { q[0] };
            var queue = new Queue<(string, BigInteger, BigInteger)>();
            queue.Enqueue((q[0], 1, 1));
            while (queue.TryDequeue(out var item))
            {
                var (name, a, b) = item;
                foreach (var (next, num, den) in graph[name])
                {
                    if (!seen.Add(next)) continue;
                    if (next == q[1]) return Rounded(a * num, b * den);
                    queue.Enqueue((next, a * num, b * den));
                }
            }
            return -1;
        }
        return queries.Select(Query).ToArray();
    }
}
