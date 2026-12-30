using System.Numerics;

/// <summary>LeetCode 399. Represent each known ratio as a directed edge and add its reciprocal.</summary>
public class Solution
{
    /// <summary>An unknown name has no ratio, even to itself. A known name divided by itself is one.</summary>
    internal static int Initial(bool known, bool same) => !known ? -1 : same ? 1 : 0;

    // Store each positive binary64 value as an exact fraction. Even an
    // unrepresentable intermediate reciprocal can later cancel out.
    private static Tuple<BigInteger, BigInteger> Fraction(double value)
    {
        int shift = 52 - Math.ILogB(value);
        return new(new BigInteger(Math.ScaleB(value, shift)), BigInteger.One << shift);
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
        if (RoundUp(Math.Sign((remainder + remainder).CompareTo(denominator)), significand.IsEven)) significand += BigInteger.One;
        return Math.ScaleB((double)significand, unit);
    }

    // Each label is the exact ratio from the source. A first discovery
    // always extends a simple path, so at most one factor per edge is needed.
    private static void Extend(Dictionary<string, Tuple<BigInteger, BigInteger>> labels,
        string source, string from, string to, BigInteger num, BigInteger den)
    {
        if (from == source) labels[from] = new(BigInteger.One, BigInteger.One);
        if (labels.ContainsKey(from) && !labels.ContainsKey(to))
        {
            var prefix = labels[from];
            labels[to] = new(prefix.Item1 * num, prefix.Item2 * den);
        }
    }

    private static double Query(IList<IList<string>> equations,
        Tuple<BigInteger, BigInteger>[] weights, string source, string target)
    {
        var labels = new Dictionary<string, Tuple<BigInteger, BigInteger>>();
        for (int pass = 0; pass < weights.Length; pass++)
        {
            for (int i = 0; i < weights.Length; i++)
            {
                var edge = equations[i];
                var weight = weights[i];
                Extend(labels, source, edge[0], edge[1], weight.Item1, weight.Item2);
                Extend(labels, source, edge[1], edge[0], weight.Item2, weight.Item1);
            }
        }
        int answer = Initial(labels.ContainsKey(target), source == target);
        if (answer != 0) return answer;
        var ratio = labels[target];
        return Rounded(ratio.Item1, ratio.Item2);
    }

    /// <summary>After k passes every path of at most k edges has reached its endpoint.</summary>
    public double[] CalcEquation(IList<IList<string>> equations, double[] values, IList<IList<string>> queries)
    {
        // Every traversal uses the same exact fraction for an edge.
        var weights = new Tuple<BigInteger, BigInteger>[values.Length];
        for (int i = 0; i < values.Length; i++)
            weights[i] = Fraction(values[i]);
        var answers = new double[queries.Count];
        for (int i = 0; i < queries.Count; i++)
        {
            var q = queries[i];
            answers[i] = Query(equations, weights, q[0], q[1]);
        }
        return answers;
    }
}
