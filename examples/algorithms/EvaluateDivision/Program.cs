// Single-edge witnesses for the final scale, the lowest significand bit
// and the exponent correction in the reciprocal of three.
var direct = new Solution();
foreach (var (value, reverse, fault) in new[]
{
    (1.0, false, "Incorrect final scale"),
    (Math.BitIncrement(1.0), false, "Lost significand bit"),
    (3.0, true, "Incorrect exponent alignment")
})
{
    var pair = direct.CalcEquation([["a", "b"]], [value], [["a", "b"], ["b", "a"]]);
    if (reverse ? pair[1] != 1.0 / value : pair[0] != value)
    {
        Console.Error.WriteLine(fault);
        return 1;
    }
}

var random = new Random(399);
for (int round = 0; round < 60; round++)
{
    string[] names = { "u", "v", "w", "x", "y", "z", "absent" };
    double[] scale = names.Select(_ => 1 + random.NextDouble() * 8).ToArray();
    (int i, int j)[] links = { (0,1), (2,1), (2,3), (3,0), (4,5) };
    var edges = links.Select(e => (IList<string>)new[] { names[e.i], names[e.j] }).ToArray();
    var values = links.Select(e => scale[e.i] / scale[e.j]).ToArray();
    var queries = (from a in names from b in names select (IList<string>)new[] { a, b }).ToArray();
    var answer = new Solution().CalcEquation(edges, values, queries);
    if (answer.Length != queries.Length) throw new Exception();
    for (int k = 0; k < answer.Length; k++)
    {
        int i = k / names.Length, j = k % names.Length;
        double expected = i < 6 && j < 6 && i / 4 == j / 4 ? scale[i] / scale[j] : -1;
        if (!double.IsFinite(answer[k]) || Math.Abs(answer[k] - expected) > 1e-10)
            throw new Exception($"Wrong ratio for {i}, {j}");
    }
}

// Reverse input order forces the last vertex to wait for the last pass.
IList<string>[] chain = Enumerable.Range(0, 20).Reverse()
    .Select(i => (IList<string>)new[] { $"x{i}", $"x{i+1}" }).ToArray();
var ends = new Solution().CalcEquation(chain, Enumerable.Repeat(2.0, 20).ToArray(),
    [["x0", "x20"], ["x20", "x0"], ["x20", "x20"], ["none", "none"]]);
if (!ends.SequenceEqual(new[] { 1048576.0, 1.0 / 1048576.0, 1.0, -1.0 }))
    throw new Exception("Incomplete relaxation or incorrect identity");

// A self-edge creates a known name even without any other incident edge.
var self = new Solution().CalcEquation([["x", "x"], ["a", "b"]], [1.0, 2.0],
    [["x", "x"], ["x", "a"], ["b", "x"]]);
if (!self.SequenceEqual(new[] { 1.0, -1.0, -1.0 })) throw new Exception("Isolated name");

// Exercise every legal exponent, including the subnormal range. One edge
// must agree exactly with the original value and hardware division.
var solver = new Solution();
for (int exponent = -1074; exponent <= 4; ++exponent)
{
    double value = Math.ScaleB(1.25, exponent);
    double[] pair = solver.CalcEquation([["a", "b"]], [value], [["a", "b"], ["b", "a"]]);
    if (!pair.SequenceEqual(new[] { value, 1.0 / value }))
        throw new Exception($"One-hop rounding at exponent {exponent}");
}

// A reciprocal can overflow, and a product can underflow, before cancellation.
double tiny = double.Epsilon;
double[] cancel = solver.CalcEquation([["x", "a"], ["x", "b"]], [tiny, tiny], [["a", "b"]]);
if (cancel[0] != 1.0) throw new Exception("Intermediate reciprocal overflow");
IList<string>[] path = [["a", "b"], ["b", "c"], ["d", "c"], ["e", "d"]];
double[] answers = solver.CalcEquation(path, [tiny, tiny, tiny, tiny],
    [["a", "e"], ["e", "a"], ["b", "d"], ["c", "a"], ["a", "c"]]);
if (!answers.SequenceEqual(new[] { 1.0, 1.0, 1.0, double.PositiveInfinity, 0.0 }))
    throw new Exception("Cancellation or final range limit");

// Exactly halfway between adjacent values, select the even significand.
IList<string>[] halves = [["a", "x"], ["a", "y"], ["a", "z"]];
double[] rounded = solver.CalcEquation(halves, [2, tiny, 3 * tiny], [["x", "y"], ["x", "z"]]);
if (!rounded.SequenceEqual(new[] { 0.0, 2 * tiny })) throw new Exception("Halfway rounding");
Console.WriteLine("Evaluate Division passed.");
return 0;
