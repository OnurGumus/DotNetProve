using System;
using System.Diagnostics.Contracts;

public static class Loops
{
    public static int CountTo(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == n);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            i++;
        }
        return i;
    }

    public static void ClearLoop(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.ForAll(0, a.Length, k => a[k] == 0));
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
            Prove.Decreases((long)a.Length - i);
            a[i] = 0;
        }
    }

    [Prove]
    static bool Down(int n)
    {
        Prove.Assume(n >= 0);
        while (n != 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            n--;
        }
        return n == 0;
    }
}

public static class CountedLoops
{
    [Prove, NoThrow, NoOverflow]
    static bool CountDownByTwo(int n)
    {
        Prove.Assume(n >= 0);
        int remaining = n;
        while (remaining > 0)
        {
            Prove.Invariant(remaining >= -1);
            remaining -= 2;
        }
        return remaining <= n && (remaining == 0 || remaining == -1);
    }

    [ProveFails("loop measure does not decrease")]
    static void StalledCountdown(int n, bool stall)
    {
        int remaining = n;
        while (remaining > 0)
        {
            Prove.Invariant(remaining <= n);
            if (!stall) remaining--;
        }
    }

    [ProveFails("returns false")]
    static bool CountdownCanPassZero()
    {
        int remaining = 1;
        while (remaining > 0)
        {
            Prove.Invariant(remaining >= -1);
            remaining -= 2;
        }
        return remaining == 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountIfPositive(int n)
    {
        int count = 0;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(count == i);
            count++;
        }
        return count == (n < 0 ? 0 : n);
    }

    [ProveFails("loop measure does not decrease")]
    static void StalledCounter()
    {
        for (int i = 0; i < 3; i++)
        {
            Prove.Invariant(i >= 0);
            i--;
        }
    }

    [ProveFails("loop invariant is not preserved")]
    static void WrongPrefix()
    {
        int count = 0;
        for (int i = 0; i < 5; i++)
        {
            Prove.Invariant(count == i);
            count += 2;
        }
    }

    static void Fill(int[] values, int x)
    {
        for (int i = 0; i < values.Length; i++) values[i] = x;
    }

    [Prove, NoThrow]
    static bool FullPrefix(int[] a, int k, int x)
    {
        Prove.Assume(a != null && 0 <= k && k < a.Length);
        Fill(a, x);
        return a[k] == x;
    }

    [Prove, NoThrow]
    static bool MappedFlags(int[] a, int k, int threshold)
    {
        Prove.Assume(a != null && 0 <= k && k < a.Length);
        var flags = new bool[a.Length];
        for (int i = 0; i < a.Length; i++) flags[i] = a[i] >= threshold;
        return flags[k] == (a[k] >= threshold);
    }

    [ProveFails("returns false")]
    static bool MissedTie(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        var flags = new bool[a.Length];
        for (int i = 0; i < a.Length; i++) flags[i] = a[i] > 0;
        return flags[0] == (a[0] >= 0);
    }
}

public static class LoopChecks
{
    [ProveFails("loop invariant fails on entry")]
    static bool BadInitial(int n)
    {
        Prove.Assume(n == 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(i > 0);
            Prove.Decreases((long)n - i);
            i++;
        }
        return true;
    }

    [ProveFails("loop invariant is not preserved")]
    static bool BadStep(int n)
    {
        Prove.Assume(n == 1);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(i == 0);
            Prove.Decreases((long)n - i);
            i++;
        }
        return true;
    }

    [ProveFails("loop measure does not decrease")]
    static bool Stuck(int n)
    {
        Prove.Assume(n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            if (n == 1) continue;
            n--;
        }
        return true;
    }

    [ProveFails("negative loop measure")]
    static bool Negative(int n)
    {
        Prove.Assume(n > 0);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases((long)n - int.MaxValue - 1);
            n--;
        }
        return true;
    }

    [ProveFails("skipped: a loop invariant without Prove.Decreases")]
    static bool MissingMeasure(int n)
    {
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            n--;
        }
        return true;
    }
}

public static class LoopExits
{
    [Prove]
    static bool TwoLoops(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            i++;
        }
        while (i > 0)
        {
            Prove.Invariant(i >= 0);
            Prove.Decreases(i);
            i--;
        }
        return i == 0;
    }

    [ProveFails("returns false")]
    static bool EarlyExit(int n)
    {
        Prove.Assume(n == 2);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            if (i == 1) break;
            i++;
        }
        return i == n;
    }

    [ProveFails("returns false")]
    static bool WeakInvariant(int n)
    {
        Prove.Assume(n == 5);
        int i = 0, total = 0;
        while (i < n)
        {
            Prove.Invariant(i >= 0 && i <= n);
            Prove.Decreases((long)n - i);
            total++;
            i++;
        }
        return total == n;
    }

    [ProveFails("loop invariant is not preserved")]
    static bool WrongArray(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1);
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => a[k] == 0));
            Prove.Decreases((long)a.Length - i);
            a[i] = 1;
        }
        return true;
    }

    [ProveFails("skipped: loop annotations must come first")]
    static bool WriteInInvariant(int n)
    {
        while (n > 0)
        {
            Prove.Invariant(--n >= 0);
            Prove.Decreases(n);
            n--;
        }
        return true;
    }
}

public static class LoopInduction
{
    // Control case for WeakInvariant. This relation is needed on exit.
    [Prove]
    static bool Lockstep(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0, total = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(total == i);
            Prove.Decreases((long)n - i);
            total++;
            i++;
        }
        return total == n;
    }

    // The method contract must stop before the loop's measure.
    [Prove]
    static bool CountCaller(int n)
    {
        Prove.Assume(n >= 0);
        return Loops.CountTo(n) == n;
    }

    [ProveFails("returns false")]
    static bool EarlyReturn(int n)
    {
        Prove.Assume(n == 2);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases((long)n - i);
            if (i == 1) return false;
            i++;
        }
        return true;
    }

    [ProveFails("returns false")]
    static bool ForgetWrites(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        int i = 0;
        while (i < a.Length)
        {
            Prove.Invariant(0 <= i && i <= a.Length);
            Prove.Decreases((long)a.Length - i);
            a[i++] = 1;
        }
        return a[0] == 0;
    }

    [ProveFails("skipped: a branch across loop annotations")]
    static bool ConditionalInvariant(int n, bool check)
    {
        while (n > 0)
        {
            if (check) Prove.Invariant(n == 0);
            Prove.Decreases(n);
            n--;
        }
        return false;
    }
}

public static class LoopBounds
{
    // At int.MaxValue the increment wraps and violates the lower bound.
    [ProveFails("loop invariant is not preserved")]
    static bool InclusiveEnd(int n)
    {
        Prove.Assume(n >= 0);
        int i = 0;
        while (i <= n)
        {
            Prove.Invariant(0 <= i);
            Prove.Decreases((long)n + 1 - i);
            i++;
        }
        return true;
    }
}

public static class LoopGuard
{
    // Evaluating the invariant before i++ would miss the actual read of a[1].
    [ProveFails("skipped: a loop condition must be read-only")]
    static bool GuardWrites(int[] a)
    {
        Prove.Assume(a != null && a.Length == 1 && a[0] == 0);
        int i = 0;
        while (i++ < a.Length)
        {
            Prove.Invariant(i == 0);
            Prove.Invariant(a[i] == 0);
            Prove.Decreases((long)a.Length - i);
            if (i > 0) break;
        }
        return true;
    }
}

public static class LoopState
{
    [Prove]
    static bool BooleanLocal(int n, bool other)
    {
        Prove.Assume(n >= 0);
        bool flag = false;
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            flag = !flag;
            n--;
        }
        return (flag ^ other) == (flag != other);
    }

    // Without an invariant for a[1], its value on exit is unknown.
    [ProveFails("returns false")]
    static bool MemoryOnly(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 1 && a[1] == 0);
        while (a[0] > 0)
        {
            Prove.Invariant(a[0] >= 0);
            Prove.Decreases(a[0]);
            a[0]--;
        }
        return a[1] == 0;
    }

    static void Decrement(ref int n) => n--;

    [ProveFails("returns false")]
    static bool AddressTaken(int n)
    {
        Prove.Assume(n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= -1);
            Prove.Decreases(n);
            Decrement(ref n);
        }
        return n == 0;
    }

    [Prove]
    static bool FlipZero(int n)
    {
        Prove.Assume(n >= 0);
        float x = 0;
        while (n > 0)
        {
            Prove.Invariant(n >= 0 && x == 0f);
            Prove.Decreases(n);
            x = -x;
            n--;
        }
        return x == 0f;
    }
}

public static class LoopReferences
{
    // A ref carried across a back edge is not a temporary. Keeping its
    // entry value at the exit would incorrectly prove this method.
    [ProveFails("skipped: an annotated loop changing a non-numeric local or argument")]
    static bool CarriedRef(int[] a, int n)
    {
        Prove.Assume(a != null && a.Length == 2 && a[0] == 0 && a[1] == 1 && n > 0);
        ref int current = ref a[0];
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Decreases(n);
            current = ref a[1];
            n--;
        }
        return current == 0;
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static bool SwapOutsideFrame(int[] a, int n)
    {
        Prove.Assume(a != null && a.Length == 2 && n == 1);
        while (n > 0)
        {
            Prove.Invariant(n >= 0);
            Prove.Modifies(a, 0, 1);
            Prove.Decreases(n);
            (a[0], a[1]) = (a[1], a[0]);
            n--;
        }
        return true;
    }
}

public static class CheckedLoopExpressions
{
    [Prove, NoThrow, NoOverflow]
    static bool PreviousPlot(int n)
    {
        Prove.Assume(1 <= n && n <= 20000);
        int i = 0;
        while (checked(i + 1) <= n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(checked(i - 1) >= -1);
            Prove.Decreases(checked(n - i));
            i++;
        }
        return i == n;
    }

    [ProveFails("overflows (checked arithmetic)")]
    static void UnsignedPreviousPlot()
    {
        uint i = 0;
        while (i < 2)
        {
            Prove.Invariant(i <= 2);
            Prove.Invariant(checked(i - 1u) < 2);
            Prove.Decreases(2 - (int)i);
            i++;
        }
    }

    [ProveFails("overflows (checked arithmetic)")]
    static void OverflowOnNextIteration()
    {
        int i = 0;
        while (i < 2)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Invariant(checked(i + int.MaxValue) > 0);
            Prove.Decreases(2 - i);
            i++;
        }
    }

    [Prove, NoThrow, NoOverflow]
    static bool AbsoluteDistance(int x)
    {
        Prove.Assume(-10 <= x && x <= 10);
        int i = 0;
        while (i < System.Math.Abs(x))
        {
            Prove.Invariant(0 <= i && i <= System.Math.Abs((long)x));
            Prove.Decreases(System.Math.Abs(x) - i);
            i++;
        }
        return i == (x < 0 ? -x : x);
    }

    [NoThrow, ProveFails("Math.Abs of MinValue")]
    static void AbsoluteMinimum(int x)
    {
        Prove.Assume(x == int.MinValue);
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Invariant(System.Math.Abs(x) >= 0);
            Prove.Decreases(2 - i);
        }
    }

    [ProveFails("overflows (checked arithmetic)")]
    static void OverflowInTest(int n)
    {
        Prove.Assume(n == int.MaxValue);
        int i = 0;
        while (i < checked(2 * n))
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Decreases(n - i);
            i++;
        }
    }
}

public static class DictionaryLoopCoverage
{
    // No array in the short reachability trial can enter the body.
    // The full check must still find a legal input and check the loop.
    [Prove, NoThrow]
    static bool LongerThanSample(int[] values)
    {
        Prove.Assume(values != null && values.Length == 5);
        Prove.Assume(Contract.ForAll(0, values.Length, i => values[i] >= 0));
        var last = new System.Collections.Generic.Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= values.Length);
            Prove.Invariant(last.Count <= i);
            Prove.Decreases(values.Length - i);
            last[values[i]] = i;
        }
        return last.Count <= values.Length;
    }
}

public static class ProductLoops
{
    // The two upper bounds need 17 and 14 bits. A product can therefore
    // use all 31 non-sign bits, even when neither factor is a constant.
    [Prove, NoThrow, NoOverflow]
    static bool OrderedProducts(int x, int y, int u, int v)
    {
        Prove.Assume(0 <= x && x <= u && u < 131072 && 0 <= y && y <= v && v < 16384);
        int result = 0;
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Invariant(i == 0 || result >= x * y);
            Prove.Decreases(2 - i);
            result = u * v;
        }
        return result >= x * y;
    }

    // Increasing the other factor reverses the comparison for a negative multiplier.
    [ProveFails("returns false"), NoOverflow]
    static bool NegativeMultiplier(int x, int y, int z)
    {
        Prove.Assume(x == -2 && y == 3 && z == 4);
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2 - i);
            if (x * y > x * z) return false;
        }
        return true;
    }

    // One bit beyond the signed range. Ordering the factors alone
    // must never discharge either the overflow or the false comparison.
    [ProveFails("overflows (unchecked mul|returns false"), NoOverflow]
    static bool WrappedProductOrder(int x, int y, int z)
    {
        Prove.Assume(x == 65536 && y == 32767 && z == 32768);
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2 - i);
            if (x * y > x * z) return false;
        }
        return true;
    }

    // Both widths occur in one loop. Equal factors give equal products
    // even if the previous results were stored in different locations.
    [Prove, NoThrow]
    static bool StoredProducts(int[] xs, int k, int factor)
    {
        Prove.Assume(xs != null && 0 <= k && k < xs.Length && xs.Length <= 100000);
        var narrow = new int[xs.Length];
        var wide = new long[xs.Length];
        for (int i = 0; i < xs.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= xs.Length);
            Prove.Invariant(i <= k || narrow[k] == unchecked(xs[k] * factor));
            Prove.Invariant(i <= k || wide[k] == System.Math.BigMul(xs[k], factor));
            Prove.Modifies(narrow, 0, narrow.Length);
            Prove.Modifies(wide, 0, wide.Length);
            Prove.Decreases(xs.Length - i);
            narrow[i] = unchecked(xs[i] * factor);
            wide[i] = System.Math.BigMul(xs[i], factor);
        }
        return narrow[k] == unchecked(xs[k] * factor) && wide[k] == System.Math.BigMul(xs[k], factor);
    }

    // An arbitrary function could take any value at (3, 5). These checks
    // need actual multiplication, including for the reported counterexample.
    [Prove]
    static bool NeedsArithmetic(int x, int y, int n)
    {
        Prove.Assume(x == 3 && y == 5 && 1 <= n && n <= 10);
        int result = 0;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(i == 0 || result == 15);
            Prove.Decreases(n - i);
            result = x * y;
        }
        return result == 15;
    }

    [ProveFails("overflows (checked arithmetic)")]
    static void CheckedProductOverflow(int x, int y)
    {
        Prove.Assume(x == 65536 && y == 65536);
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2 - i);
            _ = checked(x * y);
        }
    }
}

static class ImplicitCounters
{
    static int Count(int n)
    {
        int i = 0;
        while (i < n) i++;
        return i;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CounterRange(int n) => Count(n) == (n < 0 ? 0 : n);

    static long Balance(int n)
    {
        long result = 9;
        for (int row = 0; row < n; row++)
        {
            result += 2;
            for (int column = 0; column < 3; column++)
                result -= 4;
        }
        return result;
    }

    [Prove, NoThrow, NoOverflow]
    static bool NestedBalance(int n) => Balance(n) == (n < 0 ? 9L : 9L - 10L * n);

    [ProveFails("returns false")]
    static bool WrongBalance(int n)
    {
        Prove.Assume(n == 1);
        return Balance(n) == 0;
    }

    [Prove, NoThrow]
    static bool WrapCounter(int n)
    {
        int value = int.MaxValue;
        for (int i = 0; i < n; i++) value = unchecked(value + 3);
        return value == (n <= 0 ? int.MaxValue : unchecked(int.MaxValue + n * 3));
    }
}

static class ReferenceTables
{
    static int Fold(int n)
    {
        int value = 0;
        for (int i = 0; i < n; i++) value = i - value;
        return value;
    }

    [Prove, NoThrow]
    static bool AlternatingFold(int[] table)
    {
        Prove.Assume(table != null);
        Prove.Assume(1 <= table.Length && table.Length <= 10001 && table[0] == 0);
        int n = table.Length - 1;
        Prove.Assume(Contract.ForAll(0, n, i => table[i + 1] == i - table[i]));
        return Fold(n) == table[n];
    }

    [ProveFails("returns false")]
    static bool IncorrectTable(int n, int[] table)
    {
        Prove.Assume(table != null);
        Prove.Assume(n == 2 && table.Length == 3 && table[0] == 0);
        Prove.Assume(Contract.ForAll(0, n, i => table[i + 1] == table[i] - i));
        return Fold(n) == table[n];
    }

    static int[] Prefix(int n)
    {
        var values = new int[n + 1];
        for (int k = 1; k < values.Length; k++)
            values[k] = values[k - 1] + 1;
        return values;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PreviousCell(int n)
    {
        Prove.Assume(0 <= n && n <= 100000);
        int[] a = Prefix(n);
        return a[0] == 0 && Contract.ForAll(1, a.Length, i => a[i] == a[i - 1] + 1);
    }
}

static class RollingBuffer
{
    // Column zero stays clear. Every other column toggles the bits
    // set in the round number, reusing the same temporary buffer.
    static int Last(int rounds, int width)
    {
        var cells = new int[width];
        for (int r = 1; r < rounds; r++)
            for (int column = 1; column < width; column++)
                cells[column] ^= r;
        return cells[width - 1];
    }

    [Prove, NoThrow, NoOverflow]
    static bool ToggleRounds(int rounds, int width, int[] table)
    {
        Prove.Assume(table != null);
        Prove.Assume(1 <= rounds && rounds <= 100 && 1 <= width && width <= 8);
        Prove.Assume(table.Length == 8 * (rounds - 1) + width);
        Prove.Assume(Contract.ForAll(0, table.Length, k =>
            k < 8 || (k & 7) == 0 ? table[k] == 0 : table[k] == (table[k - 8] ^ (k >> 3))));
        return Last(rounds, width) == table[table.Length - 1];
    }

    [ProveFails("returns false")]
    static bool MissingToggle(int rounds, int width, int[] table)
    {
        Prove.Assume(table != null);
        Prove.Assume(rounds == 2 && width == 2 && table.Length == 8 * (rounds - 1) + width);
        Prove.Assume(Contract.ForAll(0, table.Length, k => table[k] == 0));
        return Last(rounds, width) == table[table.Length - 1];
    }
}

static class BoundarySearch
{
    static int Cut(int[] values, int limit)
    {
        int lo = 0, hi = values.Length;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (values[mid] <= limit) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    static int[] Cuts(int[] values, int[] limits)
    {
        var result = new int[limits.Length];
        for (int i = 0; i < limits.Length; i++)
            result[i] = Cut(values, limits[i]);
        return result;
    }

    // No ordering assumption. Only the two immediate neighbors are known.
    [Prove, NoThrow, NoOverflow]
    static bool NeighboringValues(int[] values, int[] limits, int j)
    {
        Prove.Assume(values != null && limits != null);
        Prove.Assume(0 <= j && j < limits.Length);
        int cut = Cuts(values, limits)[j];
        return 0 <= cut && cut <= values.Length &&
            (cut == 0 || values[cut - 1] <= limits[j]) &&
            (cut == values.Length || values[cut] > limits[j]);
    }

    [ProveFails("returns false")]
    static bool MisplacedEquality(int[] values)
    {
        Prove.Assume(values != null && values.Length == 1 && values[0] == 0);
        return Cut(values, 0) == 0;
    }
}

static class UndoLog
{
    // A negative entry cancels the last recorded value.
    static int[] Record(int[] events)
    {
        var log = new int[events.Length];
        int count = 0;
        for (int i = 0; i < events.Length; i++)
        {
            if (events[i] < 0) count--;
            else log[count++] = events[i];
        }
        return log;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RetainedEntry(int[] events, int[] sizes, int p)
    {
        Prove.Assume(events != null && sizes != null && events != sizes);
        Prove.Assume(events.Length < 100000 && sizes.Length == events.Length + 1 && sizes[0] == 0);
        Prove.Assume(0 <= p && p < events.Length);
        Prove.Assume(Contract.ForAll(0, sizes.Length, j => 0 <= sizes[j] && sizes[j] <= j));
        Prove.Assume(Contract.ForAll(0, events.Length, j =>
            sizes[j + 1] == sizes[j] + (events[j] < 0 ? -1 : 1)));
        int[] result = Record(events);
        return Contract.Exists(p + 1, sizes.Length, j => sizes[j] <= sizes[p]) ||
            result[sizes[p]] == events[p];
    }

    [ProveFails("returns false")]
    static bool ReusedSlot()
    {
        return Record(new[] { 7, -1, 9 })[0] == 7;
    }
}

static class VolumeDiscount
{
    // Find the smallest per-item discount that meets a spending limit,
    // returning the cap if no discount is sufficient.
    static int Discount(int[] prices, int limit)
    {
        int lo = 0, hi = 8;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            long total = 0;
            for (int i = 0; i < prices.Length; i++)
                total += prices[i] - mid;
            if (total <= limit) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MinimumDiscount(int[] prices, int limit, int candidate, long[] costs)
    {
        Prove.Assume(prices != null && costs != null && prices.Length <= 10000);
        Prove.Assume(0 <= candidate && candidate <= 8 && limit >= 0);
        Prove.Assume(Contract.ForAll(0, prices.Length, i => prices[i] >= 8));
        Prove.Assume(costs.Length == prices.Length + 1 && costs[0] == 0);
        Prove.Assume(Contract.ForAll(0, costs.Length, i => 0 <= costs[i] && costs[i] <= 21474836470000L));
        Prove.Assume(Contract.ForAll(0, prices.Length, i =>
            costs[i + 1] == costs[i] + (prices[i] - candidate)));
        int discount = Discount(prices, limit);
        return 0 <= discount && discount <= 8 &&
            (discount <= candidate) == (candidate == 8 || costs[prices.Length] <= limit);
    }

    [ProveFails("returns false")]
    static bool RejectExactSpend()
    {
        return Discount(new[] { 12, 16 }, 22) > 3;
    }
}

static class PriceDrops
{
    static int Delay(int[] prices, int start)
    {
        int next = start + 1;
        while (next < prices.Length && prices[next] >= prices[start])
            next++;
        return next == prices.Length ? 0 : next - start;
    }

    static int[] Delays(int[] prices)
    {
        var result = new int[prices.Length];
        for (int i = prices.Length - 1; i >= 0; i--)
            result[i] = Delay(prices, i);
        return result;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstLowerPrice(int[] prices, int i, int j)
    {
        Prove.Assume(prices != null && 0 <= i && i < prices.Length && 0 <= j && j < prices.Length);
        int d = Delays(prices)[i];
        return 0 <= d && d < prices.Length - i &&
            (d == 0 || prices[i + d] < prices[i]) &&
            (j <= i || d != 0 && i + d <= j || prices[j] >= prices[i]);
    }

    [ProveFails("returns false")]
    static bool EqualPriceIsLower()
    {
        return Delays(new[] { 5, 5 })[0] == 1;
    }
}

static class RecentLows
{
    // Keep prices that have no strictly cheaper day after them.
    static int[] Candidates(int[] prices)
    {
        var buffer = new int[prices.Length];
        int count = 0;
        for (int i = 0; i < prices.Length; i++)
        {
            int price = prices[i];
            while (count > 0 && buffer[count - 1] > price)
                count--;
            buffer[count++] = price;
        }
        return buffer.AsSpan(0, count).ToArray();
    }

    [Prove, SeparateInputs, NoThrow, NoOverflow]
    static bool RetainEqualPrices(int[] prices, int[] rows, int[] lengths, int[] keep, int k)
    {
        Prove.Assume(prices != null && rows != null && lengths != null && keep != null &&
            prices.Length <= 100 && 0 <= k && k <= prices.Length &&
            rows.Length == 128 * prices.Length + prices.Length &&
            lengths.Length == prices.Length + 1 && lengths[0] == 0 && keep.Length == prices.Length &&
            Contract.ForAll(0, prices.Length, i =>
                0 <= keep[i] && keep[i] <= lengths[i] && lengths[i] <= i && lengths[i + 1] == keep[i] + 1) &&
            Contract.ForAll(0, prices.Length, i =>
                keep[i] == 0 || rows[128 * i + keep[i] - 1] <= prices[i]) &&
            Contract.ForAll(0, 128 * prices.Length, x =>
                (x & 127) < keep[x >> 7] || (x & 127) >= lengths[x >> 7] || rows[x] > prices[x >> 7]) &&
            Contract.ForAll(0, rows.Length, x => x < 128 || (x & 127) >= lengths[x >> 7] ||
                rows[x] == ((x & 127) == keep[(x >> 7) - 1] ? prices[(x >> 7) - 1] : rows[x - 128])));
        var result = Candidates(prices);
        return result.Length == lengths[prices.Length] &&
            (k >= result.Length || result[k] == rows[128 * prices.Length + k]);
    }
}
