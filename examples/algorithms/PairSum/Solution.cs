using System.Diagnostics.Contracts;

public class ListNode
{
    public int val;
    public ListNode? next;

    public ListNode(int val = 0, ListNode? next = null)
    {
        this.val = val;
        this.next = next;
    }
}

/// <summary>LeetCode 2130. Read opposite positions from a snapshot of the values.</summary>
public class Solution
{
    /// <summary>The two indices of a twin pair add up to the final index.</summary>
    public int PairSum(ListNode head) => Maximum(Snapshot(head));

    internal static int[] Snapshot(ListNode? head)
    {
        var values = new List<int>();
        for (ListNode? p = head; p != null; p = p.next) values.Add(p.val);
        return values.ToArray();
    }

    /// <summary>Scanning only the first half visits each pair exactly once.</summary>
    internal static int Maximum(int[] values)
    {
        var sums = new int[values.Length / 2];
        for (int i = 0; i < sums.Length; i++)
        {
#if PROOF
            Prove.Invariant(Contract.ForAll(0, i, j => sums[j] == (long)values[j] + values[values.Length - 1 - j]));
            Prove.Modifies(sums, 0, sums.Length);
#endif
            sums[i] = values[i] + values[values.Length - 1 - i];
        }
        return sums.Max();
    }
}
