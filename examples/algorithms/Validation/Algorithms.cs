public class Link
{
    public int Key;
    public Link? Next;
}

public class Tree
{
    public int Key;
    public Tree? Left, Right;
}

public class Branch
{
    public List<Branch?> Children = [];
}

public static class Algorithms
{
    public static Link? Middle(Link? head)
    {
        var slow = head;
        var fast = head;
        while (fast?.Next != null)
        {
            slow = slow!.Next;
            fast = fast.Next.Next;
        }
        return slow;
    }

    public static Link? SwapPairs(Link? head)
    {
        if (head?.Next == null) return head;
        var second = head.Next;
        head.Next = SwapPairs(second.Next);
        second.Next = head;
        return second;
    }

    public static Link? Partition(Link? head, int pivot)
    {
        var low = new Link();
        var high = new Link();
        var a = low;
        var b = high;
        while (head != null)
        {
            if (head.Key < pivot)
            {
                a.Next = head;
                a = head;
            }
            else
            {
                b.Next = head;
                b = head;
            }
            head = head.Next;
        }
        b.Next = null;
        a.Next = high.Next;
        return low.Next;
    }

    public static Link? RotateOne(Link? head)
    {
        if (head?.Next == null) return head;
        var prev = head;
        while (prev.Next!.Next != null) prev = prev.Next;
        var tail = prev.Next;
        prev.Next = null;
        tail.Next = head;
        return tail;
    }

    public static Link? InsertionSort(Link? head)
    {
        var dummy = new Link();
        while (head != null)
        {
            var next = head.Next;
            var p = dummy;
            while (p.Next != null && p.Next.Key <= head.Key) p = p.Next;
            head.Next = p.Next;
            p.Next = head;
            head = next;
        }
        return dummy.Next;
    }

    public static bool Search(Tree? root, int key)
    {
        while (root != null)
        {
            if (root.Key == key) return true;
            root = key < root.Key ? root.Left : root.Right;
        }
        return false;
    }

    public static Tree Insert(Tree? root, int key)
    {
        if (root == null) return new Tree { Key = key };
        if (key < root.Key) root.Left = Insert(root.Left, key);
        else if (key > root.Key) root.Right = Insert(root.Right, key);
        return root;
    }

    public static void Flatten(Tree? root)
    {
        while (root != null)
        {
            if (root.Left != null)
            {
                var last = root.Left;
                while (last.Right != null) last = last.Right;
                last.Right = root.Right;
                root.Right = root.Left;
                root.Left = null;
            }
            root = root.Right;
        }
    }

    public static int FirstDescent(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if (a[i] < a[i - 1]) return i;
        return -1;
    }

    public static int RightmostMax(int[] a)
    {
        if (a.Length == 0) return -1;
        int best = 0;
        for (int i = 1; i < a.Length; i++)
            if (a[i] >= a[best]) best = i;
        return best;
    }

    public static int LowerBound(int[] a, int key)
    {
        int lo = 0, hi = a.Length;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (a[mid] < key) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    public static int Peak(int[] a)
    {
        if (a.Length == 0) return -1;
        int lo = 0, hi = a.Length - 1;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (a[mid] < a[mid + 1]) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    public static int Median(int a, int b, int c)
    {
        if (a > b) (a, b) = (b, a);
        if (b > c) (b, c) = (c, b);
        return a > b ? a : b;
    }

    public static int SaturatingAdd(int a, int b)
    {
        long sum = (long)a + b;
        if (sum > int.MaxValue) return int.MaxValue;
        if (sum < int.MinValue) return int.MinValue;
        return (int)sum;
    }

    // Familiar operations used to check the test setup.
    public static Link? Reverse(Link? head)
    {
        Link? result = null;
        while (head != null)
        {
            var rest = head.Next;
            head.Next = result;
            result = head;
            head = rest;
        }
        return result;
    }

    public static Tree? Mirror(Tree? root)
    {
        if (root == null) return null;
        var left = Mirror(root.Left);
        root.Left = Mirror(root.Right);
        root.Right = left;
        return root;
    }

    public static void Remove(Branch? root, int i)
    {
        if (root != null && i >= 0 && i < root.Children.Count)
            root.Children.RemoveAt(i);
    }

    public static void Move(Branch source, int i, Branch dest, int j)
    {
        var item = source.Children[i];
        source.Children.RemoveAt(i);
        dest.Children.Insert(j, item);
    }
}
