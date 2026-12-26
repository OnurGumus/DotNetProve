/// <summary>Stores lowercase words by sharing a path for each common prefix.</summary>
/// <remarks>A path records a prefix. Only its final node can tell us whether
/// that prefix was also inserted as a complete word.</remarks>
public class Trie
{
    private sealed class Node
    {
        public readonly Node?[] Children = new Node?[26];
        public bool IsWord;
    }

    private readonly Node root = new();

    /// <summary>Creates missing edges and marks the end of the word.</summary>
    /// <remarks>Reusing existing nodes keeps longer words intact when a
    /// shorter prefix is inserted later. Repeated insertion has no extra effect.</remarks>
    public void Insert(string word)
    {
        var node = root;
        foreach (char c in word)
            node = node.Children[c - 'a'] ??= new Node();
        node.IsWord = true;
    }

    /// <summary>Checks whether this exact word has been inserted.</summary>
    public bool Search(string word) => Find(word)?.IsWord == true;

    /// <summary>Checks whether any inserted word starts with this nonempty prefix.</summary>
    public bool StartsWith(string prefix) => Find(prefix) != null;

    /// <summary>Follows one edge per letter, stopping at the first missing edge.</summary>
    private Node? Find(string text)
    {
        var node = root;
        foreach (char c in text)
        {
            node = node.Children[c - 'a'];
            if (node == null)
                return null;
        }
        return node;
    }
}
