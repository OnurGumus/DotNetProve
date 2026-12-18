public class Trie
{
    private sealed class Node
    {
        public readonly Node?[] Children = new Node?[26];
        public bool IsWord;
    }

    private readonly Node root = new();

    public void Insert(string word)
    {
        var node = root;
        foreach (char c in word)
            node = node.Children[c - 'a'] ??= new Node();
        node.IsWord = true;
    }

    public bool Search(string word) => Find(word)?.IsWord == true;

    public bool StartsWith(string prefix) => Find(prefix) != null;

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
