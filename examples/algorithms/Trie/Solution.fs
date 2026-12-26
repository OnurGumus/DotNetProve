namespace LeetCode.Trie

/// Each child slot represents one lowercase letter.
[<Sealed; AllowNullLiteral>]
type private Node =
    val Children: Node[]
    val mutable IsWord: bool
    new() = { Children = Array.zeroCreate 26; IsWord = false }

/// A reachable node represents a prefix. The flag distinguishes complete words.
type Trie =
    val private root: Node
    new() = { root = Node() }

    /// Create only missing edges so repeated inserts preserve all existing words.
    member this.Insert(word: string) =
        let mutable node = this.root
        let mutable i = 0
        while i < word.Length do
            let slot = int word[i] - int 'a'
            if obj.ReferenceEquals(node.Children[slot], null) then node.Children[slot] <- Node()
            node <- node.Children[slot]
            i <- i + 1
        node.IsWord <- true

    member private this.Find(text: string) =
        let mutable node = this.root
        let mutable i = 0
        while not (obj.ReferenceEquals(node, null)) && i < text.Length do
            node <- node.Children[int text[i] - int 'a']
            i <- i + 1
        node

    /// A word must end at a marked node.
    member this.Search(word: string) =
        let node = this.Find(word)
        not (obj.ReferenceEquals(node, null)) && node.IsWord

    /// For a nonempty prefix the path alone suffices.
    member this.StartsWith(prefix: string) = not (obj.ReferenceEquals(this.Find(prefix), null))
