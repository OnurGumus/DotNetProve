#nullable enable
using System;

// A conversion after a branch must preserve the selected value or identity.
static class BranchValues
{
    [Prove]
    static bool SliceWrite(bool first)
    {
        var pair = new int[2];
        Span<int> selected = first ? pair.AsSpan(0, 1) : pair.AsSpan(1, 1);
        selected[0] = 7;
        return pair[0] == (first ? 7 : 0) && pair[1] == (first ? 0 : 7);
    }

    [ProveFails("returns false")]
    static bool SliceAlwaysFirst(bool first)
    {
        var pair = new int[2];
        Span<int> selected = first ? pair.AsSpan(0, 1) : pair.AsSpan(1, 1);
        selected[0] = 7;
        return pair[0] == 7;
    }

    // Equal text need not mean equal references. Casting to object selects
    // reference equality even when both strings have the same contents.
    [Prove]
    static bool SelectedString(string text, bool useInput)
    {
        Prove.Assume(text == "same" && (object)text != (object)"same");
        string selected = useInput ? text : "same";
        return ((object)selected == (object)text) == useInput;
    }

    sealed class Cell { }

    [Prove]
    static bool SelectedObject(bool first)
    {
        var left = new Cell();
        var right = new Cell();
        object selected = first ? left : right;
        return (selected == left) == first && (selected == right) != first;
    }

    [ProveFails("returns false")]
    static bool ByteRoundTrip(int value)
    {
        Prove.Assume(value == 256);
        return (int)(byte)value == value;
    }
}
