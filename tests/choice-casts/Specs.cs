using System;
using Pick = Microsoft.FSharp.Core.FSharpChoice<int, string>;

// C# can name the nested case classes and emit isinst and castclass directly.
static class ChoiceCasts
{
    [Prove, NoThrow]
    static bool AsCase(Pick? input)
    {
        var first = input as Pick.Choice1Of2;
        return input == null || !input.IsChoice1Of2
            ? ReferenceEquals(first, null)
            : ReferenceEquals(first, input) && first!.Item == ((Pick.Choice1Of2)input).Item;
    }

    [Prove, NoThrow]
    static bool FailedTestIsNull(Pick input)
    {
        var first = input as Pick.Choice1Of2;
        var second = input as Pick.Choice2Of2;
        return !ReferenceEquals(first, second) && (first == null) == input.IsChoice2Of2;
    }

    [Prove, NoThrow]
    static bool CastOrCatch(Pick? input)
    {
        try
        {
            var first = (Pick.Choice1Of2?)input;
            return input == null ? first == null : input.IsChoice1Of2 && ReferenceEquals(first, input);
        }
        catch (InvalidCastException)
        {
            return input != null && input.IsChoice2Of2;
        }
    }

    [MustThrow(typeof(NullReferenceException))]
    static int FailedTestDereference(Pick input) => input.IsChoice1Of2
        ? (input as Pick.Choice2Of2)!.Item.Length
        : (input as Pick.Choice1Of2)!.Item;

    [MustThrow(typeof(InvalidCastException))]
    static int WrongCase() => ((Pick.Choice1Of2)Pick.NewChoice2Of2("other")).Item;
}
