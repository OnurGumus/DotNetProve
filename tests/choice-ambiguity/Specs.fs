namespace global

// A global String collides with the primitive name in decoded signatures.
[<CustomEquality; NoComparison>]
type String =
    { Value: int }
    override x.Equals(_: obj) =
        if x.Value = 42 then failwith "custom equality"
        false
    override x.GetHashCode() = x.Value

module ChoiceAmbiguity =
    [<NoThrow; ProveFails("skipped: ambiguous element type String")>]
    let compareChoices (x: Choice<String,int>) (y: Choice<String,int>) = x = y

    [<NoThrow; ProveFails("skipped: ambiguous element type String")>]
    let nested (x: Choice<int,Choice<String,int>>) (y: Choice<int,Choice<String,int>>) = x = y

    type Wrapped = { Item: String }

    [<NoThrow; ProveFails("skipped: ambiguous element type String")>]
    let wrapped (x: Choice<Wrapped,int>) (y: Choice<Wrapped,int>) = x = y
