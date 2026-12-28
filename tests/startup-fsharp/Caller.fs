module Caller

[<ProveFails("skipped: cannot rule out writes in the static constructor of Shop.Writes")>]
let callsWriter (text: string) =
    Prove.Assume(not (isNull text))
    seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> Shop.Writes.matches text i)
