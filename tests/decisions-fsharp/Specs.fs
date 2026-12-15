module Decisions

type Role = Employee | Manager | Admin

let canApprove role ownRequest =
    match role with
    | Employee -> false
    | Manager | Admin -> not ownRequest

[<DecisionTable>]
let approval role ownRequest =
    let reviewer = match role with Employee -> false | _ -> true
    Prove.Rule("not a reviewer", not reviewer)
    Prove.Rule("own request", reviewer && ownRequest)
    Prove.Rule("approve", reviewer && not ownRequest)
    canApprove role ownRequest = (reviewer && not ownRequest)

[<DecisionTable>]
let adminBypass role ownRequest =
    let reviewer = match role with Employee -> false | _ -> true
    let actual = match role with Admin -> true | _ -> canApprove role ownRequest
    Prove.Rule("deny", not reviewer || ownRequest)
    Prove.Rule("approve", reviewer && not ownRequest)
    actual = (reviewer && not ownRequest)

[<DecisionTable>]
let gap reviewer ownRequest =
    Prove.Rule("not a reviewer", not reviewer)
    Prove.Rule("approve", reviewer && not ownRequest)

[<DecisionTable>]
let conflict reviewer ownRequest =
    Prove.Rule("deny", not reviewer || ownRequest)
    Prove.Rule("approve", reviewer)

[<DecisionTable>]
let unreachable reviewer =
    Prove.Assume(reviewer)
    Prove.Rule("approve", reviewer)
    Prove.Rule("deny", not reviewer)

[<DecisionTable>]
let identities (actor: string) (requester: string) =
    Prove.Rule("same user", (actor = requester))
    Prove.Rule("different user", actor <> requester)
