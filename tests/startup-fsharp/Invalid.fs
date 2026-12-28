namespace Shop

module Invalid =
    [<Literal>]
    let Limit = 5
    let day = System.DateTime(2025, 2, 29)

    [<ProveFails("skipped: the static constructor of Shop.Invalid")>]
    let invalidCalendar () = true
