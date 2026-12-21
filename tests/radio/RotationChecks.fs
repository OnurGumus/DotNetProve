module RotationChecks

open Radio
open Rotation

[<Prove>]
let nonNullTitle song = not (isNull (titleText song))

[<Prove>]
let lookupAgrees (catalog: Catalog) code =
    match Map.tryFind code catalog.Titles with
    | Some _ -> Map.containsKey code catalog.Titles
    | None -> not (Map.containsKey code catalog.Titles)

// Compare the union directly and by pattern matching in independent checks.
[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let freshIsOnTime catalog song =
    choose catalog song <> FreshPick || not (missedSlot catalog.LastAired song)

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let freshIsOnTimeMatch catalog song =
    match choose catalog song with
    | FreshPick -> not (missedSlot catalog.LastAired song)
    | _ -> true

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let freshIsUnlisted catalog song =
    choose catalog song <> FreshPick || not (Map.containsKey song.Code catalog.Titles)

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let freshIsUnlistedMatch catalog song =
    match choose catalog song with
    | FreshPick -> not (Map.containsKey song.Code catalog.Titles)
    | _ -> true

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let listedIsCompared (catalog: Catalog) song =
    let pick = choose catalog song
    not (Map.containsKey song.Code catalog.Titles) || pick = Repeat || pick = TitleMismatch

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let listedIsComparedMatch (catalog: Catalog) song =
    not (Map.containsKey song.Code catalog.Titles) ||
    match choose catalog song with
    | Repeat | TitleMismatch -> true
    | _ -> false

let pastCutoff (catalog: Catalog) song =
    match catalog.LastAired with
    | Some last -> song.Airtime <= last
    | None -> false

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let lateHasCutoff catalog song =
    choose catalog song <> TooLate || pastCutoff catalog song

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let lateHasCutoffMatch catalog song =
    match choose catalog song with
    | TooLate -> pastCutoff catalog song
    | _ -> true

[<Prove>]
let unlistedLate (catalog: Catalog) song =
    Prove.Assume(not (Map.containsKey song.Code catalog.Titles))
    Prove.Assume(missedSlot catalog.LastAired song)
    choose catalog song = TooLate

[<Prove>]
let unlistedLateMatch (catalog: Catalog) song =
    Prove.Assume(not (Map.containsKey song.Code catalog.Titles))
    Prove.Assume(missedSlot catalog.LastAired song)
    match choose catalog song with TooLate -> true | _ -> false

[<Prove>]
let unlistedOnTime (catalog: Catalog) song =
    Prove.Assume(not (Map.containsKey song.Code catalog.Titles))
    Prove.Assume(not (missedSlot catalog.LastAired song))
    choose catalog song = FreshPick

[<Prove>]
let unlistedOnTimeMatch (catalog: Catalog) song =
    Prove.Assume(not (Map.containsKey song.Code catalog.Titles))
    Prove.Assume(not (missedSlot catalog.LastAired song))
    match choose catalog song with FreshPick -> true | _ -> false

// The catalog already contains the song. Its title takes precedence over airtime.
let listed (song: Song) stored =
    { LastAired = Some song.Airtime; Titles = Map.empty.Add(song.Code, stored) }

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let sameRecording song =
    choose (listed song (fingerprint (titleText song))) song = Repeat

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let sameRecordingMatch song =
    match choose (listed song (fingerprint (titleText song))) song with Repeat -> true | _ -> false

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let differentRecording (song: Song) stored =
    stored = fingerprint (titleText song) || choose (listed song stored) song = TitleMismatch

[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let differentRecordingMatch (song: Song) stored =
    stored = fingerprint (titleText song) ||
    match choose (listed song stored) song with TitleMismatch -> true | _ -> false

[<Prove; OpaqueDeterministic("Rotation::fingerprint"); ProveFails>]
let listedAlwaysRepeats (catalog: Catalog) song =
    not (Map.containsKey song.Code catalog.Titles) || choose catalog song = Repeat
