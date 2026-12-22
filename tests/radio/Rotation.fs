module Rotation

open Radio

let fingerprint (title: string) =
    System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes title)
    |> System.Convert.ToHexString

// An untitled song uses the same text as an empty title.
let titleText (song: Song) = if isNull song.Title then "" else song.Title

let (|MatchesTitle|_|) (title: string) (stored: string) : bool = stored = fingerprint title
let (|MissedAirtime|_|) (catalog: Catalog) song : bool = missedSlot catalog.LastAired song
let (|InCatalog|_|) (catalog: Catalog) song = Map.tryFind song.Code catalog.Titles

let choose catalog song =
    match song with
    | InCatalog catalog (MatchesTitle (titleText song)) -> Repeat
    | InCatalog catalog _ -> TitleMismatch
    | MissedAirtime catalog -> TooLate
    | _ -> FreshPick
