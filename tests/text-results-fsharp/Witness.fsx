#load "../../annotations/Prove.fs"
#load "RegexWitness.fs"

open System.IO
open System.Text.RegularExpressions
open RegexWitness

// Run the uninstrumented code with both reported witnesses.
let fields = Regex(@"when input = \{ T0 = (null|""[^""]*""), T1 = (null|""[^""]*"") \}")
let decode (value: string) = if value = "null" then null else value.Trim('"')
let rows = File.ReadAllLines(fsi.CommandLineArgs[1]) |> Array.filter (fun row -> row.StartsWith("ok   swap ("))
if rows.Length <> 2 then failwith "expected both widths"
for row in rows do
    let m = fields.Match row
    if not m.Success then failwith row
    let input: Input = { T0 = decode m.Groups[1].Value; T1 = decode m.Groups[2].Value }
    if not (areFrom input (read input)) || areFrom input (swap input) then failwith row
    if not (noDigits input.T1) then failwith "digits survived replacement"
printfn "ok   regex counterexamples replay at both widths"
