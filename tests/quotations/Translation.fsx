// Exercise the IL and the verdict reader separately from the CLI.
#load "../../src/DotNetProve.Quotations/Emit.fs"
#load "../../src/DotNetProve.Quotations/Quotations.fs"

open System
open System.IO
open System.Reflection
open System.Text.Json
open Microsoft.FSharp.Linq.RuntimeHelpers
open Microsoft.FSharp.Quotations
open DotNetProve.Quotations

let compareResults (quotation: Expr<int -> int -> bool>) =
    let expected = LeafExpressionConverter.EvaluateQuotation quotation :?> (int -> int -> bool)
    let temp = Directory.CreateTempSubdirectory()
    try
        let path = Path.Combine(temp.FullName, "Quotation.dll")
        DotNetProve.QuotationEmitter.emitSpec path quotation |> ignore
        let assembly = Assembly.Load(File.ReadAllBytes path)
        let methodInfo = assembly.GetType("Spec").GetMethod("Property")
        let actual = methodInfo.CreateDelegate<Func<int, int, bool>>()
        let edges = [Int32.MinValue; -2; -1; 0; 1; 2; Int32.MaxValue]
        for x in edges do
            for y in edges do
                if expected x y <> actual.Invoke(x, y) then
                    failwithf "Different result at %d, %d for %A" x y quotation
    finally
        temp.Delete(true)

compareResults <@ fun x y -> x + 1 > y @>
compareResults <@ fun x y -> -x <= y - 1 @>
compareResults <@ fun x y -> x * y >= x @>
compareResults <@ fun x y -> x <> y && not (y < 0) @>
compareResults <@ fun x y -> (x < 0) <> (x = y) || (x > y) = (y = 1) @>
compareResults <@ fun x y -> let z = if x > y then y else x in z + 1 = x @>

let signature = "Spec::Property(Int32)Boolean"
let read exitCode (json: string) =
    use doc = JsonDocument.Parse json
    verdict signature exitCode doc.RootElement

let valid = """{"expectationsMet":true,"error":null,"checks":[{
    "assembly":"Quotation","signature":"Spec::Property(Int32)Boolean",
    "status":"proved","message":"proved","expectedFailure":false,
    "problems":[],"diagnostics":[],"assumptions":[]}]}"""
if read 0 valid <> Proved then failwith "Did not accept the matching proof"
// Exercise the timeout report without racing the real solver against a timer.
let expired = """{"expectationsMet":false,"error":null,"checks":[{
    "assembly":"Quotation","signature":"Spec::Property(Int32)Boolean",
    "status":"skipped","message":"skipped: budget expired","expectedFailure":false,
    "problems":[],"diagnostics":[],"assumptions":[]}]}"""
if read 1 expired <> Unresolved "skipped: budget expired" then failwith "Lost the timeout reason"

for bad in [
    """{"expectationsMet":true,"error":null,"checks":[]}"""
    valid.Replace("\"error\":null", "\"error\":null,\"partial\":true")
    valid.Replace("Property", "Other")
    valid.Replace("proved", "conditional")
    valid.Replace("proved", "skipped")
    valid.Replace("proved", "unknown")
    valid.Replace("\"assumptions\":[]", "\"assumptions\":[{}]")
    valid.Replace("\"expectedFailure\":false", "\"expectedFailure\":true")
] do
    match read 0 bad with
    | Unresolved _ -> ()
    | other -> failwithf "Unexpected %A for report %s" other bad

// A successful exit alone cannot establish that edits were actually checked.
let mutation = """{"expectationsMet":true,"partial":false,"errors":[],"excludedSpecs":[],
"mutations":[{"method":"Spec::Implementation(Int32)Int32","status":"killed",
"specs":["Spec::Property(Int32)Boolean"],"unresolved":null,"trustedContracts":null,"opaqueAssumptions":null}]}"""
let readMutations code (json: string) =
    use doc = JsonDocument.Parse json
    mutationVerdict signature code doc.RootElement
match readMutations 0 mutation with
| Analyzed report when report.GetProperty("mutations").GetArrayLength() = 1 -> ()
| other -> failwithf "A complete mutation report should remain readable: %A" other
for bad in [
    mutation.Replace("\"partial\":false", "\"partial\":true")
    mutation.Replace("killed", "inconclusive")
    mutation.Replace("killed", "survived")
    mutation.Replace("Spec::Property", "Other::Property")
    mutation.Replace("Spec::Implementation", "Spec::Property")
    mutation.Replace("\"trustedContracts\":null", "\"trustedContracts\":[\"other\"]")
    mutation.Replace("\"opaqueAssumptions\":null", "\"opaqueAssumptions\":[\"other\"]")
    mutation.Replace("\"unresolved\":null", "\"unresolved\":[\"timeout\"]")
    """{"expectationsMet":true,"partial":false,"errors":[],"excludedSpecs":[],"mutations":[]}"""
] do
    match readMutations 0 bad with
    | Incomplete _ -> ()
    | other -> failwithf "Unexpected %A for mutation report %s" other bad
