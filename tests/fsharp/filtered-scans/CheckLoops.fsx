// SDK 11 inlines List.exists and List.forall. Check that these cases
// actually reach the optimized loop recognizer instead of a delegate.
open System
open System.Reflection
open System.Reflection.Emit

let assembly = Assembly.LoadFrom fsi.CommandLineArgs[1]
let loops =
    assembly.GetType("FilteredScans").GetMethods(BindingFlags.Public ||| BindingFlags.NonPublic ||| BindingFlags.Static)
    |> Array.filter (fun m -> m.Name.StartsWith("loop@", StringComparison.Ordinal))
    |> Array.map (fun m -> m.GetMethodBody().GetILAsByteArray())

let check literal (conversion: OpCode) =
    let pattern = Array.concat [ [| byte OpCodes.Ldc_I8.Value |]; BitConverter.GetBytes(int64 literal); [| byte conversion.Value |] ]
    if not (loops |> Array.exists (Array.windowed pattern.Length >> Array.contains pattern)) then
        failwithf "Expected ldc.i8 %d followed by %s in an optimized list loop" literal conversion.Name

check 65537 OpCodes.Conv_U
check -1 OpCodes.Conv_I
