module DotNetProve.Core.TimeSignatures

open System
open System.Collections.Frozen

[<Literal>]
let OffsetCalendar = TimeRules.OffsetType + "::.ctor(Int32,Int32,Int32,Int32,Int32,Int32,System.TimeSpan)"

[<Literal>]
let OffsetFromTicks = TimeRules.OffsetType + "::.ctor(Int64,System.TimeSpan)"

// DateTime.Kind passes through these operations unseen. Match the entire
// parameter list so a new overload cannot inherit a model by name alone.
let private members =
    [|
        "System.TimeSpan::.ctor(Int64)"
        "System.TimeSpan::.ctor(Int32,Int32,Int32)"
        "System.TimeSpan::FromTicks(Int64)"
        "System.TimeSpan::op_Addition(System.TimeSpan,System.TimeSpan)"
        "System.TimeSpan::Add(System.TimeSpan)"
        "System.TimeSpan::op_Subtraction(System.TimeSpan,System.TimeSpan)"
        "System.TimeSpan::Subtract(System.TimeSpan)"
        "System.TimeSpan::op_UnaryNegation(System.TimeSpan)"
        "System.TimeSpan::Negate()"
        "System.TimeSpan::Duration()"
        "System.TimeSpan::FromDays(Double)"
        "System.TimeSpan::FromHours(Double)"
        "System.TimeSpan::FromMinutes(Double)"
        "System.TimeSpan::FromSeconds(Double)"
        "System.TimeSpan::FromMilliseconds(Double)"
        "System.TimeSpan::FromDays(Int32)"
        "System.TimeSpan::FromHours(Int32)"
        "System.TimeSpan::FromMinutes(Int64)"
        "System.TimeSpan::FromSeconds(Int64)"
        "System.TimeSpan::FromMilliseconds(Int64)"
        "System.TimeSpan::get_Days()"
        "System.TimeSpan::get_Hours()"
        "System.TimeSpan::get_Minutes()"
        "System.TimeSpan::get_Seconds()"
        "System.TimeSpan::get_Milliseconds()"
        "System.TimeSpan::get_TotalDays()"
        "System.TimeSpan::get_TotalHours()"
        "System.TimeSpan::get_TotalMinutes()"
        "System.TimeSpan::get_TotalSeconds()"
        "System.TimeSpan::get_TotalMilliseconds()"
        "System.DateTime::get_Year()"
        "System.DateTime::get_Month()"
        "System.DateTime::get_Day()"
        "System.DateOnly::.ctor(Int32,Int32,Int32)"
        "System.DateOnly::get_DayNumber()"
        "System.DateOnly::get_Year()"
        "System.DateOnly::get_Month()"
        "System.DateOnly::get_Day()"
        "System.DateTime::.ctor(Int64)"
        "System.DateTime::.ctor(Int32,Int32,Int32)"
        "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32)"
        "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32,System.DateTimeKind)"
        "System.DateTime::op_Addition(System.DateTime,System.TimeSpan)"
        "System.DateTime::Add(System.TimeSpan)"
        "System.DateTime::op_Subtraction(System.DateTime,System.TimeSpan)"
        "System.DateTime::Subtract(System.TimeSpan)"
        "System.DateTime::op_Subtraction(System.DateTime,System.DateTime)"
        "System.DateTime::Subtract(System.DateTime)"
        "System.DateTime::AddTicks(Int64)"
        "System.DateTime::AddDays(Double)"
        "System.DateTime::AddHours(Double)"
        "System.DateTime::AddMinutes(Double)"
        "System.DateTime::AddSeconds(Double)"
        "System.DateTime::AddMilliseconds(Double)"
        "System.DateTime::get_Date()"
        "System.DateTime::get_TimeOfDay()"
        "System.DateTime::get_DayOfWeek()"
        "System.DateTime::get_Hour()"
        "System.DateTime::get_Minute()"
        "System.DateTime::get_Second()"
        "System.DateTime::get_Millisecond()"
        OffsetCalendar
        OffsetFromTicks
        "System.DateTimeOffset::op_Addition(System.DateTimeOffset,System.TimeSpan)"
        "System.DateTimeOffset::Add(System.TimeSpan)"
        "System.DateTimeOffset::op_Subtraction(System.DateTimeOffset,System.TimeSpan)"
        "System.DateTimeOffset::Subtract(System.TimeSpan)"
        "System.DateTimeOffset::AddTicks(Int64)"
        "System.DateTimeOffset::AddDays(Double)"
        "System.DateTimeOffset::AddHours(Double)"
        "System.DateTimeOffset::AddMinutes(Double)"
        "System.DateTimeOffset::AddSeconds(Double)"
        "System.DateTimeOffset::AddMilliseconds(Double)"
        "System.DateTimeOffset::get_Year()"
        "System.DateTimeOffset::get_Ticks()"
        "System.DateTimeOffset::get_Offset()"
        "System.DateTimeOffset::op_Subtraction(System.DateTimeOffset,System.DateTimeOffset)"
        "System.DateTimeOffset::Subtract(System.DateTimeOffset)"
        "System.DateTimeOffset::get_UtcDateTime()"
    |].ToFrozenSet(StringComparer.Ordinal)

let IsKnown (key: string) =
    let finish = key.LastIndexOf ')'
    finish >= 0 && members.Contains(key.Substring(0, finish + 1))

let MayBeTimeMember (key: string) =
    key.StartsWith("System.Date", StringComparison.Ordinal) ||
    key.StartsWith("System.TimeSpan::", StringComparison.Ordinal)
