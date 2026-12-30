module Specs

open System.Runtime.CompilerServices

type IReader = abstract Read: int -> int
type ISettings = abstract Size: int
type IRemote = abstract Size: int
type ILocal = abstract Read: int -> int

[<assembly: TrustBorrowedReceiver(typeof<IReader>, "Read", typeof<int>)>]
[<assembly: TrustBorrowedGetters(typeof<ISettings>)>]
[<assembly: Trust(typeof<IRemote>, DotNetProve.Contracts.All)>]
do ()

[<MethodImpl(MethodImplOptions.NoInlining)>]
let boundary ([<Borrowed>] service: IRemote) = service.Size

[<MethodImpl(MethodImplOptions.NoInlining)>]
let read ([<Borrowed>] reader: IReader) = reader.Read(1)
[<MethodImpl(MethodImplOptions.NoInlining)>]
let size ([<Borrowed>] settings: ISettings) = settings.Size
[<Trusted; AssumeBorrowedReceiver(typeof<ILocal>, "Read", typeof<int>)>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let local ([<Borrowed>] reader: ILocal) = reader.Read(1)
