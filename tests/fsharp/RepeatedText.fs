module RepeatedText

open System
open System.Collections.Generic
open System.Linq

[<Prove; NoThrow>]
let restoreLocation (first: string) (second: string) (offset: int) =
    let saved = Stack<string * int>()
    saved.Push((first, offset))
    saved.Push((second, 0))
    let s, n = saved.Pop()
    let t, m = saved.Peek()
    s = second && n = 0 && t = first && m = offset && saved.Count = 1

[<Prove; NoThrow>]
let digitText (c: char) =
    let s = Char.ToString(c)
    s.Length = 1 && s[0] = c && (Char.IsAsciiDigit(c) = ('0' <= c && c <= '9'))

[<Prove; NoThrow>]
let twiceRepeatedText (s: string) =
    Prove.Assume(s.Length <= 100000)
    String.Concat(Enumerable.Repeat(s, 2)) = s + s
