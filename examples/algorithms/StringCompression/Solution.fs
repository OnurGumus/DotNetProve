namespace LeetCode.StringCompression

/// Encode each run into the part of the array already consumed.
type Solution() =
    /// A singleton takes one slot. Even the largest allowed count needs only four digits.
    member _.Compress(chars: char[]) =
        let mutable write = 0
        let mutable start = 0
        let mutable read = 0
        while read < chars.Length do
            if read + 1 = chars.Length || chars[read] <> chars[read+1] then
                let count = read - start + 1
                chars[write] <- chars[read]
                write <- write + 1
                if count >= 1000 then
                    chars[write] <- char (48 + count / 1000)
                    write <- write + 1
                if count >= 100 then
                    chars[write] <- char (48 + count / 100 % 10)
                    write <- write + 1
                if count >= 10 then
                    chars[write] <- char (48 + count / 10 % 10)
                    write <- write + 1
                if count > 1 then
                    chars[write] <- char (48 + count % 10)
                    write <- write + 1
                start <- read + 1
            read <- read + 1
        write
