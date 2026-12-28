module LeetCode.AsteroidCollision.Proof

open System
open System.Diagnostics.Contracts

/// The sign selects the larger magnitude. Equal magnitudes give neither survivor.
[<Prove; NoThrow; NoOverflow>]
let CollisionOutcome (left: int) (right: int) =
    Prove.Assume(1 <= left && left <= 1000)
    Prove.Assume(-1000 <= right && right <= -1)
    (Solution.Duel(left, right) > 0) = (left > -right) &&
        (Solution.Duel(left, right) < 0) = (left < -right)

/// The only new boundary after a pop is the exposed predecessor and the surviving arrival.
[<Prove; NoThrow; NoOverflow>]
let ExposedPair (previous: int) (top: int) (rock: int) =
    Prove.Assume(-1000 <= previous && previous <= 1000 && previous <> 0)
    Prove.Assume(-1000 <= top && top <= 1000 && top <> 0)
    Prove.Assume(-1000 <= rock && rock <= 1000 && rock <> 0)
    Prove.Assume(previous < 0 || top > 0)
    let fight = Solution.Collides(top, rock)
    let outcome = Solution.Duel(top, rock)
    let pop = fight && outcome <= 0
    let alive = not fight || outcome < 0
    let repeat = pop && alive && Solution.Collides(previous, rock)
    (pop = (top > 0 && top <= -rock)) &&
        (alive = (rock > 0 || top < -rock)) &&
        (repeat = (previous > 0 && top < -rock)) &&
        (pop || not alive || top < 0 || rock > 0)

/// Each row contains the survivors of one longer prefix. Stop is the length
/// after removing the maximal suffix of smaller right movers, before any tie.
[<Prove; SeparateInputs; NoThrow; NoOverflow>]
let Survivors (asteroids: int[]) (rows: int[]) (sizes: int[]) (stop: int[]) (k: int) =
    Prove.Modifies(asteroids, 0, 0)
    Prove.Assume(
        asteroids.Length <= 10000 && 0 <= k && k <= asteroids.Length &&
        sizes.Length = asteroids.Length + 1 && sizes[0] = 0 &&
        stop.Length = asteroids.Length && rows.Length = 16384 * asteroids.Length + asteroids.Length &&
        Contract.ForAll(0, asteroids.Length, fun i ->
            -1000 <= asteroids[i] && asteroids[i] <= 1000 && asteroids[i] <> 0 &&
            0 <= stop[i] && stop[i] <= sizes[i] && sizes[i] <= i) &&
        Contract.ForAll(0, asteroids.Length, fun i ->
            stop[i] = 0 || rows[16384 * i + stop[i] - 1] < 0 ||
            rows[16384 * i + stop[i] - 1] >= -asteroids[i]) &&
        Contract.ForAll(0, asteroids.Length, fun i ->
            sizes[i + 1] =
                (if stop[i] = 0 || asteroids[i] > 0 || rows[16384 * i + stop[i] - 1] < 0 then stop[i] + 1
                 elif rows[16384 * i + stop[i] - 1] = -asteroids[i] then stop[i] - 1
                 else stop[i])) &&
        Contract.ForAll(0, 16384 * asteroids.Length, fun x ->
            (x &&& 16383) < stop[x >>> 14] || (x &&& 16383) >= sizes[x >>> 14] ||
            (rows[x] > 0 && int64 rows[x] < -int64 asteroids[x >>> 14])) &&
        Contract.ForAll(0, rows.Length, fun x ->
            x < 16384 || (x &&& 16383) >= sizes[x >>> 14] ||
            (rows[x] <> 0 && rows[x] =
                (if (x &&& 16383) = stop[(x >>> 14) - 1] then asteroids[(x >>> 14) - 1] else rows[x - 16384]))))
    let answer = Solution().AsteroidCollision(asteroids)
    answer.Length = sizes[asteroids.Length] && (k >= answer.Length || answer[k] = rows[16384 * asteroids.Length + k])
