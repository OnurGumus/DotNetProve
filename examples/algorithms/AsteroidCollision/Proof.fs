module LeetCode.AsteroidCollision.Proof

[<Prove; NoThrow; NoOverflow>]
let FinalSurvivors (rocks: int[]) =
    Prove.Assume(Prove.SignedLine(rocks, 10000, 1000))
    Prove.CollisionSurvivors(rocks, Solution().AsteroidCollision(rocks))
