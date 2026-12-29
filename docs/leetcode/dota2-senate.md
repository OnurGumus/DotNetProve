# 649. Dota2 Senate

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/dota2-senate/)

In `RRDDD`, the first two R senators remove two D turns. The remaining D bans one R and the next R wins. A majority alone cannot predict the winner.

[C# solution](../../examples/algorithms/Dota2Senate/Solution.cs) · [C# proof](../../examples/algorithms/Dota2Senate/Proof.cs) · [F# solution](../../examples/algorithms/Dota2Senate/Solution.fs) · [F# proof](../../examples/algorithms/Dota2Senate/Proof.fs) · [Runtime tests](../../examples/algorithms/Dota2Senate/Program.cs)

- **Inputs** — 1–10,000 seats, each Radiant or Dire.
- **Checked by** `WinningStrategy` — The predicted party can force a win against every legal sequence of opposing bans.
- **Model** — A turn removes one opponent and moves the actor to the back. Queue tickets and a recursive game describe the same order.
- **Limit** — The winning strategy assumes each actor follows the game’s turn and ban rules.
- **Mutation** — Let the later ticket act first. Even `RD` then gives victory to Dire.

<!-- paired source -->

## How the proof works

Start with `RD`. R acts before D and removes D immediately. For a larger game,
two questions come apart. The queue decides who acts next. The strategy
argument explains why that actor can safely ban the earliest opponent.
Read `TurnOrder` for the first question and `WinningStrategy` for the second.

## What does the queue preserve?

`SurvivingParty` checks the public method for every string of 1 to 10,000 R and D seats. Both loops terminate without throwing or overflowing, and the named party held at least one seat. This settles the winner for unanimous inputs. The [two-queue proof](../reference/collections.md#dividing-work-between-two-queues) tracks where each index goes and uses the total number of pending turns as the decreasing measure.

`OpeningBloc` proves the winner for every allowed length when one party holds the first half of the seats, rounded up. The condition `i < seats.Length - i` selects exactly these positions. In `DDDRR`, for instance, D has three turns before the first R. Both R senators lose their turns before they can act. More generally, if there are *m* opponents, the first *m* turns precede all of them. The [queue order check](../reference/collections.md#repeating-appointments) preserves that lead after each ban. With the comparison reversed, even `RD` gives the wrong answer.

`TurnOrder` checks the public result for **every** legal seating against a separate model. The model deletes the first opponent and moves the actor to the back by issuing consecutive tickets. The implementation schedules that actor one round later. The [schedule comparison](../reference/collections.md#comparing-schedules) checks that both clocks preserve the same turn order. To compare different bans, the next checks represent the live turns as a string.

## Why ban the earliest opponent?

`BanExchange` compares the two possible next turns for any pair of opposing targets. In `RDRD`, banning the last D leaves `DRR` after the actor moves to the back. Banning the first D leaves `RDR`. The only change is that a D moves one position later. In `RDD` the targets are adjacent, so both choices leave `DR`.

The proof checks every position in both resulting strings. For distinct targets, the opposing turn moves across exactly `late - early - 1` positions. Each adjacent swap fixes the next character and leaves a shorter suffix to check. [String induction](../topics/recursion.md#string-induction) verifies this step in `Slide` and its F# counterpart.

`SmallSenate` checks the public method on all 30 seatings of one through four senators. At those sizes a majority wins and the first senator breaks a tie. The proof follows both [queue selections](../reference/collections.md#choosing-a-queue), first when assigning seats and again after a ban. The majority rule stops working at five seats. In `RRDDD`, the two R senators ban two D senators before D gets a turn, and R wins.

In `RDD`, the first R bans the first D. The second D acts at 2 before R returns at 3. D gets time 5 in the implementation and ticket 4 in the model. Both return Dire. The initial queues partition the seat indices in increasing order. Their heads give the earliest actor and earliest opponent. `NextRound` and `LiveWindow` check the seat and ordering arithmetic, including a surviving ally ahead of the banned opponent. The new turn goes after every survivor and all live turns still span less than one round. There are at most *n* − 1 bans, so the largest new turn is below *n*², at most 100,000,000. The nonempty queue at termination identifies the sole surviving party.

`RadiantWins` returns the greedy winner as a Boolean. It reads the actor at the front, removes the first opponent and puts the actor last. With no opponent left, it returns whether the actor is R. [Determinism and string induction](../topics/recursion.md#reusing-a-recursive-result) let the following proofs refer to this same result across calls.

`MoreAllies` compares two greedy games of the same length, from 1 to 10,000 seats. The second game can change any D turns to R while keeping every R. If both games still have opponents, each actor bans its own first opponent. The proof checks that the shorter strings still satisfy the same relation, even when the actors or targets differ. When either game is unanimous, D has won the original game or R has won the improved game. Either result rules out an R win turning into a loss.

`EarlierAlly` compares two games that differ only by changing an adjacent `DR` to `RD`. In `RRDDRD` and `RRDRDD`, the first R bans the D at index 2 in both games. That leaves `RDRDR` and `RRDDR`. The swapped pair has moved from index 3 to index 1. The proof checks three cases for every legal pair.

- If the ban comes before the pair, removing the actor and the target shifts the pair two places toward the front. Repeat the comparison on the shorter strings.
- If the actor bans a member of the pair, the same party survives in both strings and the continuations coincide.
- If the pair starts at the front, `DRw` and `RDw` become `wD` and `wR`. This is exactly one change of ally. Both this case and equal continuations satisfy `MoreAllies`.

`Delay` moves a turn any number of places later. Each recursive call crosses one neighbor. Equal parties leave the string unchanged. When D crosses R, `EarlierAlly` preserves an R win. When R crosses D, the same implication read backwards by contraposition preserves a D win. With no places left to cross, `MoreAllies` applies to the identical strings.

`EarlierBan` checks **every pair of distinct legal bans** for either acting party, through 10,000 seats. Removing the actor shifts the earlier target to `early - 1` in the continuation that banned the later target. In the other continuation the remaining opponent sits at `late - 2`. The proof checks the preconditions of `Delay` on these actual continuations. If the actor wins after the later ban with greedy play from there, it also wins after the earlier ban. Fewer than three seats cannot offer two distinct bans.

## Does the simulation match the game?

`Agreement` proves that the public queue algorithm returns the same winner as `RadiantWins`. With one party left, both return that party. Otherwise the [one-step comparison](../reference/collections.md#comparing-schedules) checks that the live queue labels after one ban match the shorter string from `AfterBan`. For example, `RDD` becomes `DR`. The recursive call proves agreement on that shorter game.

## Can the other party force a different result?

`Play` gives the predicted winner a fixed strategy and lets the opponent choose **any legal ban**. With *m* senators left, the opponent can choose a target in `choices[m - 2]`. An invalid choice defaults to the first opponent. Exactly one senator leaves on each turn, so no two turns use the same slot. Every legal sequence of responses fits in this array, including responses chosen after seeing earlier moves.

`WinningStrategy` takes the party named by the public method and checks that it wins for every such array. On that party's turn, taking the first opponent gives the next greedy game. On the other party's turn, `Delay` shows that choosing a later target cannot turn the predicted winner's win into a loss. Induction on the remaining seats finishes the proof. Neither side can force a different result against that strategy.

The runtime oracle independently solves the game by considering legal bans for every seating through length 12.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `LiveWindow`, `SmallSenate`, `OpeningBloc`, `TurnOrder` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py Dota2Senate
python3 examples/algorithms/check.py --fsharp Dota2Senate
python3 -B examples/algorithms/check-steps.py --only Dota2Senate
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
