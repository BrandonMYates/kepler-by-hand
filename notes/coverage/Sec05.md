# Section 5, "Two rings at excess three" (TeX lines 1580 to 1620)
Files in `KeplerHand/Ch5/`: [T] PrintedText, [A] AdjFour, [I] Inputs, [1] DegThreeOne, [3] DegThreeThree, [D] DegThree, [C] Ico, [E] RingExists, [P] Positions; contracts in Contracts/Ch5.lean and Ch5Steps.lean.
Names in [T] are in `KeplerHand.Ch5Text`, in [E] in `KeplerHand.Ch5`, in [P] in `KeplerHand.Ch5Pos`. "inside X": the step is made in the proof of X and has no name of its own.
MISSING: nothing. No printed number fails.

| Printed | Lean |
|---|---|
| `H = 3`, `n = 13`; high means degree at least six, `H` the sum of `d - 5` | `SphereTri.excess`, hypotheses of `ExcessThreeRings` |
| `U <= .26` and the exclusion of an independent triple | used only through `SphereTri.NoIndepThree`; it holds by `Ch4A.noIndepThreeHull` |
| no degree of eight or more | follows from `NoIndepThree` here: `highs_six` [T] |
| the outcome: an insertion or one of three ring graphs | `excessThreeRings`, with `insertionFaces`, `ringFanFaces`, `ringEars1Faces`, `ringEars2Faces` |
| **Lemma**, first bullet: a three in a triangle of a twelve-vertex triangulation of degree five | `degThree'` [D]; the twelve-vertex graph: `Ch4A.insertion_base` |
| second bullet: `X, Y`, `A` of degree six, link `R`, one high neighbor `B` of degree six, one neighbor `X`, hexagon `S`, third vertices, merger `M`, `I` in the fan at `B` | `IsRing` (fields `degA, degB, degX, degR, low, wheel, out, fanB₁, fanB₂, fan`), existence `RingExists`, `ringExists` [E] |
| the two ears are `M` and `Y` | `Lab.ears`, `Lab.exact` [P] |

## Proof: disks
| Printed | Lean |
|---|---|
| (A1) | `Side.a1`, `Side.count` |
| no separating triangle with at most two fours, others at least five; also for twelve | `noSepTriangle` (n = 12, 13, 14) |
| seven internal vertices of degree at least five are excluded, boundary three or four | `sevenDisk`, `sevenDisk_of` |
| six are excluded | `no_six` [T], `sixDisk` |
| `t >= 11`; `t <= 15 - m`; `m = 3, 4`; at least `m` edges on the boundary; the display `5(6-m) <= t-m+C(6-m,2) <= 15-2m+C(6-m,2) < 5(6-m)` | `six_internal` [T] |
| so is connected | a side is connected; from the edge count: `SphereTri.connected_of_edges` (Ch4A/PrintedDisks) |
| every chordless four-cycle has a singleton side | `quad_singleton` [T]; for the cycle in the graph: `fourCycleTwo` [I] |
| two or three internal vertices require both exceptions | `quad_two_three` [T] |
| the other has six or seven, or five or six; five excluded | inside `quad_singleton` [T] |
| `t <= 3r - 7` for `r >= 4`; `r >= 6 - δ` on each side, impossible on summing | `quad_strict`, `quad_singleton` [T] |
| two fours are not adjacent | `noAdjFour'` [I] |
| links `(V,P,C,Q)` at `U`, `(U,Q,D,P)` at `V`; outer four-cycle `P,C,Q,D`; `C ≠ D` | `adjacent_fours` [T] |

## Proof: a vertex of degree three
| Printed | Lean |
|---|---|
| delete it; the remaining degrees | `exists_del` and inside `degThree` [D] |
| one exception: high vertex by Euler, `2d - 1 <= 11` | `one_exception` [T] |
| equality excluded by the ear argument | `no_one_four` [1] |
| two exceptions would be adjacent | inside `degThree`, by `noAdjFour'` |
| three: outside third vertices distinct, forming a triangle | `three_fours_outside` [T] |
| six internal vertices beyond, impossible | `no_three_fours` [3] |
| all degrees after deletion are five | inside `degThree`; the graph is then the icosahedron [C] |

## Proof: two vertices of degree four
| Printed | Lean |
|---|---|
| the link has no chord | `SphereTri.Cyc.chord`, `Wheel.chord` [E] |
| two nonconsecutive neighbors: one intermediate member, a four, adjacent to the exterior vertex | `skip` [T] (any `d`), `Wheel.skip` [E] |
| at most two successive members, or three with the middle exceptional | `exterior_meets` [T] (`d >= 6`) |
| four members cannot be pairwise at cyclic distance at most two, length at least six | `no_four_near` [T] |
| three are consecutive, except the alternating triple on a hexagon | `three_near` [T] |
| which would need three exceptions | `no_alternating` [T] |
| `S` is simple | `Good.w_ring` (Graph/Ring), `Wheel.merge` [E] |
| `|S| = d + k - x <= 12 - d`, with `k` and `x` | `ring_length` [T] |
| `d = 7` gives `k = 0`, excluded | `degree_seven` [T] |
| all three highs have degree six | `highs_six` [T] |
| some highs are joined | inside `ringExists` [E] |
| `k <= x <= 2` | `k_le_x` [T] |
| `k = 1, x = 2`: a pentagon with one interior vertex joined to all five | `pentagon_ring` [T] |
| both mergers would have degree six, besides `A` and its high neighbor | `Wheel.no_two` [E] |
| `k = x` with a high neighbor; the high triangle is impossible; so `k = x = 1` for some `A` | inside `ringExists` [E] (`kx`, `both`, `main`) |
| an ear is a merger or an exception | inside `Lab.exact` [P]; counts on `R`: `nbrs_on_R` [T] |
| there are at least two ears | `Lab.ears` [P] |

## Positions in the ring
| Printed | Lean |
|---|---|
| `R_0 = B`, `S_0 = I`, `X = R_x` on a shorter arc, indices modulo six | `IsRing` with `Fin 6`, `x = 1, 2, 3`; `exists_wheel_near` [E] |
| third vertex on `R_i R_{i+1}` is `S_{i+[i<x]}`; `M = S_x` | field `out`; `IsRing` and `Lab.exact` |
| ears two steps apart: the middle is the center of a fan; the diagonal avoids a third ear | `positions_text`, `quad`, `third_ear` |
| only `I` can have degree five in the hexagon, the others have two neighbors on `R` | `nbrs_on_R` [T] |
| then `x = 1`, `Y = S_5` | `positions_text` [T], first case |
| opposite ears: the diagonal is `S_0 S_3`; `x = 1, 2`; `Y = S_{3+x}` | `positions_text` [T], second case |
| all the incidences | `ringPositions` [P], with the three face lists |
| Figure "rings" | the three face lists; the drawing itself belongs to Section 22 |
