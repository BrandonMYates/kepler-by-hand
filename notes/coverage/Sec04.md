# Section 4: every printed item and its Lean name
Assembled from four parts in the order of the text: opening to the rings, small disks and the seven, the pentagon, four units of excess. The subsection "What a failed marking would force" is in the first part.

# Section 4, first half (TeX lines 1275-1385 and 1405-1490): every printed item and its Lean name

Names are in namespace `KeplerHand`; `T.`/`SphereTri.` and `Ch4A.` are written where they belong. Files, all in `KeplerHand/Ch4A/`:
[I] Immediate, [2] TwoSevens, [M] Marking, [F] Failure, [H] HighEdgeText, [D] OneDefect, [P] Printed, [R] PrintedRings;
printed forms: [T] PrintedText, [L] PrintedFlips, [K] PrintedMarking, [A] PrintedMain.
"inside X" means that the step is made in the proof of X and has no name of its own. MISSING: nothing. No printed number fails.

## Opening theorem
| Printed | Lean |
|---|---|
| The theorem, from `1 <= |p_i| <= 1.26`, `|p_i - p_j| >= 1`, `U <= .26`: excess at most 4, at equality only the hexagons (F9) | `Ch4A.large_excess` [A] |
| "the triangulation of the projected directions" exists | `Ch4A.hull_exists` [A]; the triangulation is any `T` with `IsHullTri p T` |
| no classification of spherical codes is used | true of the Lean proof (nothing of that kind is imported) |

## Immediate cases
| Printed | Lean |
|---|---|
| covering argument with a fourteenth point | `Ch4A.hull_exists` [A] (`coverStep`, `main_fourteenBound`) |
| `B_13 = 22(3A - pi) - 4pi` ; `> -.43809` | `Ch4A.B13_eq` [T] ; `Ch4A.B13_gt` [I] |
| `Y_d = dA - 2pi` | `Y`, `Ch4A.Y_eq` [T] |
| `H = 1 + sum [5 - d_v]_+` | `Ch4A.excess_eq` [T] |
| (5) holds for any labels with faces of the five types, on thirteen points | `Ch2.Sum5` (every n), proved by `Ch2.sum5` |
| high means degree at least six | `6 <= T.deg v` throughout |
| Lemma, first claim `H <= 5` | `Ch4A.excessLeFive` [I] |
| Lemma, second claim: independent high sets have excess at most two | `Ch4A.noIndepThreeHull` [I] |
| labels H on all highs, L on the rest | `Ch4A.highLab`, `highLab_good` [T] |
| coefficient at most `3.66` at a low vertex | `Ch4A.coef_low` [T] |
| at most `.08pi + (.38 - .04A)(H+5)` at a high vertex | `Ch4A.coef_high` [T] |
| `< .252 + .331(H+5)` | `Ch4A.coef_high_num` [T] |
| `-.43809 + .23H(1.10257) > .26(.252 + .331(H+5))` at 6 | `Ch4A.close_six` [T] ; `1.10257 < Y_6`: `Ch2.Y6_gt` |
| the left side increases faster | `Ch4A.close_slope`, `close_ge_six` [T] ; `3.66` is the smaller coefficient: `low_below_high` |
| select at most three vertices of excess at least three, one of degree >= 8 alone if present | `Ch4A.select` [I] |
| labels F on the selected, L on all others | `Ch4A.selLab`, `selLab_good` [T] |
| only the rows LLL and FLL | `Ch4A.selLab_rows` [T] |
| selected neighbors are nonconsecutive in the link | `Ch4A.nbrs_half` [I] |
| coefficient at most `.48d + .566 min(3, floor(d/2)) - .46Y_d` | `Ch4A.coef_unselected` [T] |
| `< 4.071`, by substitution for d = 3..6 and slope | `Ch4A.coef_unselected_num` [T] |
| selected vertices have coefficient `.536d` | `Ch4A.coef_selected` [T] |
| `-.43809 + 1.38(1.10257) > .26(4.071)` | `Ch4A.close_seven` [T] (with `.536*7 < 4.071`) |
| `-.43809 + .46Y_d > .26(.536d)` at eight and by slopes | `Ch4A.close_eight`, `close_eight_slope`, `eight_above` [T] |
| only `2 <= H <= 5` with degrees at most seven remains | `excessGeTwo`, `Ch4A.excessLeFive`, `Ch4A.deg_le_seven` [T] |
| a seven is adjacent to all other highs | `Ch4A.seven_adj` [T] |
| no independent triple of highs | `Ch4A.no_triple` [T] |

## Two sevens are impossible
| Printed | Lean |
|---|---|
| the statement | `Ch4A.noTwoSevens` [2] (does not use `H <= 5`) |
| the two sevens are adjacent | `Ch4A.seven_adj` [T] |
| (S1) holds irrespective of support | `Supported.S1` has no support hypothesis |
| weights `1.46 + .26u`, `1 + .46u` | `Ch4A.W7` [2] |
| table of corner prices, all entries `.48, .716, .763, .798, 1.45` | `Ch4A.pr7` [2], `Ch4A.corner_table` [T] |
| LLL is unchanged from Section 2 | `Ch4A.s_LLL` [2] |
| HLL from the row FLL | `Ch4A.s_HLL` [2] |
| `.26(A - alpha_H) < .18` by `alpha_H > .55` | `Ch4A.extra_HLL`, `price_HLL` [T] ; `.55`: `Ch3A.suppAngle` |
| HHL from (S1) | `Ch4A.s_LHH` [2] |
| `.26(pi - A) < 1.45 - .943` | `Ch4A.extra_HHL`, `slope_HHL` [T] |
| the edge coefficients agree by definition | `Ch4A.cLL`, `cFL`, `cLF` [2] |
| the two transfers cost at most `2(.295)(.63 + .2062)` | `Ch4A.transfer_sum` [2] ; `.63`: `contact_le`, `-.2062`: `dot_ge` [2] ; `= .59(.8362)`: `Ch4A.two_transfers` [T] |
| `5(.716) + 2(.798) - .26Y_7 < 4.57` | `Ch4A.coef_seven` [P] |
| `.48d + .566k + .404q - .46Y_d`, `k <= 2`, `q <= 1`, below `4.18` | `Ch4A.coef_other` [P] ; as coefficients of the sum: `Ch4A.coef_sum` [P], `price_sum` [2] |
| `.48 - .46A < 0` and `d >= 3` | `Ch4A.slope_elsewhere` [T], `T.three_le_deg` |
| `4.57U >= B_13 + .92Y_7 - .59(.8362)` | `Ch4A.two_sevens_sum` [P] |
| `> .26(4.67)` | `Ch4A.two_sevens_close` [P] |

## How to choose the supported set
| Printed | Lean |
|---|---|
| low, ordinary, high; threes, fours, sixes, sevens | degree conditions; numbers of them: `T.num d` [P] |
| the census, both rows, and `j <= 1` | `SphereTri.census_table` [P] |
| marking the complement of `S`; a defect | `Ch4A.Defect` [T] |
| supported exactly when there is no defect | `Ch4A.supported_iff` [T] |
| the table of defects and `Z(S)`, all three rows | `Ch4A.defect_table` [T] ; `Z(S)`: `Zsum` |
| rows one and two follow from Section 3 | `NewS`, proved by `Ch3A.newS` |
| row three: one defect costs one more pair of transfers | `Ch4A.transfer_defect`, `Ch4A.oneDefect` [D] |
| `-.43809 + .46(5Y_6 + 5Y_5) - .59(.8362) > .26(4.98)` | `Ch4A.one_defect_close` [T] |
| the sum starts at `HY_6 + (14 - 2H + i)Y_5` | `SphereTri.sum_nonlow` [P] |
| `Y_7 = 2Y_6 - Y_5` | `SphereTri.Y_seven` [P] |
| it increases with each new mark | `Ch4A.mark_increases`, `sum_marked` [T] |
| with `H = 5` it is enough to avoid defects | `Ch4A.five_enough` [T] |
| with `H = 4` add `1 + i` ordinary marks | `Ch4A.four_marks_enough` [T] |
| or none if `i = j = 0` | `Ch4A.four_none_enough` [T] |

## What a flip can produce
| Printed | Lean |
|---|---|
| a flip, in the abstract triangulation | `SphereTri.CanFlip`, `CanFlip.flip` (Tri/Flip) |
| an edge with both opposites low can be flipped | `Ch4A.low_flip` [L], with no condition on the ends of the edge |
| otherwise the four vertices form a complete graph | `Ch4A.complete_four` [L] |
| filling a remaining triangle adds a neighbor to both lows; their allowance | `Ch4A.one_filled`, `one_inside` [L] |
| the filling is a single vertex; the sphere closes on five vertices | `Ch4A.closes_five` [L] (on four if neither triangle is filled) |
| `H = 1` is impossible | `excessGeTwo` |
| `H = 2` gives (F1) | `excessTwoIso` |
| the table of short names | `Ch4A.Nm`, `Nm.v` [L] |
| (F1), the 22 faces in the printed order | `Ch4A.F1_faces` [L] |
| `a, A` nonadjacent and high, opposite in the link of `x` | `Ch4A.F1_degrees`, `F1_link` [L] |
| the symmetries `(aA)(bi)(BI)(eE)` and `(cC)(bB)(iI)(dD)` | `Ch4A.F1_symm`, `F1_symm'`, as products of transpositions `symF1_eq`, `symF1'_eq` [L] |
| ordinary vertices adjacent to the low vertex see both highs | `Ch4A.F1_sees` [L], `split_sees` [F] |
| only `d, D` are ordinary and adjacent to neither high | `Ch4A.F1_neither` [L] |
| Figure "split" shows this graph | in the row of Section 22 / the drawings, not here |
| `H = 3`: two fours are nonadjacent, with no restriction on the highs | `Ch4A.fours_nonadj` [L] |
| `H = 3` with the restriction: an insertion or two rings | `excessThreeRings` |
| the insertion: a three put in a triangle of a twelve-vertex graph of degree five | `Ch4A.insertion_base` [L] |
| or two fours | `Ch4A.fours_fan`, `fours_ears1`, `fours_ears2` [L] |
| all three neighbors of the inserted vertex are high | `Ch4A.insertion_high` [L], `Ch4A.ins_high` [H] |
| the facts apply to a flipped graph, without directions | they are stated for every `SphereTri 13`, and `F.flip` is one |

## Five units: a high edge with two low opposites
| Printed | Lean |
|---|---|
| the whole paragraph | `Ch4A.highEdge_text` [H] |
| the flip; the excess falls to three; at most one of `P, Q` stays high; the restriction persists | `Ch4A.high_flip` [L] |
| choose a flip with a three if possible | hypothesis `hno` of `Ch4A.insertion_defect` [H], used so in `highEdge_text` |
| an insertion or one of three rings | `Ch4A.high_edge_flip` [H] |
| `X, Y` were fours, since an insertion has no four | `insertion_no_four` [F]; inside `Ch4A.insertion_defect` [H] |
| the third low `T` has degree three and all its neighbors are high, so is opposite no defect | inside `Ch4A.insertion_defect` [H] |
| two facial common neighbors only | `Ch4A.ins_common` [H] |
| exactly one defect | `Ch4A.exactly_one` [L] |
| the one-defect bound applies | `Ch4A.nonlow_sum` [H] and `Ch4A.oneDefect` [D] |

## The ring cases
| Printed | Lean |
|---|---|
| names `0..5`, `u..z` | labels `1..6`, `7..12`; `A` is `0` |
| the table, all six rows with `XY`, `PQ`, `S`, no defect | `Ch4A.rows_fan`, `row_ears1`, `row_ears2` [R] |
| each listed set has `Z > 4Y_6 + 5Y_5` (strict) | `Ch4A.listed_big`, `listed_Z` [L] |
| drawing: `A` joined to the cycle, third vertices, filling through `u`, diagonals | `Ch4A.draw_fan`, `draw_ears1`, `draw_ears2` [L] |
| retained edges; rejection of a seven missing a high, or of three independent highs | `Ch4A.Retained`, `Rejected` [L] |
| the candidates before symmetry: `1v,2w,3w,3x,4x,4y,5z`; `5y`; `2w,yz` (exactly these) | `Ch4A.cand_fan`, `cand_ears1`, `cand_ears2` [L] |
| the symmetry of `F` and that of `O_2`, as products of transpositions | `Ch4A.symF_eq`, `symO_eq` [L] ; symmetries: `symF_faces`, `symO_faces` [H] |
| third row: every edge lies in one of `A45, A50, 45y, 4xy, 0uv, uxy` | `Ch4A.third_row`, `third_row_mem`, `third_row_sub` [L] |

## What a failed marking would force
| Printed | Lean |
|---|---|
| the rule; a remaining defect has both ends high | `SphereTri.exists_marking` [M], `Ch4A.marking_picture` [K] |
| the link `(P,Q,y,R,x)` of `v`; `x, y` initial marks; the triggering edge to `R` | `Ch4A.marking_picture` [K] ; `MarkInv.step` [M] (its field `three` is "three consecutive unmarked neighbors") |
| `w` is not `x` or `y`; a link would close on three vertices | `Ch4A.other_ne` [K] |
| if `w` was marked later its two marks are disjoint from `x, y`; `v, w` not adjacent | `Ch4A.marks_disjoint` [K] |
| at least three lows; with exactly three `w` is the third | `Ch4A.three_lows` [K] |
| the two flips, legal, link of `v` becomes `(P,w,Q,y,x)`, `R` differs from `w` | `Ch4A.figure_two_flips` [K] |
| Figure "The two flips", three drawings | `Ch4A.fig1`, `fig2`, `fig3`, `figure_flips` [K] ; found in the graphs: `figure_two_flips` |
| `H = 4`, `i = j = 0`: a high `R` would leave excess one | `figure_two_flips` (excess) with `excessGeTwo`; inside `two_flips` [F] |
| an ordinary `R` leaves (F1) with `R` its low; its two ordinary neighbors alternate with the highs | `split_alternate`, `f1_alternate` [F] ; inside `two_flips` |
| marking works in this case | `Ch4A.marked_four` [K] |
| `H = 5`, `i = 2`: failure impossible | `Ch4A.three_lows` [K] (only two lows) |
| `i = 1`, `R` high: excess two, `v` sees the low and at most one high, against (F1) | `f1_sees`, inside `two_flips` [F] |
| `i = 1`, `R` ordinary: excess three, restriction kept, lows `R` and `w` | `figure_two_flips` [K], inside `two_flips` [F] |
| the table of low vertices and ordinary opposites | `Ch4A.lows_fan`, `lows_ears1`, `lows_ears2` [R] |
| no such opposite meets the other low | `fan_lows`, `ears1_lows`, `ears2_lows` [F] |
| so for `i >= 1` there is no defect, and the sum is at least `5Y_6 + (4+i)Y_5` | `Ch4A.marked_five`, `sum_ge_five` [K, T] |
| `Y_5 < 0` | `Ch2.Y5_bounds` |

The statement `markedSet` at `H = 4` covers every `i, j`; the paper needs it for `i >= 1` or `i = j = 0`.

# Section 4, "Small disks" and "A seven on a triangulation without threes" (TeX lines 1386 to 1404, with (F7) above them)
[1] SmallDisksFirst, [G] PrintedDisks, [N] PrintedNoThree, [S] SmallDisks, [V] SmallDisksFive, all in Ch4A/. A disk is a `T.Side S`: `q = S.card`, `t = T.edgesIn S`, `m = (T.rim S).card`, `δ = T.dfc S`, `η = T.exc S`, `b` less the chords `= T.facesMeet S 1`. MISSING: nothing.
| Printed | Lean |
|---|---|
| (A1) with chords, `t >= 2q - b + 3 - δ + η` | `Side.a1` [1] |
| (F7), both parts | `Side.f7` [1] |
| planar bound on disconnected graphs, `3(q-1) - 6` | `planar_disconnected` [G] (`q >= 4`), from `planar` |
| `q = 6, 7, 8` with `t >= 10, 14, 16` are connected | `connected_of_edges` [G] |
| `q = 6`, `b <= 4`, `δ <= 1`: `m = 5`, `t = 10`, `b = 4`, `δ = 1`, `η = 0`, no chord | `Side.first_six` [1] |
| `q = 5`, `b = 4`, `δ = 0` impossible | `Side.first_five` [1] |
| a separating triangle cuts off a single three: `H = 4` ; `H = 5` without threes | `excessFourSepThree` [S] ; `excessFiveFlag` [V] |
| `δ + δ' <= H - 1`, `η + η' >= H - 4` | `two_sides` [G] ; at most one seven: `corners_excess` |
| two vertices: deficit at least three | `small_side` [S] |
| `t' >= 16`, `m <= 5`, not `4, 5`; at `m = 3` a complete graph on five | `bullet_two` [G], `Side.not_complete` [S] |
| three vertices: deficit at least three, none high | `bullet_three` [G] |
| `t' >= 14`, `δ' <= 1`; fails at `m = 3, 4`, the only possibilities | `bullet_three_t`, `bullet_three'` [G] |
| four vertices: `δ >= 2 + η`, `t' >= 11`, `δ' <= 2` | `bullet_four` [G] |
| not `m = 3`; `δ' = 2` at `m = 4`; `H = 5`, `δ = 2`, `η = 0` | `bullet_four'` [G] |
| the four form a complete graph with a center of degree three | `bullet_four_center` [G] |
| five vertices: at most nine edges | `bullet_five_le` [G] |
| at nine: `K_5` minus an edge, triangle boundary, the two nonadjacent vertices, deficit at least three | `bullet_five_nine` [G] |
| at most eight edges: deficit at least `2 + η` | `bullet_five_eight` [G] |
| both deficits two, `H = 5`, one side has positive excess, impossible | `bullet_five` [G] |
| the seven: highs on its link, set `S`, at most two additions, an ordinary neighbor exists, every edge on a face at `P`, `Z(S) >= 4Y_6 + 2Y_5`, for `H = 4, 5` | `seven_printed` [N] |
| the link is chordless | `Cyc.chord` (Tri/Cycle) |
| the case `j = 1` | `seven` (FourFours) |

# Section 4, "Four vertices of degree four" and "Two ways to fill a pentagon" (TeX lines 1491 to 1532)
[4] FourFours, [Q] Pentagon, [N] PrintedNoThree, [O] PrintedPentagon, all in Ch4A/. The pentagon with its two sides is `T.Pent C S S'`; names in [Q], [O] are in `SphereTri.Pent` unless `PentFig` is written. MISSING: nothing.
| Printed | Lean |
|---|---|
| every triangle is facial | `excessFiveFlag` |
| five sixes; the case as a whole | `excessFiveNoThree` [4] |
| a high triangle and any fourth high; one non-low opposite added; support; `Z >= 4Y_6 + Y_5` | `high_triangle` [4], `high_triangle_printed` [N] |
| the high graph is a five-cycle | `isHole_highs` [4] |
| the side graph is connected with `2r - 2 - δ` edges; `δ <= r - 1`; bounded faces are triangles | `side_graph` [O] ; `δ` counts the fours: `dfc_fours` |
| a side with at most one four has at most four vertices; the other has three fours; cycle and side; `Z >= 4Y_6 + 5Y_5`; every edge supported | `pent_small_printed` [O] |
| two fours on each side, sizes `3, 5` or `4, 4` | `pent_sizes` [O] |
| interior vertices have degree four or five | field `low` of `Pent` |
| the counts on the two sides sum to four | `sides_four` [O] |
| a leaf has `d - 1` consecutive cycle neighbors, a block of `d - 2` edges, ends adjacent to leaf and attachment | `leaf_cyc` [O] |
| inside a block only the leaf | `inside_block` [O], `mid_only` [Q] |
| Figure "Two fillings", Path: `2, 1, 3, 1, 2`, lines, shading | `PentFig.path_figure` [O] |
| Figure "Two fillings", Triangle with a leaf: `3, 1, 3, 2, 1` | `PentFig.tri_figure` [O] |
| a vertex labeled 3 has one neighbor on the other side | `sides_four` [O] |
| **Sizes three and five**: size three is a path | `path3` [Q] |
| middle of degree four: leaves of degrees four and five, blocks cover the cycle | `path_middle_four` [O] ; the set: `supported_leaves` [Q], `pent_leaves_sum` [O] |
| otherwise two fours, a common boundary vertex with three neighbors, only one such; one neighbor opposite, supporting both edges | `path_common` [O] |
| five vertices, six edges, two faces, which share an edge | `five_faces` [O] |
| there is a leaf | `leaf5` [Q] |
| the leaf supports exactly those two edges and is low | `five_leaf` [O] |
| a high edge with two low opposites | `clash`, `case35` [Q] |
| **Both sides of size four**: a triangle with a leaf | `leaf4` [Q] |
| the attachment has three internal and two boundary neighbors; ends of the block; others at most two; precisely the ends have three; the ends are not adjacent | `four_block` [O] |
| a block of length three is impossible | `leaf_low` [Q] |
| both leaves low; the middle of one block is an end of the other; a shared edge | `four_share` [O] |
| the end of the case | `case44`, `pentagonGood` [Q] |

`four_share` keeps the hypothesis that no high edge has two low opposites, which is a field of `Pent`; it shows the edge that contradicts it.

# Section 4, "Four units of excess" (TeX lines 1533 to 1579)
Files in Ch4B/ unless a path is given. "PT" = PrintedTables.lean, "PX" = PrintedText.lean, "PR" = PrintedRing.lean (these three hold
the statements as printed; the main proof does not import them, so the build must name them). Nothing is MISSING.
Hypotheses such as `ExcessTwoIso`, `NoTwoSevens`, `NoIndepThree`, `NoGoodSet`, `MarkedSet`, `ExcessFourSepThree` are the results of
earlier subsections, proved in other parts.

## Two highs with low opposites, (F8), (F9)
| Printed | Lean |
|---|---|
| H = 4, the case as a whole | `excessFourHexagon` (Ch4B.lean), `Ch4B.high_edge` (HighEdge) |
| flip PQ to obtain (F1) | `recover` (PT): excess 2, isomorphic to `splitFaces` |
| the face list (F1) and its thirteen letters | `L.a` ... `L.E`, `f1_printed` (PT) |
| to recover the graph flip an edge with ends of degree ≤ 5, opposites of degree ≥ 5 | `recover`, `IsRow` (PT) |
| the two displayed symmetries | `symA`, `symC`, `symA_faces`, `symC_faces` (PT) |
| they give the short list of seven edges | `f8Edges`, `f8_short` (PT) |
| cx, opposites a, A: two sevens | `f8_cx` (PT) |
| bc, a, i: a of degree seven, not adjacent to A | `f8_bc` (PT) |
| be, a, d: a of degree seven, not adjacent to A | `f8_be` (PT) |
| bi, c, d: a, A, d | `f8_bi` (PT) |
| de, b, D: a, A, D | `f8_de` (PT) |
| bd, e, i: hexagon with v = 2 | `f8_bd` (PT) |
| Dd, e, E: hexagon with v = 3 | `f8_Dd` (PT) |
| a seven not adjacent to a high is ruled out; triples in the last column are independent and high | `f8_bc` to `f8_de`; excluded by `NoIndepThree` inside `Ch4B.high_edge` |
| the first row is excluded by the two-sevens estimate | `NoTwoSevens` inside `Ch4B.high_edge` |
| (F9), row v = 2, thirteen entries | `sub2`, `f8_bd` (PT) |
| (F9), row v = 3, thirteen entries | `sub3`, `f8_Dd` (PT) |
| they give the face list of Section 6.2 | `f8_bd`, `f8_Dd` with `hex2Faces`, `hex3Faces`. That these two lists are the printed list of 6.2 belongs to Section 6 |

## Three fours, a seven
| Printed | Lean |
|---|---|
| henceforth no high edge has two low opposites | hypothesis `ho` of the lemmas, discharged by `Ch4B.high_edge` |
| three degree-fours, no seven: marking succeeds | `three_fours` (PX) |
| a seven with three degree-fours | `seven_good` (Seven) |

## One degree-three T and one degree-four X
| Printed | Lean |
|---|---|
| T, X not adjacent | `Del.not_adj` (PX) |
| else the link of X has a chord cutting off T, the outer triangle encloses T, X | `chord_at_four` (PX) |
| delete T, restore ABC | `Del`, `exists_del`, `Del.abc` (ThreeDel) |
| no separating triangles left | `Del.flag` (field); ABC was the only one: `Del.unique_sep` (PX) |
| lows are X and the r fours on ABC | `Del.lows` (PX) |
| S is the complement of T, X and two originally ordinary vertices | `Marked`, `Del.good` (ThreeDel) |
| r = 3: outside thirds distinct and joined in a triangle | `Flag.outside_triangle` (PX) |
| the six on the far side, deficit at most one, impossible | `Flag.no_three_lows` (FarSide), `Del.not_three` (ThreeDel) |
| r = 2: links (C,A,D,F) and (B,A,E,F) | `Flag.links_two` (PX) |
| D ≠ E or F would have degree three | `LowPair.three_of_eq` (PX) |
| beyond A, D, F, E six internal vertices | `LowPair.beyond` (FarSide) |
| X internal, deficit at most one, exterior walk a pentagon | `Side.pentagon` (PX) |
| X on it: the remaining vertex has degree five, adjacent to all five | `Side.pentagon` (PX) |
| X adjacent to at most one boundary vertex, also off the walk | `Side.pentagon` (PX), `Side.sees_one` (FarSide) |
| mark T, X, B, C | `Del.two_case` (ThreeDel) |
| a conflict with X needs two boundary neighbors | `LowPair.far_low` (FarSide), `LowPair.no_far`, `Flag.off_lows` (Three) |
| another opposite pair would use the third mark as endpoint | inside `Del.two_case`; `Del.unique_sep` (PX) |

## r ≤ 1
| Printed | Lean |
|---|---|
| the ring argument applies to twelve vertices | `Twelve.good` (PR), `Good` (Graph/Ring.lean) |
| ring length d + k - z ≤ 11 - d; k, z | `Twelve.ring_length`, `kEx`, `zLow` (PR) |
| total excess 1 + r | `Del.euler` (PX) |
| d = 6 | `Twelve.six` (TwelveMain) |
| r = 0: pentagon with one possible ear, the merger at X | `Twelve.one_ear` (PR) |
| hence r = 1, two highs U, V | `Twelve.two_highs` (TwelveMain) |
| at either high the ring is a pentagon | `Twelve.pentagon` (PR) |
| k = 0, z = 2 puts one vertex inside a quadrilateral | `Twelve.short_count` (PR) |
| that is impossible | `Twelve.no_short` (PR) |
| ears lie at mergers or exterior lows | `Twelve.ear`, `Twelve.merger_unique` (PR) |

### U, V adjacent
| Printed | Lean |
|---|---|
| both adjacent to C and X, the opposites of UV | `Twelve.adjacent_highs` (PR) |
| links (V,C,R_U,I_U,L_U,X), (U,C,R_V,I_V,L_V,X) | `Links`, `exists_links` (OneLowText); R, I, L are `r 2, r 3, r 4` and `s 2, s 3, s 4` |
| faces C R_U R_V, X L_U L_V | `Links.crr`, `Links.xll` (OneLowText) |
| the six R, I, L are distinct | `Links.six` (PR) |
| a coincidence gives another common neighbor of U, V | `Links.cross` (OneLowText) |
| AB = UV: T, X opposite at UV, treated by (F8) | `Del.on_UV` (PR) |
| mark T, X, L_U, L_V | `Links.side`, `Links.mid`, `Del.adjacent` (OneLowText) |
| the last three form a face away from T | `Del.face_away` (PR) with `Links.xll` |
| none is an adjacent opposite pair | `Del.no_opposite_pair` (PR) |
| the only complete four is T, A, B, C | `Del.complete_four` (PX) |
| insertion faces C U R_U, C V R_V, C R_U R_V | `Links.at_C` (PR) |
| first: opposites V, R_V, I_U; second symmetric | `Links.side_opposites`, `Links.symm` with `Del.opposite` (PR) |
| third: U, V and a vertex other than X, L_U, L_V | `Links.mid_opposites` with `Del.opposite` (PR) |
| the marking succeeds | `Del.adjacent` (OneLowText), `Del.good` |

### U, V not adjacent
| Printed | Lean |
|---|---|
| neither had degree seven in the original graph | `Del.not_seven` (PR) |
| A, B now have degree five | `Del.ab_five` (PR) |
| each high adjacent to one low, the two lows different | `Twelve.apart_lows` (PR) |
| one ear is the merger, the other the exterior low | `Twelve.One.ears` (PR) |
| the other high has four polygon neighbors, so it is adjacent to this low | `Twelve.One.four_nbrs` (PR) |
| R_0 = C, ..., R_5; M, S_1, ..., S_4 on R_k R_(k+1) | `Twelve.One`, `One.facts` (OneRing): `r i`, `w 0 = M`, `w k = S_k` |
| X = S_k with k = 2 or 3 | `Twelve.apart_ring` (PR), `case_one` (TwelveMain) |
| up to reversal ABC is C R_1 M | `Twelve.One.at_C` (PR); the two faces with U are excluded by `Del.not_seven` |
| mark T, X, R_k, R_(k+1); a face away from T | `Del.pentagon`, `Del.apart` (OneLowText), `Del.face_away` (PR) |
| the opposites of T are U, R_5, S_1 | `Twelve.One.opposites` with `Del.opposite` (PR) |
| success, end of the proof | `Del.apart`, `Del.one_case`, `three_good` (ThreeMain), `excessFourHexagon` |
