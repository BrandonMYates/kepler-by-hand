# Section 24, Theorem 24.1: (eq:shellarea), "The area budget", numbers of "Seven long edges: the regions"
Names are in KeplerHand.Shell. Three standard axioms only.

## After the theorem, and (eq:shellarea) (Cons/ShellAreaF.lean)
| Printed | Lean |
|---|---|
| ranges of A_*, B, C, 4π - 20σ | `consts` |
| X(x,y,z), g(z) = arccos((4z-1)/3); g(1/2) = A_*, g(0) = B, g(m) > 1.62 | `angX`, `g_eq`, `g_half`, `g_zero`, `g_m` (Contracts/Shell, Cons/ShellQuad, Cons/ShellPoint) |
| F(x,y,z) | `F` (Contracts/ShellRegions) |
| ∂F/∂x = (y+z-1-x)/((1+x)√D) | `shellarea` |
| the sign changes only from positive to negative; minimum at an end | `F_edge` |
| minimum of F on a box at a corner; D positive on the box if positive at the corners | `F_box` (D concave: `gramConcave`, `gramBox` in Trig) |
| quadrilateral angles between 1.62 and 2.17 | `quadRange` |

## The area budget (Cons/ShellAreaF.lean, Cons/ShellBudget.lean, Cons/ShellBudgetFull.lean)
| Printed | Lean |
|---|---|
| types N, S, V | `Kind` |
| three sides V are excluded | inside `pay_le` (from `sum_gt`) |
| table: NNN 0, NNV 0, NNS .1028, NSS .2766, NSV .3642, NVV .6506, SSS .5024, SSV .7112, SVV 1.0284 | `F_NNN`, `tNNV`, `tNNS`, `tNSS`, `tNSV`, `tNVV`, `tSSS`, `tSSV`, `tSVV` |
| the entries are corner values, exact to the printed digits | `table_sharp` |
| NNV: value 0 attained at x = -1/3 | `F_third` |
| D > .19 at all corners | first half of each `t...` (`At`), for the whole box |
| amount jp + q(j-1), further p for each V if j ≥ 2, NNV may lack p | `pay`, `pay_le`, `face_pay` |
| the triangle across the side V covers the loss | `v_pays` |
| the areas add to 4π | `exc_sum`, `areaSum` |
| 30 edges, 20 triangles, sum of j is 2k | `Ed_card`, `card20`, `sum_long` |
| 2pk + q(N₂+2N₃) ≤ 4π - 20σ < 1.541 | `budget_ineq`, `shellBudget_ineq` |
| at most 24 contacts, k ≥ 6 | `six_le` |
| k = 6, or k = 7 and N₂ + 2N₃ ≤ 1 | `shellBudget` |

## Seven long edges: numbers (Cons/ShellAreaPent.lean)
| Printed | Lean |
|---|---|
| the table, rows [-1/3,-.25], [-.25,-.125], [-.125,.12] | `pent_row1`, `pent_row2`, `pent_row3` |
| x, y > .12 | `pentDots` |
| the four ranges for x, y in [.12, m] | `pentAngles` |
| X decreases in z; its derivative in x has the sign of y - xz | `angX_anti`, `angX_deriv`, `angX_mono` |
| angles at b, c in (2.42, 2.65), at o in (3.10, 3.26) | `pent_sums` (at a, d: first part of `pentAngles`) |
| (eq:shellpent) itself and the distinct corners | `pent`, `had`, `hnd` in `no_pent` (Cons/ShellSeven.lean) |

## Division of the sphere (Cons/ShellDivides.lean)
| Printed | Lean |
|---|---|
| two triangles and two squares at every point | `four_regions`, `counts_at` |
| eight triangles, six squares | `count_regions` |
| the arcs divide the sphere into them | `normal`, `face_in`, `face_contact`, `reg_disjoint`, `divides_of_local` (from `GapsAt` and the closed squares) |
