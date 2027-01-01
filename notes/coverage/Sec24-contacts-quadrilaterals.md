# Section 24, Theorem 24.1: two paragraphs of the proof (namespace KeplerHand.Shell)

## Contacts at a point (Cons/ShellPoint.lean)
| Printed | Lean |
|---|---|
| angle A_* if the ends are in contact, greater than 1.62 otherwise | `ang_contacts`, `g_half`, `g_far` (`g_m`: g(m) > 1.62) |
| the gap is this angle or 2π minus it | `gap_cases` (gaps: `GapsExist`, Cons/Gaps.lean) |
| 6A_* > 2π; six gaps are too many | `gap_numbers`, `not_six` |
| 5A_* < 2π < 4A_* + 1.62; five are excluded | `gap_numbers`, `not_five` |
| at most four contacts | `shellFour` (Cons/ShellCover.lean) |
| each gap at most 2π - 3A_* < π | `four_gaps`, `four_gaps_exist` |
| 4(1.62) > 2π > 4A_*; one, two or three gaps equal A_* | `gap_numbers`, `four_gaps`, `four_gaps_exist` |
| a gap A_* belongs to a triangle of three mutual contacts | `four_gaps`, `four_gaps_exist` (t i = A_* iff the ends are in contact) |

## Quadrilaterals (Cons/ShellQuad.lean)
| Printed | Lean |
|---|---|
| projections (a+b)/(2(1+x)), opposite normal components | inside `quad_sum` |
| (eq:shellquad) c+d = (a+b)/(1+x), (1+x)(1+y) = 1 | `quad_sum`, `quad_mul` |
| (eq:shelldiag) x ≥ 0, y ≤ 0 | `quad_diag`, `diag` |
| x, y > -.172 | `quad_dots` |
| corner angles between 1.62 and 2.17 | `QuadRange` (Contracts) |
| (eq:shelladj) θ+ψ ≤ 2B - .03x² | `quadAdj` |
| G(s) = arccos((4e^s-5)/3), s = log(1+x), G(0) = B | `G`, `g_eq_G`, `g_zero` |
| .828 < e^r < 1.208 | hypotheses of `G_*`, checked in `G_pair` |
| formula for G'' and G'' < -.05 | `G_deriv`, `G_deriv2`, `G2_lt` |
| G(s)+G(-s) ≤ 2B - .05s², |x| ≤ 1.208|s| | `G_pair`, `sq_le_log` |
