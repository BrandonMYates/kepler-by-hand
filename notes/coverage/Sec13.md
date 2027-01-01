# Section 13 (`sec:SquareAxes`), TeX lines 3562-3607
Names are in `KeplerHand.Ax`. Those marked P are in `Ch13/Printed.lean`, which nothing in the main proof imports, so the full build must name it.
The others are in `Ch13/{Base,Hermite,Axis,Start}.lean`. `axm` is m, `axA1 u, axA2 u, axA3 u` are α1, α2, α3 as functions of s, `iv` is 1/F.
**Result: every printed number and formula is proved. Nothing is false. Nothing is missing.** One difference in the order of the argument: note 1.
Axioms: propext, Classical.choice, Quot.sound.

| TeX line | Printed item | Lean | Status |
|---|---|---|---|
| 3565 | s = mx, r = 0, 0 ≤ x ≤ 1; β_i = α_i(0) | `axm`, `axA1`, `axA2`, `axA3` | definition |
| 3567 | f_i = (α_i(s)-β_i)/s | `fA` P, `fA_pos` P | definition |
| 3568 | f_4 = s(s-a)/√(2ac(c+s)) | `f4` P, `f4_eq` P | definition |
| 3570 | continuous extensions at zero | `fA_zero` P, `fA_cont_zero` P, `ax_deriv` P | proved |
| 3572 | the cubic with L, E, U, V | `axCubic` | definition |
| 3577-3584 | the table, all 32 entries, for f_1,…,f_4 at u = 0, h, on 0 ≤ x ≤ 1 | `table_f` P (from `axisTable`) | proved |
| 3590 | the s derivatives of α1, α2+α3, α3-α2 | `dsA`, `dsum`, `ddiff` | proved |
| 3590 | F² = (1-T²)(1-K²)-(t-TK)², two positive affine factors | `W_eq`, `factors` | proved |
| 3590 | the general product P of reciprocal powers, S_i | `Prod.P`, `Prod.S` P | definition |
| 3590 | S_i' = -iS_{i+1} | `Prod.S_deriv` P; also `Prod.P_deriv` P | proved |
| 3592 | P⁗/P = S1⁴+6S1²S2+3S2²+8S1S3+6S4 ≥ 0 | `Prod.fourth` P, `Prod.fourth_nonneg` P | proved |
| 3594 | S3² ≤ S2S4 | `Prod.S3_sq` P | proved |
| 3594 | averaging: signs of the fourth derivatives of f1, f3-f2, f2+f3, f2 | `fourth_avg` P, `fourth_signs` P | proved, on 0 < x ≤ 1 (note 1) |
| 3594 | f_4: powers 3/2, 1/2, -1/2 with 1, -(2c+a), c(c+a); sign positive | `f4_expand` P, `f4_fourth` P | proved |
| 3596 | nodes 0, 0, 1, 1 and 0, 1/2, 1/2, 1; error = nodal product · f⁗(ξ)/24 | `dbl_error` P, `mid_error` P, `nodal_signs` P | proved |
| 3596 | four applications of Rolle's theorem | `rolle1`, `rolle4` | proved |
| 3596 | for f_3 average the two cubics | `f3_average` P | proved |
| 3600 | (U,V) = (p-f'(0), f'(1)-p) | `dbl_nodes` P | proved |
| 3600 | (U,V) = (z-r, z+r), z = 4((L+E)/2-f(1/2)), r = 2(p-f'(1/2)) | `mid_nodes` P | proved |
| 3600 | f_i'(0) = mα_i''(0)/2 | `fA_deriv_zero` P (derivative from the right) | proved |
| 3600 | f_i'(x) = (α_i'(mx)-f_i(x))/x | `fA_deriv` P | proved |
| 3600 | cot α_i = (t_i-t_jt_l)/F | `cot_eq` P | proved |
| 3604, 3605 | .07933, -.07223, .12565, -.25017; β1 = β2 | `table_start` P (from `axisStart`) | proved |

Notes.
1. For the table, the cubic is subtracted under the average: the error formula is applied to the derivatives of α1, α2+α3, α3-α2 on [0,τ], and the
   result is integrated. The text averages first and then applies the error formula to f_i. The steps are the same, their order is exchanged.
2. The closed numbers are evaluated by interval arithmetic and Taylor bounds, not with the rational angle bound of Section 9.4.
