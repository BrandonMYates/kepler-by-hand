# Section 19, A quadratic correction for the edge (TeX lines 4043 to 4112)
Lean names without a file are in `KeplerHand/Ch18/PrintedEdge.lean`, namespace `KeplerHand.Ch19Printed`, stated in λ (`l`).
`Edge` = `Ch18Edge.lean` (namespace `Ch18`, in f with λ = .6f). `U_eq_edgeU`, `Uh_eq`, `dots`, `entries_eq` identify the two versions.
Every item is proved as printed. Nothing is false. Axioms: propext, Classical.choice, Quot.sound.

| Line | Printed | Lean | Status |
|---|---|---|---|
| 4046-4048 | v, d, g, p, p0, t, X, Y | `v`, `d`, `g`, `pg`/`p`, `p0`, `t`, `X`, `Y` | definitions |
| 4050 | 0 <= d <= v, d < g | `range` | proved |
| 4050 | U is the long edge's portion of the score | `edge_portion` | proved |
| 4052 | U, first form | `U` | definition |
| 4053 | U, second form | `U_form` | proved |
| 4055 | lower bound from the five entries, no error from the lifts | `lemma2` | proved |
| 4061-4063 | H(g) and Û | `H`, `Uh` | definitions |
| 4066 | Lemma U >= Û | `U_ge` | proved by the printed steps (`edgeU_ge`, Edge, is the older proof) |
| 4069 | z, B, (1-z)^(-1/2) = 1+zB | `B`, `B_id`, `z_lt` | proved |
| 4069-4071 | it suffices to show ... | `suffices_id` | proved as an identity for U-Û |
| 4073 | (p-g)/g = λ-K+cv/g | `pg_over` | proved |
| 4073 | 1 <= 2B <= 1/(1-z) | `B_bd` | proved |
| 4073 | the case p >= g | `case_ge` | proved |
| 4073 | otherwise β = K-λ > 0 | `beta_pos` | proved |
| 4073 | p >= g p0, sqrt(p0/p) <= 1/g | `sqrt_ratio` | proved |
| 4073-4076 | it is sufficient that ..., or cv >= β(gv+d^2) | `case_lt`, `or_form` (equivalence) | proved |
| 4078 | gv+d^2 <= (g+v)v = v | `gv_le` | proved |
| 4078 | β < c | `beta_lt` | proved |
| 4083-4087 | O, A, B, U*_O, U*_A, U*_B, U*_OP | `Uh` at the nodes, `UOA`, `UOB` | definitions |
| 4092 | Lemma, the interpolation of U | `lemma2` | proved from the two comparisons (`edgeRay`, Edge, is the older proof) |
| 4097 | z = λg/p <= .51 | `z_le` | proved |
| 4099 | sqrt(p) H'' = ... | `H2_formula` | proved |
| 4099 | <= -.38 | `H2_bound` | proved |
| 4100 | p^(3/2) H''' = ... | `H3_formula` | proved |
| 4100 | >= 0 | `H3_bound` | proved |
| 4102 | g = 1-.26s+d | `g_line` | proved |
| 4102 | H''+(λ-K)/sqrt(p0) <= 0 | `H2_line` | proved |
| 4102 | Û is concave on a+b = s | `Uh_concave` | proved |
| 4102 | third derivative on either ray nonpositive | `third_nonpos` | proved |
| 4102 | first comparison of (D), M12 = 0 | `comparison_one` | proved |
| 4102 | second comparison of (D), E1 = E2 = 0 | `comparison_two` | proved |
| 4102 | quadratic interpolation error of 17.1 | `ray_rolle` (through `Ch17.er_rolle`) | proved |
| 4107 | entries at O, B agree with U | `agree_B` | proved |
| 4107 | entries at OA, OB agree with U | `agree_slopes`, `agree_mixed` | proved |
| 4109 | U*_A = sqrt(1-(.13/.87)^2) U(A) + (.13)^2 U(O)/2 | `entry_A` | proved |
| 4111 | both factors constant and positive | `factors_pos` | proved |
| 4111 | the fourth derivative is bounded in Section 20 | see Sec20.md | pointer |
| | the entries are those used in Sections 9 and 20 | `entries_eq` | proved |

`lemma2` applies the two comparisons of (D) directly for two rays; it does not quote the general two-draw lemma of Section 9.
