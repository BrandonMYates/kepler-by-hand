# Section 20, "Curvature along the long side" (TeX lines 4113-4204)
Lean names are in `KeplerHand.Ch20Printed`, file `KeplerHand/Ch20/Printed.lean`, unless another file is named. The text's coordinates
`(v,d)` are used there; `Fourth derivative` means `iteratedDerivWithin 4` on `[0,1]`. Entries are ordered `O, A, B, OA, OB` = 0, 1, 2, 3, 4.
Status: every mathematical claim is proved; nothing printed in this section is false.

| TeX line | Printed item | Lean | Status |
|---|---|---|---|
| 4114 | the interpolation needs a nonpositive fourth derivative | remark; the interpolation (C) belongs to Section 9 | not a claim of this section |
| 4114 | "proves it at each of the five entries" | `fourth_nonpos` | proved |
| 4114 | "At two of them the angles alone can have a positive fourth derivative" | `angles_can_be_positive` (A, OA, at f = 0), `ang_nonpos` (not at the others) | proved |
| 4114 | the edge term covers both by the same estimate | `Uh_fourth`, `loss_display`, `fourth_nonpos` | proved |
| 4118 | K, c, X, Y, g, ℓ, t, p, S, D | `K`, `c`, `X`, `Y`, `g`, `ell`, `t`, `p`, `S`, `D` | definitions |
| 4119-4122 | O, A, B; mixed entries `F_O + ½ d/dx F(xP)` | `entry` | definition |
| 4122 | L, M, R at f = 0, ½, 1; N is half the f derivative, z = 2f-1 | `nodes` | proved |
| 4124-4137 | the lemma, (20.1), (20.2), arbitrary lifts linear homogeneous in v, d with values in [0,.26] at A, B | `fourth_nonpos` | proved (`Ch20.fourthNonpos` has only the three lift choices of Section 17) |
| 4141 | β = 0; β = .065, .13 with the data of O | `beta`, `vI`, `dI` | definitions |
| 4142-4145 | E, a, b, e | `E`, `ca`, `cb`, `ce` | definitions |
| 4146 | Û = E, except E(A) + (.13)²E(O)/2 at A | `Uh_entry` | proved |
| 4146 | "by differentiating in v at O, using p_v = -.6f" | `Uh_ray`, `p_v` | proved |
| 4146 | "Expanding in powers of p" | `E_expand` | proved |
| 4147-4151 | the displayed formula for E'''' | `E_fourth` (right side: `Q`) | proved |
| 4152 | "Absorb the last term ... using p ≥ c" | `absorb`, `c_le_p` | proved |
| 4152 | lower bound 12p⁴ + 15p³ + 18p² + 11p | `Q_ge` (all five data) | proved |
| 4152 | after division by p^{11/2} it decreases | `low_anti` | proved (strictly, on p > 0) |
| 4152 | at A, OA, p = c+ℓ: -E'''' > 1/4 | `quarter`, `E_low`, `E_quarter` | proved |
| 4152 | Û'''' ≤ 0 everywhere, below -1/4 at those two | `Uh_fourth` | proved |
| 4156-4160 | Z; (α₁,-α₂,-α₃)' = ℓZ(1, (Y-Xt)/(Sp), (X-Yt)/(Sp)) at O, A, B | `Z`, `angles_first` | proved |
| 4161-4165 | the vector βZ(H, 1.5-J/S, -.5+4p/3-J/S); H; J | `mixed_OA`, `H`, `J`, `ray_deriv` | proved |
| 4166 | "At OB average the last two components" | `mixed_OB` | proved |
| 4166 | variations (.6f,1,0) and (.6f,1/2,1/2) per unit v | `variations` | proved |
| 4168 | multiplier B_* = D^{7/2}S⁴, factor p⁴ at A, DS at OA, OB | `Bst`, `Bst_pos` | proved |
| 4168-4171 | the polynomial vector in the form ∑ C(n,j) f^j (1-f)^{n-j}(U_j,V_j,Z_j) | `angles_fourth`, `row` | proved |
| 4172 | m_j; j = 0, 1 omitted at A, OA only | `table_minima`, `j₀` | definitions |
| 4175-4176 | n = 7, 11, 7, 10, 10 | `table_n` | proved |
| 4177 | min m_j: 14095, 1236, 23681, 49797, 37779 | `table_minima` (`tab1`) | proved: bound, and attained within one millionth |
| 4178 | min(m_j+.8U_j): 54686, 2657, 2229, 11631, 8814 | `table_minima` (`tab2`) | proved: bound, and attained within one millionth |
| 4181-4185 | omitted rows: U+.95Z ≥ 0, V+Z ≥ 0, 0 ≤ -Z/B_*(0) ≤ .5, .271 | `omitted_rows` | proved |
| 4186 | "Cancel p first if X = Y" | `cancel_p` | proved |
| 4186-4191 | the recurrence for numerators, T, exponents raised by one | `recurrence` | proved |
| 4191 | C(j,a)/C(n,a) for f^a in row j | `power_rows` | proved |
| 4191 | (HZ)'''' times D^{9/2}: five coefficients in degree four, all ≥ .041 | `HZ_fourth` | proved |
| 4195 | W_i = w_i + s_i u_i; at mixed entries W₁ = w₁+s₁u_{1,OP}, W₂ = w₂, W₃ = w₃ | `W`, `lift_entry` | definitions |
| 4195 | this gives an upper bound on the fourth derivative | `W_upper` | proved (equality at the ordinary entries) |
| 4195 | the lift terms use the derivatives at O since the lifts vanish there | `angSum_ray`, `entry_angSum`, `angSum_iter` | proved |
| 4195 | the last two fourth derivatives at O are nonpositive | `O_last` | proved |
| 4195 | α₁'''' at O ≤ α₁'''' at OP | `O_first` | proved |
| 4197 | W₁ ≤ .8(W₂+W₃); W₃ ≤ .95W₁+W₂+A₁/2 | `W_cond` | proved |
| 4197 | every row of the table has nonnegative product with W | `row_nonneg` | proved |
| 4197 | an omitted row gives at least Z_j A₁/2 | `row_omitted` | proved |
| 4197-4201 | the display with (1-f)^{n-1}(1-f+.542nf) ≤ A₁/4, both inequalities | `loss_display` | proved |
| 4202 | D/D(0) ≥ 1-.4f by concavity and the endpoint | `D_concave`, `D_ratio` | proved |
| 4202 | S/S(0) ≥ 1-.43f; p increases | `S_ratio`, `p_mono` | proved |
| 4202 | 1-qf ≥ (1-f)^q for 0 ≤ q ≤ 1 | `bern` | proved |
| 4202 | B_*(f)/B_*(0) ≥ (1-f)⁴, also at f = 1 | `B_ratio` | proved |
| 4202 | 10 ≤ n ≤ 11; (1-f)⁵(1+5f) ≤ 1 | `n_range`, `five_le` | proved |
| 4202 | "The edge estimate now gives (20.2)" | `fourth_nonpos` | proved |

Notes: the finite tables are exact rational arithmetic checked by Lean's kernel (`decide +kernel`), using the recurrence as printed.
The range f in [0,1], implicit in the text here, is stated in every theorem.
