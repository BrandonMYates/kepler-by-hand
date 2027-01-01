# Section 11, TeX lines 3474-3504

`Dir/File/name` gives the file in `KeplerHand/`; other names are unique in the folder. Result: every printed number holds as printed; nothing is missing.
Axioms: propext, Classical.choice, Quot.sound.

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3475 | t, v, T, a, d, F²; P, Q, ∂α₃ = -vP-tQ | `InnerSquare/Printed/alpha1`, `InnerSquare/Printed/alpha2`, `InnerSquare/Printed/alpha3`, `InnerSquare/Printed/P_Q`, `speedP` | proved |
| 3483 | F³(P_t, Q_v, P_T, Q_T) | `InnerSquare/Printed/P_t`, `InnerSquare/Printed/Q_v`, `InnerSquare/Printed/P_T`, `InnerSquare/Printed/Q_T` | proved |

**11.1 Both gaps at most k**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3488 | .64 ≤ P, Q ≤ .95 | `InnerSquare/Printed/claim`, `speed_le`, `speed_ge` | proved |
| 3488 | F² ≥ .5; .5+v(.5-v) ≤ (2/3)(1-v²) | `InnerSquare/Printed/F_half`, `speedP_mono_t`, `speedP_anti_T` | proved |
| 3490 | D = .37(1.63-2K²) | `InnerSquare/Printed/D0`, `InnerSquare/Printed/D_val` | proved |
| 3492 | the tangent bound | `InnerSquare/Printed/tangent` | proved |
| 3494 | concave in v; .64√D < 1 | `InnerSquare/Printed/dif`, `InnerSquare/Printed/dif_concave`, `InnerSquare/Printed/root_lt` | proved |
| 3494 | above .64 at both ends | `InnerSquare/Printed/ends` | proved |

**11.2 Moving to an axis**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3498 | cos α₃ ≥ (.5-tv)/(1-tv) ≥ 1/3 | `InnerSquare/Printed/cos_third`, `third_le` | proved |
| 3498 | credits grow at most as fast as the angles | `cap_mono` | proved |
| 3500 | the display with C_i | `innerBound`, `min_mul_le`, `innerSquareMotion` (as increments over the step, not derivatives) | proved |
| 3503 | symmetric; 18 comparisons positive | `InnerSquare/Printed/bound_symm`, `InnerSquare/Printed/comparisons`, `inner_table`, `innerCol_pos` | proved |
| 3503 | conclusion | `innerSquareMotion` | proved |
