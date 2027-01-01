# Section 10, TeX lines 3350-3473

`Dir/File/name` gives the file in `KeplerHand/`; other names are unique in the folder. Result: every printed number and all three lemmas hold as printed; nothing is missing.
Axioms: propext, Classical.choice, Quot.sound.

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3351 | seven rows of six numbers; applied to the seven scores | `ThreeRows/PrintedMotion/Tb`, `ThreeRows/PrintedMotion/motion_antitone`, `shortFaces` | proved |

**10.1 Simultaneous change of three dots**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3357 | p, q, r, M, F, ρ, D | `gramD`, `gramM2`, `rdot` | definition |
| 3365 | the three identities | `gramD_add_rdot_sq`, `sgnArctan`, `height63` | proved |
| 3368 | .59 ≤ F ≤ 1; all corners above .59² | `gramThreeRows`, `ThreeRows/Printed/corner_dets` | proved |
| 3370 | the motion, it exists; Δ = -F d/ds | `ThreeRows/Printed/Mot`, `ThreeRows/Printed/mot_exists`, `ThreeRows/PrintedMotion/path`, `ThreeRows/PrintedMotion/path_deriv` | proved |
| 3372 | Lemma 10.1: height, Δb_i, Δα_i > 0 | `ThreeRows/Printed/ratio_deriv`, `ThreeRows/Printed/sgn_dot`, `ThreeRows/Printed/ang_dot`, `ThreeRows/Printed/Dal_pos`, `height_scale`, `ang_mono` | proved |
| 3378 | homogeneous of degree two; (1+ρ²)' = 1+ρ²; Ḟ = -F+M²/(2F) | `ThreeRows/Printed/homog`, `ThreeRows/Printed/ratio_deriv`, `ThreeRows/Printed/F_dot` | proved |
| 3378 | the other is at least one; 1/6 - .207(1.207)/(2·.793) > 0 | `ThreeRows/Printed/Dal_case`, `ThreeRows/Printed/num_pos` | proved |

**10.2 Reducing two variables to seven rows**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3385 | (9-|Σv|²)/2 ≤ (9/2)(1-h²) < 2.714 | `ThreeRows/Printed/sum_p`, `ThreeRows/Printed/sum_p_le` | proved |
| 3388 | 1 ≤ q ≤ Q, Q > p | `ThreeRows/Printed/q_range` | proved |
| 3390 | L(p,q), its two values | `ThreeRows/Printed/Lq`, `ThreeRows/Printed/Lq_ends` | proved |
| 3394 | Lemma 10.2 | `ThreeRows/Printed/minus_rho_r`, `slope_bound` | proved |
| 3399 | the identity for ρ² | `ThreeRows/Printed/rho_sq` | proved |
| 3401 | ρ ≤ H(p); H'' = (3-2p)/(p⁴H³) > 0 | `ThreeRows/Printed/H`, `ThreeRows/Printed/rho_le_H`, `ThreeRows/Printed/H_deriv`, `ThreeRows/Printed/H_deriv2` | proved |
| 3403 | the two chords | `ThreeRows/Printed/chord1`, `ThreeRows/Printed/chord2` | proved |
| 3408 | p ≥ 1, |p-q| ≤ p-1, p_jp_k ≥ .25; ρ ≥ √(3-2p) ≥ 2.35-1.35p | `ThreeRows/Printed/root_chord` | proved |
| 3412 | 2.35-1.35p ≤ 2.25-1.19p for p ≥ 1 | `ThreeRows/Printed/slope_order` | proved |
| 3424 | (10.1), the six columns | `col_v`, `col_b`, `col_t`, `col_u`, `col_r`, `col_H` | proved |
| 3426 | division by the coefficients of 2-p, positive | `col_one`, `bern_nonneg` | proved |
| 3426 | the Bernstein coefficient formula | `ThreeRows/Printed/bern5` | proved |
| 3430 | the table, 42 entries, rounded to nearest | `ThreeRows/Printed/exactRow`, `ThreeRows/Printed/tabRow`, `ThreeRows/Printed/rounded`, `ThreeRows/PrintedMotion/Tb` | proved |

**10.3 Applying the table**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3442 | A_*, G, γ, y; R | `zeroScore`, `corner`, `yy` | definition |
| 3450 | the size bound 6 | `ThreeRows/PrintedMotion/Cond` | hypothesis |
| 3454 | U, V, E | `ThreeRows/PrintedMotion/Ul`, `ThreeRows/PrintedMotion/Vl`, `ThreeRows/PrintedMotion/El` | definition |
| 3460 | Lemma 10.3 under (10.2) | `ThreeRows/PrintedMotion/motion_antitone`, `ThreeRows/PrintedMotion/Cond`, `ThreeRows/PrintedMotion/least`, `ThreeRows/PrintedMotion/step` | proved |
| 3466 | the clipped angles | `gamma_le`, `ang_mono` (differences along the motion, not almost everywhere derivatives) | proved |
| 3466 | (r_i/M)' = r_i/(2M); the edge term | `ThreeRows/Printed/ratio_dot`, `ThreeRows/Printed/edge_dot` | proved |
| 3466 | Σ Λ_i(p_i-.5) = Σ λ_i(q_i-1) | `ThreeRows/Printed/lam_sum` | proved |
| 3468 | T_i(B), ΔR ≥ ΣT_i(F) | `ThreeRows/Printed/Tform`, `Psi'_ge`, `sum_mono` | proved |
| 3471 | concave in p; (a,b) = (1,1), (2.714,2) | `ThreeRows/Printed/concave_form`, `ThreeRows/Printed/concave_sign`, `ThreeRows/Printed/concave_on`, `left_part` | proved |
| 3471 | weighted average of the unrounded entries; both limits at c | `right_part`, `corner_bound` | proved |
| 3471 | cost of rounding at most .003 | `err_le`, `row_exact` | proved |
| 3471 | affine in B; conclusion | `TT_affine`, `sum_mono` | proved |
