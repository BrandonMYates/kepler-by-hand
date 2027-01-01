# Section 14 (`sec:SquareLift`), TeX lines 3609-3666
Names marked P are in `KeplerHand.Ax.Lft`, file `Ch13/PrintedLift.lean`; `chordJ*` without P are in `Ch13/Integrals.lean`. Nothing in the main proof imports
these two files, so the full build must name them. The others are in `KeplerHand.Ax`, `Ch13/Lift.lean`.
`ms T s`, `dd T s`, `D T s`, `D0 T` are μ, d, D, D0; `br f s` is the bracket ⟨f⟩; `F1 u s,…,F4 u s` are f_1,…,f_4 at x = s/m.
**Result: every item is proved as printed. Nothing is false. Nothing is missing.** Axioms: propext, Classical.choice, Quot.sound.

| TeX line | Printed item | Lean | Status |
|---|---|---|---|
| 3612 | u = hλ, h = .26 | in the statements | definition |
| 3614 | the chord error J(P) | `chordJ` | definition |
| 3620, 3621 | the table: 2, -6, 14, 80, -20, 2, 24, 72, -50 (thousandths), s = 0 included | `table_lift` P (from `liftTable`) | proved |
| 3626 | J(P) as a double integral of P'' | `chordJ_eq` | proved |
| 3627 | J(uP) = h²∫P'(u+z(h-u))dz | `chordJ_mul` | proved |
| 3629 | for increasing P'' or P' the maxima are at λ = 1 | `chord_mono`, `chord_mul` | proved |
| 3629 | values at λ = 1: P(0)-P(h)+hP'(h), h²P'(h) | `chordJ_one` P, `chordJ_mul_one` P (limits λ → 1) | proved |
| 3633 | D0 = (1-T)(1+T-2K²) in (.48,.585) | `D0` P, `D0_range` P | proved |
| 3635-3637 | β1', β1'', β3'' | `beta_derivs` P | proved |
| 3639 | t, μ, d, D = (1-T²)(1-K²)-d² | `ms`, `dd`, `D` P, `D_W` P, `D_zero` P | definition |
| 3639 | the brackets | `br` P, `br_dslope` P | definition |
| 3641, 3642 | f_1' and f_1'' as brackets | `f1_brackets` P | proved |
| 3643, 3644 | f_2' and f_2'' as brackets | `f2_brackets` P | proved |
| 3646 | D < .626, μ > .33; the f_2 entries | `D_ub` P, `mu_gt` P, `chord_f2`, `chord_uf2` | proved |
| 3648 | both f_1 derivatives increase in u | `f1_mono` P | proved |
| 3648 | both are convex in s | `f1_convex` P | proved |
| 3650 | second s derivative of μD^(-3/2), divided by 3D^(-5/2), positive | `second_a` P | proved |
| 3651 | second s derivative of μ²D^(-5/2), divided by 2D^(-5/2), positive | `second_b` P | proved |
| 3653 | d ≤ K/2, D < 1, completing the square | `dd_ub`, `is_one`, `second_b` P | proved |
| 3653 | pairs (46812, 47122) at s = 0 and (79618, 71572) at s = m, in millionths | `f1_ends` P | proved |
| 3655 | 2s(1-T²)f_1' = (K-Tt)/√D - K(1-T)/√D0 | `f1_closed` P | proved |
| 3657 | ∂α3/∂T = -D^(-1/2) | `db3s` (in u, so with the factor 1/2) | proved |
| 3657 | f_3'' is minus a quarter of the secant slope; f_3'' ≤ K(1-T)(2T-1-K²)/(4D0^(5/2)) | `f3_second` P | proved |
| 3657 | "as required": this gives the entry 2 | `f3_second` P (last part), `inc_f3` | proved |
| 3661 | f_4 = s(s/√(1-u)-√(1-u)/2)/√(c(c+s)) | `F4` P, `F4_eq` P | proved |
| 3661 | its second derivative increases in u | `F4_second` P | proved |
| 3661 | at λ = 1 the error is s(a0+a1s)/√(c(c+s)) | `F4_one` P | proved |
| 3663, 3664 | a0, a1 | `a0`, `a1` P | definition |
| 3666 | both are positive; substitution at s = m suffices | `edge_coeffs` P, `F4_end` P | proved |
