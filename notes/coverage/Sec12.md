# Section 12 (`sec:MixedSquare`), TeX lines 3505-3560
Names marked P are in `KeplerHand.MixedSquare.Printed` (files `MixedSquare/Printed.lean`, `MixedSquare/PrintedH.lean`; nothing imports them, so
the full build must name them). Other names are in `KeplerHand.MixedSquare` (`MixedSquare.lean`, `MixedSquare/{Mean,Integral,Angles,Edge}.lean`,
`Contracts/MixedSquare.lean`). Lean writes `mm` for m, `Dg a X Y` for D, `MM` for M, `Om` for Ω, and `u = 0.26 l`.
**Result: every item is proved as printed. Nothing is false. Nothing is missing.** Axioms: propext, Classical.choice, Quot.sound.

| TeX line | Printed item | Lean | Status |
|---|---|---|---|
| 3508 | K = 11/27, m = K+.207, c = 1-K = 16/27, a = 1-T, T = (1+u)/2, h = .26 | `mm`, `MM`, `mixR` (numbers in place) | definition |
| 3510 | D = 1+2tvT-t²-v²-T² | `gramD`, `Dg` | definition |
| 3510 | M = √(2a(c+s)(c+r)); W = (w1+s1u, w2, w3) | `MM`, `mixR` | definition |
| 3513 | D > 0 by separate concavity and the corners | `Dg_concave`, `Dg_concave0`, `corner00`, `corner11`, `corner01`, `Dg_pos` | proved |
| 3513 | cos α3 ≥ (.5-tv)/(1-tv) ≥ 1/3 | `InnerSquare.Printed.cos_third` | proved |
| 3513 | R_* with both credits replaced by G; the third is zero | `OuterSq.score_ge`, `OuterSquarePrinted.G_le` (Section 15) | proved |
| 3515, 3517 | the mixed increment [R_*]; only the angles and two edge terms contribute | `mixR`, `mixedSquareBound` (multiplied by sr), `OuterSquarePrinted.mixed_bound'` | proved |
| 3521 | uniform X, Y; Ω = aD^(-3/2); means as integrals times sr | `Rect`, `Om`, `lin_int` | definition |
| 3523 | EΩ ≤ 1.8 | `mean_le` | proved |
| 3524 | E(ZΩ) ≥ .85 EZ for Z = 1, X, Y, m-X, m-Y | `mean_ge`, `mean_ge_*` | proved |
| 3527 | variance ratios 1/3, 1/8, 1/2 | `variances` P | proved |
| 3527 | D = 1-T²-a(t²+v²)-T(t-v)² | `D_form` P | proved |
| 3529 | display: both bounds for ED, by completing squares | `square` P, `mean_D` P | proved |
| 3532 | (ED)³/a² ≤ 27(2-.6K²)⁴/256 < .85⁻² | `cube_bound` P | proved |
| 3532 | Jensen's inequality for D^(-3/2) | `mean_ge` (tangent at the weighted mean) | proved |
| 3534 | the mean is convex in each side length | `rmean_convex_s`, `rmean_convex_r` | proved |
| 3534 | mean at side lengths 0, m at most the average of the four corners | `rmean_corners` | proved |
| 3534 | equal corners: Ω⁻² ≥ a(1+T-2K²)³, log-concave, Ω < 1.13 | `equal_dots` P, `logconcave_ends`, `equal_corner` | proved |
| 3534 | unequal corners: formula for D with .207; 3a(T+.207K) > D; Ω increases; < 2.4 at T = .63 | `unequal_dots` P, `omega_mono` P, `corner01` | proved |
| 3534 | at most half the corners are unequal | `mean_le` | proved |
| 3538 | F³∂s∂r(α1,α2,α3) = (Tt-v, Tv-t, 1-T²) | `angS_deriv`, `phiS_deriv` | proved |
| 3540 | C, L, N | `mC`, `mL`, `mN`; L, N before the reduction in `angle_integral` | definition |
| 3543 | the angle contribution is E(Ω(C+LX+NY)) by two integrations | `mixed_integral`, `angle_integral` | proved |
| 3543, 3545 | subtract P; the bound .85(C+(Ls+Nr)/2)+.95 min(0,P) | `angle_lower` | proved |
| 3547 | concave and nondecreasing in C, L, N | `low_concave` P, `low_mono` P | proved |
| 3547 | the reductions .062[w2+s2-w1]+, .062[w1+s1-w2]+ | `mL`, `mN`, `inv_chord`, `combine` | proved |
| 3547 | L = W1+2s1+(w2-w1-s1)/a, N = W1+W2-L | `L_N` P | proved |
| 3547 | the chord of 1/a exceeds it by at most .13²/(4·.5·.37²) < .062 | `chord_a` P | proved |
| 3549, 3551 | the edge contributes -A1 s H(s,r); formula for H | `edge_diff`, `H`, `H_print` P | proved |
| 3553 | H increases in s, since 2c+a+s > c+√(c(c+r)) | `H_mono`, `H_sign` P | proved |
| 3553 | at s = m > a both factors positive, decreasing and convex in r | `H_factors` P, `m_gt` P, `factors_r` P | proved |
| 3553 | both increasing and convex in u | `factors_u` P | proved |
| 3553 | the two chords; four corners; (1.30,.65), (1.66,.86) | `H_chord_r`, `H_chord_l`, `corners`, `H_le` | proved |
| 3555, 3557 | summary: [R_*] at least the chord in u of B | `mB`, `B_eq` P, `mixedSquareBound` | proved |
| 3560 | at either endpoint B is affine in each gap | `B_affine` P | proved |
