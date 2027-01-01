# Section 24 outside Theorem 24.1 and Lemma 24.1: 24.1, 24.2, touching pairs, 24.6; and proofs of Corollaries C, D
Namespace KeplerHand.Cons; statements in Contracts/Cons.lean; all of them together: `allStatements_main` (Cons/IntroMain.lean).
| Printed | Lean | |
|---|---|---|
| Cor 24.1 (a), (b); 13.26, 26.52 | `cor1a`, `cor1b`; `sum_norm_gt`, `thirteen_const` | proved |
| 24 + 14/sqrt 27 = 26.69... | `fejesToth_const` | proved (the conjecture itself is quoted) |
| Cor 24.2 | `cor2` | proved |
| Touching: 2.5876 - 2.52 u.w; twelve contacts cover the sphere | inside `exposed_twelve` | proved |
| d_v <= 11 contributes < 2.2026 r^2 (12 - d_v) | `exposed_le` | proved |
| r = 1/.63 > sqrt 2, volume of W >= 4 sqrt 2 n | `radius_gt`, `volume_W` | proved |
| isoperimetric inequality; 15.353 | Contracts/Iso, `iso_boundaryArea`; `const_lt` | proved |
| 2.2026/.3969; sum (12 - d_v) > 2.766 n^(2/3) | `sum_deficit_gt` | proved |
| touching pairs = half the sum of d_v; 6n - 1.383 n^(2/3) | `sum_nbrs`, `card_pairs`; `corollaryE1`, `corollaryE` (any radius) | proved |
| d_L, convergence, limit, deficit, moving upper density <= pi/sqrt 18 | definitions in Contracts/Cons; `movingLe` | proved |
| Lemma 24.2 | `compact1`, `compact2`, `compact3`; D_v = lim D_{v_j}: `Converges.tendsto_defi` | proved |
| layer distance, prism volume 2 sqrt 3 sqrt(8/3) = 4 sqrt 2 | `prism_volume`; `Frame.volume_cell`, `cell_cover`, `cell_disjoint` | proved |
| B_R(x) has |B_R|/(4 sqrt 2) + O(R^2) centers, uniformly | `barlowCount`, `barlowDensity` | proved |
| (eq:deficitsum) | `Equal.deficitSum` | proved |
| Theorem 24.3 (a), (b), (c), Corollary F | `equalityTheorem`, `corollaryF`, `corollaryF_printed` (with δ and R₀, as printed); part (a) as printed: `defi_zero_printed` | proved |
| removing one ball does not change the density | `density_remove`, `barlow_remove` | proved |
| s, eta depending on L, eps; (s+1)^3 centers | `exists_threshold`; `cnt_le`, `bad_le` | proved |
| Kuperberg's two notions, Cor 24.3; periodic W_j, W_j -> W | `recurrentTheorem`; `per_periodic`, `per_conv` | proved |
| Corollary C, proof | `count_le`, `covered_le_count`, `frac_le`, `corollaryC` | proved |
| sqrt 2 - 1 = .4142... | `sqrt_two_sub_one` | proved |
| Corollary D, proof: N + O(R^2), the quotient, P_lambda = R^3 | `shell_count`, `truncated_quot`, `fcc_outer_ae` (up to measure zero, since the balls are open in Lean) | proved |
