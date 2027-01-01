# Section 15 (`sec:OuterSquare`), TeX lines 3668-3736
Lean names without prefix are in `KeplerHand.OuterSquarePrinted`: file `OuterSquare/Printed.lean`, or `OuterSquare/PrintedFinal.lean` (marked F; there the
results of Sections 12 to 14 are inserted, so nothing is assumed). `OuterSq.` names are the older files `OuterSquare/*.lean`.
**Result: every item is proved as printed. Nothing is false. Nothing is missing.** Axioms: propext, Classical.choice, Quot.sound.
Notation: `false, true` are `u = 0, h`; the axes `i = 1, 2` are `0, 1` in `Fin 2`; `row` holds the table of Section 13.

| TeX line | Printed item | Lean | Status |
|---|---|---|---|
| 3669 | the estimates combine to the inequality on the outer square | `outer_square` (F); `OuterSq.outerSquareNonneg` | proved |
| 3671 | s = m x1, r = m x2, u = hλ | `param` | proved |
| 3671 | two copies of a triple of independent bits, means x1, x2, λ | `bit`, `bit_law`, `two_copies` | proved |
| 3671 | gap counts p, q, each in {0,1,2} (independent, binomial) | `count_le`, `two_copies`, `OuterSq.bin` | proved |
| 3675 | (9.D) on the lift, with the two endpoints as nodes | `lift_draw` | proved |
| 3675 | conditional mean is at least (1-λ)a+λb-λ(1-λ)e | `conditional_mean`, `conditional_mean_eq` | proved |
| 3677 | display: completed square | `conditional_mean` (second part), `OuterSq.two_draw_identity` | proved |
| 3681 | J = a+b-e; 2√(ab) ≥ 2min(a,b); test J+2min(a,b) ≥ 0 suffices | `two_sqrt_ge`, `sufficient_test` | proved |
| 3685 | only two count pairs in one order need the last term | `J_negative_iff`, `J_positive` | proved |
| 3689 | value at s=r=0 with both credits replaced by G; starting angles; upper bound for G of Section 9.4 | `G_le` (2(π⁻+10⁻¹⁴)-5A⁻), `b1`, `b3`, `Qu_le'` (F), `OuterSq.score_ge` | proved |
| 3691 | display Q_u, V = -N31/2 | `Qu` | definition; bound `Qu_le'` (F) |
| 3695 | S_i = D_i+E_i+1_{i=2}L2u, j = 3-i | `Si`, `W p u (1-i)` | definition |
| 3697 | display: increment on axis i | `ff`, `increment` | proved |
| 3699 | weighted rows L, E, U, V'; l = [U]+, v = max(V', l/6) | `wt`, `ll`, `vv`, `row` | definition |
| 3701 | display X_{i0}, X_{i1}, X_{i2}, with .36, .8, .2, .16, 1.2 | `X` | definition |
| 3705 | their binomial mean bounds the increment below | `X_mean_le'` (F) | proved |
| 3705 | the tangent at .6 exceeds the cubic by (x-.6)²(...) ≥ 0 | `cub_deriv`, `tangent_exceeds`, `tangent_nonneg` | proved |
| 3705 | the deductions cover the tangent at both ends | `deductions_cover` | proved |
| 3707 | display M_{pq}; M_{pq} = 0 if pq = 0 | `BB`, `Mm` | definition |
| 3711 | B is separately affine in the gaps | `B_affine` | proved |
| 3711 | count of mean 2x: means of p/2, p(p-1)/2 are x, x² | `count_means`, and for the entries `M_mean` | proved |
| 3707, 3721 | Section 12 bounds the mixed increment | `mixed_bound'` (F) | proved |
| 3715 | Z_{pq}(u) = Q_u+X_{1p}+X_{2q}+M_{pq} | `Z`, `Z_mean` | definition, mean proved |
| 3717 | display e_{pq} (.014, .002, .006) and 1000 d_i (80, -20, 2, 24, 72, -50) | `epq`, `dd` | definition |
| 3721 | its mean bounds the normalized chord error at the origin plus those on the two axes | `chordJ`, `epq_mean`, `cost_bounds_full` (F) | proved |
| 3721 | the score dominates the mean of (1-λ)a+λb-λ(1-λ)e | `score_dominates'` (F), for the score (9.3) of each ordered face | proved |
| 3725 | endpoint bounds positive throughout | `endpoint_pos` (all nine positions, all orders) | proved |
| 3725 | 33·9 positions | `orders_33` | proved |
| 3725 | the only negative J: order CBA at 01, 22 | `J_negative_iff` | proved |
| 3727 | (1060,390,-295), (5909,1496,-2806), rounded down | `CBA_triples` | proved |
| 3729 | both pass J+2min(a,b) ≥ 0 | `CBA_pass`, `CBA_pass_rounded` | proved |
| 3729 | for the other positions J alone is positive | `J_positive` | proved |
| 3729 | the minima appear in Section 9.7 | `minima` (columns a, b, J, seven rows) | proved |
| 3731, 3735 | display: shared bound for the four positions pq > 0; maximum of e_{pq} | `Zg`, `eg`, `grouped_le` | proved |
| 3735 | e_{pq} is affine in the counts | `epq_affine` | proved |
| 3735 | positive bounds on a, b, J in 27 orders | `grouped_pos` | proved |
| 3735 | only BCA, BEA, BDB and interchanges are used separately | `grouped_fails` (exactly these six fail the shared test) | proved |
| 3681, 3731 | "There is an especially simple sufficient test", "To shorten the substitution" | | not a mathematical claim |

Remarks
- The numbers of the faces enter as rationals (`nums`); `OuterSq.match_par` proves they are those of the score (9.3).
- The older files use G ≤ .128388220476. Here the bound 2(π⁻+10⁻¹⁴)-5A⁻ = .12838822047575 of Section 9.4 is used as the text says. All printed numbers are the same.
- The comparisons are rational substitutions evaluated by the kernel (`decide +kernel`), as in the text.
- `PrintedFinal.lean` needs the builds of `Ch13`, `MixedSquare`, `Trig`. No file imports the two new files: the build must name them.
