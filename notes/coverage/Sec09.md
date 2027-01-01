# Section 9, TeX lines 2539-3349

`Dir/File/name` gives the file in `KeplerHand/`; other names are unique in the folder. Result: every printed number holds as printed, and nothing is missing.
Tables said to be "rounded down" are proved to be the exact values rounded down, not only lower bounds, except columns a, b, J of 9.7, where the text itself says so.
Figure 1 of the graph (`fig:split`) is `splitFaces`; Figure 2 (`fig:gaps`) is schematic and only its lines k = 5/54, .707 are numbers.
Left out: the remarks on margins and method ("the hardest case", "Which part needs a calculation").
Axioms of the Printed files: propext, Classical.choice, Quot.sound.

| TeX line | Printed | Lean | Status |
|---|---|---|---|

**Theorem 9.1 and the opening**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2540 | excess two at 13 vertices only for the split icosahedron | `excessTwoIso_of_ring` | proved |
| 2542 | the theorem: sum of lifts greater than .26 | `ExcessTwoImpossible` (statement), `main_excessTwo` | proved |
| 2545 | a point may be added at radius 1.26, total at most .52 | `Ch9A/PrintedMore/add_point`, `Ch9A/PrintedMore/add_point_sum`; `NeighborBound` | proved |

**9.1 The graph**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2549 | two vertices of degree six, opposite in the link of the degree-four vertex; cyclic order X, C1, B1, E1, B2, C2; pentagon A2, B3, D1, D2, B4; last vertex E2 | `excessTwoIso_of_ring`, `outer`, `fan`, `merger`, `last`, `starFaces` | proved |
| 2557 | (9.1) the face counts 4,4,4,2,4,2,2 | `faceCounts` | proved |
| 2560 | vertex counts 2,4,2,2,2,1; same incidences for the same letter | `vertexCounts`, `sameIncidences` | proved |
| 2560 | every edge of the 22 triangles lies in two | `opp_opp`, `opp_fst`, `opp_snd`, `opp_ne` | proved |

**9.2 The score**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2564 | D, M², r_i | `gramD`, `gramM2`, `rdot` | definition |
| 2566 | ρ² = D/M² = h²/(1-h²) > .658, t_i > -.2062 | `height63`, `Ch9Short/Printed/box_det` | proved |
| 2568 | b_i = arctan(r_i/√D) | `sgnArctan` | proved |
| 2570 | opposite b have nonnegative sum | `edge_sum` | proved |
| 2572 | (9.2), all three inequalities, .63 | `contact_factor`, `Ch9A/PrintedMore/contact_chain` | proved |
| 2576 | (3+s)/(1+s/2)² decreases, value at .26 above 2.5 | `Ch9A/PrintedMore/factor_anti`, `Ch9A/PrintedMore/factor_gt` | proved |
| 2576 | A_*, G, δ_i, γ_i | `Astar`, `Ggap`, `del` | definition |
| 2580 | k, K = 11/27, z, y | `edgeT` | definition |
| 2584 | F_i and the transfers J_i with six signed coefficients | `edgeT`, `trans`, `edge` | definition |
| 2590 | signs of the weights; g = 0 outside degree five | `Ch9A/PrintedMore/weight_signs` | proved |
| 2592 | (9.3) the score; nonnegative on each face | `score`, `scoreWith`; sign: `longScore_full`, `shortScore_proved`, `innerSquareMotion` and the parts of 9.6 to 9.9 | proved |
| 2596 | affine in the three lifts | `score_affine` | proved |

**9.3 Rational data**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2604 | the weights table, 24 entries | `vert` | definition |
| 2615 | c_T, the prices (28 entries) | `cT`, `price₀`, `price` | definition |
| 2615 | λ₁, λ₂, λ₃ (21 entries) | `Ch9A/PrintedMore/lamT`, `Ch9A/PrintedMore/lam_test` | proved |
| 2629 | the edge table, 77 entries | `edge₀`, `edge` | definition |
| 2642 | signs; the example ACX: D, E positive, -3500, 16532 | `Ch9A/PrintedMore/edge_example`; `co_D`, `co_E`, `co_H`, `co_L`, `co_N` | proved |
| 2642 | CX has no edge term and no transfer | `Ch9A/PrintedMore/edge_example` | proved |

**9.4 Summing the scores**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2646 | cancellation | `summation` | proved |
| 2648 | r_i/M = √((1+t)/(1-t)) sin b_i, D + r_i² = 2(1+t_i)(1-t_j)(1-t_k) | `rDivM`, `gramD_add_rdot_sq` | proved |
| 2650 | opposite r_i/M have nonnegative sum | `rDivMPair` | proved |
| 2652 | Σγ_i ≥ G; Σδ_i = -Y_d | `sum_gamma`, `vert_sum` | proved |
| 2654 | (9.4) and M_v | `summation`, `vert_sum`, `edge_sum` | proved |
| 2658 | left side at least 989304898, the six bounds for M_v, .00096673 | `left4_ge`, `Mv_le`, `excess` | proved |
| 2669 | A_*, π, √2 to 10⁻¹⁴ | `Numerics/Paper/astar`, `Numerics/Paper/pi`, `Numerics/Paper/sqrtTwo` | proved |
| 2669 | cosine through degree 20 and 22, Machin with 12, 13 and 4, 5 terms | `Numerics/Paper/machin`, `Numerics/Paper/pi`, `Numerics/Paper/astar` | proved |
| 2673 | h = (1-3cos α)/4 ∈ [-.5, 1] | `Ch9A/PrintedMore/h_range` | proved |
| 2676 | (α-A_*)/√2 ≥ R(h) | `angleRatio`, `Rrat` | proved |
| 2678 | contact of order three; F' = [(1-h)(1+2h)]^{-1/2}; R' > 0 | `Ch9A/PrintedMore/agree_three`, `Ch9A/PrintedMore/F_eq`, `Ch9A/PrintedMore/F_deriv`, `Ch9A/PrintedMore/R1`, `Ch9A/PrintedMore/R1_pos`, `Rrat_deriv` | proved |
| 2681 | the displayed identity, 87362, 15884, 4667/2, -2 | `Ch9A/PrintedMore/ratio_identity` | proved |
| 2683 | one zero between -.5 and 0; F - R at -.5 with R = -5/4 | `Ch9A/PrintedMore/paren_sign`, `Ch9A/PrintedMore/R_left_end`, `ratio_sign` | proved |
| 2687 | A_* ± δ/m ∈ [0,π] | `shift_mem` | proved |
| 2689 | the two bounds for δ/√2 | `angleHalving`, `delta_enclosure` | proved |
| 2693 | the width and its two bounds | `width_eq`, `width_le`, `width_chain` | proved |
| 2696 | denominator positive; 6534X²-6567X+1672 > 0 | `den_pos`, `disc_pos`, `first_ineq_iff` | proved |
| 2698 | start from cot α | `start_cot` | proved |
| 2700 | the halving step | `abs_delta_lt_two`, `delta_enclosure` | proved |
| 2700 | width below 5.1·10⁻⁷ at m = 2⁸, |δ| < 2 | `width_256`, `abs_delta_lt_two` | proved |
| 2710 | the lemma and (D), finite family, n variables | `Ch9A/PrintedMore/Kent`, `Ch9A/PrintedMore/Kent_symm`, `Ch9A/PrintedMore/prob`, `Ch9A/PrintedMore/two_draws`, `twoDraw` | proved |
| 2736 | E = 0 and 2M = second derivative | `Ch9A/PrintedMore/quad_segment`, `Ch9A/PrintedMore/quad_segment_M`, `Ch9A/PrintedMore/quad_ray` | proved |

**9.5 Prices and lift reductions**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2740 | α_i > .55, δ_i > -.681, D ≥ 1.316 Π(1-t_i) | `AngLower`, `Ch9A/PrintedMore/del_lower` | proved |
| 2744 | π_i bounds the lift coefficient; -.13 ≤ z ≤ .7062 | `priceTable`, `Ch9A/PrintedMore/z_range` | proved |
| 2750 | the table, 35 entries, rounded down | `table_pi`, `table_tests` | proved |
| 2762 | no short side: lifts zero | `liftMono` | proved |
| 2762 | one short side: full lift 2T-1 at either end | `liftOne` | proved |
| 2771 | (9.5) the three lift triples | `liftTwo` | proved |
| 2773 | S ≤ x + (1-ηx)y, η ≤ 3, the factor is positive | `Ch9A/PrintedMore/eta`, `Ch9A/PrintedMore/eta_le_three`, `Ch9A/PrintedMore/eta_factor_pos` | proved |
| 2775 | the chain to 1.26/3.26 < 1/2.58 | `Ch9A/PrintedMore/eta_chain` | proved |
| 2778 | y ≥ [S-x]₊(1+2.58x); concave pieces, endpoints | `Ch9A/PrintedMore/lift_lower`, `second_lift`, `liftTwo` | proved |

**9.6 All three dots at most one half**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2782 | at most 6 for the 18 choices | `Ch9A/PrintedMore/size6`, `Ch9A/PrintedMore/minTable6`, `Ch9A/PrintedMore/count18`, `Ch9A/PrintedMore/lam_test` | proved |
| 2786 | the table, 42 entries, rounded down | `Ch9A/PrintedMore/tab6`, `Ch9A/PrintedMore/minTable6`, `Ch9A/PrintedMore/tab6_faces` | proved |
| 2795 | every triple above 90 | `Ch9A/PrintedMore/minTable6` | proved |
| 2795 | the motion ends with a dot .5, keeps h ≥ .63, score does not increase | `shortFaces`, `ThreeRows/PrintedMotion/motion_antitone` | proved |

**9.7 Two varying dots**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2801 | the coordinates x, y, u | `sqDots`, `sqLift` | definition |
| 2832 | 33 orders; 18 comparisons after the symmetry | `card_orders`, `InnerSquare/Printed/comparisons`, `InnerSquare/Printed/bound_symm` | proved |
| 2836 | column I, exact minima rounded down | `inner_table`, `InnerSquare/Printed/column_exact'` | proved |
| 2836 | columns a, b, J as lower bounds | `row_ACX`, `row_ABC`, `row_ABE`, `row_BBC`, `row_BDE`, `row_BBD`, `row_DDE` | proved |
| 2846 | the strips; remaining gap x ≤ k + .6(1-u/2) | `stripMotion`, `stripGap` | proved |
| 2848 | f ≤ 1 on the boundary directly | `Ch9Long/Printed/f_range`, `long_vars` | proved |

**9.8 Three short sides**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 2856 | K > .63² | `Ch9Short/Printed/K_gt` | proved |
| 2858 | the lemma: concave under (N6) | `near_concave` | proved |
| 2867 | D = (1-X²)(1-Y²)-(t-XY)², D_t, η increasing | `Ch9Short/Printed/D_det`, `Ch9Short/Printed/eta_mono` | proved |
| 2869 | the identity at t = .5 | `Ch9Short/Printed/identity_half`, `Ch9Short/Printed/identity_nonneg` | proved |
| 2874 | (N7) | `Ch9Short/Printed/N7` | proved |
| 2879 | the derivatives of the three angles, their weighted sum | `Ch9Short/Printed/sum_deriv`, `Ch9Short/Printed/br` | proved |
| 2886 | the negative second derivative | `Ch9Short/Printed/sum_deriv2` | proved |
| 2891 | the brace is positive; the lower bound with 2.25, 1.5, 4, .5 | `Ch9Short/Printed/mid_brace`, `Ch9Short/Printed/lower_affine` | proved |
| 2896 | at η = 0: 49/51, 1.13/2.25 > .52(49/51) | `Ch9Short/Printed/at_zero` | proved |
| 2899 | the other endpoint, the quadratic | `Ch9Short/Printed/at_end`, `Ch9Short/Printed/quad_ratio` | proved |
| 2901 | minimum at an endpoint; .908, .527 | `Ch9Short/Printed/quad_end`, `Ch9Short/Printed/quad_013` | proved |
| 2913 | (N8) is a minorant | `Ch9Short/Printed/N8_minorant`, `Snum_deriv` | proved |
| 2915 | δ₁ ≥ 0 ≥ δ₂; X/(1+X) ≥ 1/3 | `del0_nonneg`, `del1_nonpos`, `Ch9Short/Printed/second_cos` | proved |
| 2919 | δ₃ ≤ 0 at K; the displayed quotient above 1/3 | `Ch9Short/Printed/third_cos`, `del2_nonpos`, `third_num` | proved |
| 2921 | δ₁ ≥ G at K, 17/81 = cos(A_*+G) | `Ch9Short/Printed/first_cos`, `Ggap_le_K` | proved |
| 2925 | application: P, b' ≥ ℓ, P+b' ≥ ℓ+b, c' ≤ W, both tests | `table_tests`, `scoreWith_near`, `nearScore`, `nearScore_of_atK` | proved |
| 2933 | on [K,.63]³: D ≥ 1+2(.63)³-3(.63)² > 1.316(1-K)(.5)², D/M² > .658 | `Ch9Short/Printed/box_det` | proved |
| 2939 | nodes O, D_i, S_ij | `masses` | definition |
| 2941 | [δ]₊ in place of γ | `Ch9Short/Printed/angular`, `Ch9Short/Printed/angular_min` | proved |
| 2945 | the mixture; reversals only | `split_share`, `corner_share`, `masses`, `score_ge_of_mass` | proved |
| 2954 | (S) | `angle_S` | proved |
| 2957 | a, b ≥ .6031, (a-b)² = (1+s)²w | `Ch9Short/Printed/ab_ge`, `Ch9Short/Printed/ab_sq` | proved |
| 2959 | the bound for √(ab); 1/4+(1+s)²/(8·.6031) ≤ c | `Ch9Short/Printed/root_identity`, `Ch9Short/Printed/root_lower`, `Ch9Short/Printed/c_ge`, `root_bound` | proved |
| 2964 | M, N; M > .79, N > -.14 | `Ch9Short/Printed/Ms`, `Ch9Short/Printed/Ns`, `Ch9Short/Printed/MN_bounds` | proved |
| 2968 | N/M decreasing and concave in w; R'' | `Ch9Short/Printed/NM_eq`, `Ch9Short/Printed/NM_anti`, `Ch9Short/Printed/R_second`, `mobius`, `Rrat_chain` | proved |
| 2972 | the cubic a₀+a₁x+a₂x²+a₃x³, a₃ < 0 | `Ch9Short/Printed/cleared`, `Ch9Short/Printed/cubic_coeffs`, `Ch9Short/Printed/cubic_lower` | proved |
| 2975 | 3x+s ≤ .52 and B | `Ch9Short/Printed/range_sum`, `Ch9Short/Printed/cubic_lower` | proved |
| 2979 | the table of lower bounds for 4a₀B-a₁² (12 entries) | `ends0`, `ends1` (the polynomial steps inside) | proved |
| 2983 | convex quartic, tangent at .15 | `row_two` | proved |
| 2987 | (S') | `LQ_ge`, `Ch9Short/Printed/yz_identity` | proved |
| 2996 | l_p, h_p, A', B' and their means | `meanA`, `meanB`, `dbl` | proved |
| 3006 | the angular part, increasing in both variables | `Ch9Short/Printed/angular`, `Ch9Short/Printed/angular_min`, `corner` | proved |
| 3010 | V, Z, C and J | `corner`, `mean_J` | proved |
| 3020 | the nine pairs, 54 entries | `pairTable` | proved |
| 3031 | 864, 2178, 12133 | `row5` | proved |
| 3035 | R_l, χ, the base rows 1, 3, 4 | `rows_nonneg`, `pair_rows` | proved |
| 3045 | five differences, polynomial parts and shifts | `poly_dif`, `Ch9Short/Printed/shifts_zero` | proved |
| 3056 | the table X, Y, U, V, 24 entries, rounded down in tenths | `diffTable` | proved |
| 3062 | 3 - 19.522 w_A | `X_A` | proved |
| 3072 | the minima by face, rounded down in hundredths | `minTable` | proved |
| 3075 | R₄ and R₉ symmetric in the first two letters | `Ch9Short/Printed/sym49`, `pairs_nonneg` | proved |
| 3081 | rows 1, 3, 4 in units of 10⁻⁷ (21 entries) | `minTable` | proved |
| 3088 | the closest entry, all numbers to 499325639/500000 | `closest` | proved |
| 3093 | (9.3) for three short sides | `shortScore_proved` | proved |

**9.9 One long side and the endpoint**

| TeX line | Printed | Lean | Status |
|---|---|---|---|
| 3099 | X, Y, v, d, g, t; 0 ≤ f ≤ 1 | `Ch9Long/Printed/long_vars`, `Ch9Long/Printed/f_range`, `lX`, `lY`, `LongRange` | proved |
| 3102 | signs of δ₁, δ₂, δ₃ on the interval | `dev_signs`, `long_G_gt`, `long_G_lt` | proved |
| 3104 | the stronger test at f = 0 | `longScoreAtK_full` | proved |
| 3110 | the three lift vectors | `Ch9Long/Printed/lifts` | proved |
| 3117 | η; only ACX with A first | `Ch9Long/Printed/eta_only` | proved |
| 3123 | U_*, S | `Ch9Long/Printed/U_star`, `entW` | proved |
| 3131 | M_n, E_A, E_B | `errM`, `errA`, `errB` | definition |
| 3139 | (9.6) | `twoRay`, `edgeRay`, `core` | proved |
| 3149 | the quotient is concave (integral form) | `taylor_int`, `chord_C` | proved |
| 3151 | (C), both lines; P and Q | `chord_C`, `C_lines`, `above_cubic`, `Ch9Long/Printed/P_Q` | proved |
| 3155 | exact up to degree three; affine prices drop | `Ch9Long/Printed/C_exact`, `Ch9Long/Printed/affine_drop` | proved |
| 3159 | the two inequalities in every order | `Ch9Long/Printed/weights`, `all_cond` | proved |
| 3166 | Table 1, 80 entries: lower bounds, and exact values rounded down | `low00` to `low43`, `Ch9Long/PrintedTable/high00` to `Ch9Long/PrintedTable/high43` | proved |
| 3196 | min(w₂,w₃) ≥ .14 S₀ | `Ch9Long/Printed/min_share` | proved |
| 3198 | (W) | `condW`, `condW_ten` | proved |
| 3204 | .36π at the six places | `Ch9Long/Printed/pi_vals`, `piN` | proved |
| 3207 | signs; t_O ≥ t | `tluv_signs`, `tluv_O` | proved |
| 3209 | (B) | `BB`, `fPQ_ge` | proved |
| 3211 | negative in all twelve calculations | `Ch9Long/Printed/twelve`, `BB_ge` | proved |
| 3215 | the table, 24 entries | `tableW`, `tableCAB` | proved |
| 3221 | CAB: .47, .53; loss .001 | `chord_CAB`, `CAB_ge`, `nrm_CAB`, `Ch9Long/Printed/small_loss` | proved |
| 3229 | l_j and q'_j, value 1 | `Ch9Long/Printed/l_q` | proved |
| 3236 | Γ_I and T_I | `Gam`, `TT` | definition |
| 3239 | x_I, y_I, q_I | `Ch9Long/Printed/xy_vals`, `Ch9Long/Printed/pi_vals` | proved |
| 3241 | d_I, C_IJ, t_I, Z_Ii | `dd`, `CC`, `tt`, `ZZ` | definition |
| 3249 | one formula for both penalties | `pre_le`, `pre_leK` | proved |
| 3255 | O, A, B, U, V, H | `least`, `least_le_pre` | proved |
| 3263 | P_* | `Pstar`, `extra_eq_Pstar` | proved |
| 3267 | the three sums for 2W + q'H₁r² | `least`, `least_le_pre` | proved |
| 3271 | 2C_AB-C_AA-C_BB = -q'H₁r²; the slopes at the other node | `Ch9Long/Printed/C_diff`, `Ch9Long/Printed/t_changes` | proved |
| 3275 | (9.7) | `total_nonneg`, `pre_le` | proved |
| 3281 | 1, .87, .74 and the means | `Ch9Long/Printed/slopes`, `Ch9Long/Printed/g_nodes` | proved |
| 3286 | (9.7) = (9.8), μ = 3/4; multipliers nonnegative | `seven_eq_eight`, `Ch9Long/Printed/multipliers` | proved |
| 3290 | the five normalized expressions and divisors | `nrm`, `Ch9Long/Printed/slopes` | proved |
| 3295 | shift .2 j E₁ | `Ch9Long/Printed/lam_j`, `col_ge` | proved |
| 3301 | a_*, d_*, h_*, (Φ) | `aS`, `dS`, `hS`, `Phi`, `transfer_S` | proved |
| 3309 | after division by f | `Ch9Long/Printed/reduced` | proved |
| 3315 | the identity for any h; the minimum | `Ch9Long/Printed/cube_id`, `Ch9Long/Printed/minimize` | proved |
| 3318 | h_* = y/(1-y) at the minimum | `Ch9Long/Printed/contact` | proved |
| 3325 | the groups; 21 of them | `groups`, `groups_count` | proved |
| 3335 | the final table, 18 rows, rounded to the last place | `prices_hard`, `prices_easy`, `prices_sharp`, `prices_E`, `rows_cover` | proved |
| 3348 | the window .000438 | `window_BB` | proved |
| 3348 | (9.3) on the long interval | `longScore_full`, `longScoreAtK_full` | proved |
