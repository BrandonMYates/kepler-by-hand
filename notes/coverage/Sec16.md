# Section 16, "One diagonal across the strip" (TeX lines 3737 to 3847)
Checked line by line against the statements of the Lean theorems. Names without a prefix are in `KeplerHand/Strip/Printed.lean`
(namespace `KeplerHand.StripPrinted`); `Strip.` means `KeplerHand.Strip` in the files of `Strip/`; status is **proved** unless said otherwise.
**No statement or number of the section is false as printed.** Nothing is left open.

| Line | Printed | Lean |
|---|---|---|
| 3738 | "one gap at most k and the other larger"; the motion "works all the way across" | `Str` (range), `decrease_together`; the contract is `Ch9.StripMotion`, proved as `Strip.stripMotion` |
| 3740 | t = .5-x, v = .5-y, T = (1+u)/2, k ≤ x ≤ .707, 0 ≤ y ≤ k, 0 ≤ u ≤ .26 | `Str`, `Dots`, `Str.dots` |
| 3740 | k = 5/54, K = .5-k, c = 1-K, d = x-y = v-t | `constants` |
| 3740 | the lift at either of the first two positions | `Rd` with `l`, both parts of `Strip.stripMotion` |
| 3740 | F² = 1+2tvT-t²-v²-T² exceeds .179, by separate concavity and the corners | `F2_gt` (through `gramBox`), least corner .179841: `F2_corner` |
| 3740 | γ₃ = 0 | `gamma3` |
| 3744 | P, Q of Section 11; ∂α₁ = P, ∂α₂ = Q, ∂α₃ = -vP-tQ | `Pp`, `Qq`, `dal` |
| 3747 | p = .71-.94x+(.26-u)/2 ≤ P ≤ 1.2 (16.1) | `eq16_1P` |
| 3748 | q = .664-.276x+(.531-.75x)(.26-u) ≤ Q ≤ 1.2 (16.1) | `eq16_1Q` |
| 3744 | p, q affine in x at fixed u | `pq_affine` |
| 3751 | derivative identities; both speeds decrease in T | `Strip.sp_T`, `Strip.sp_t`; `speeds_decrease` |
| 3751 | at T = .5, F² > .353 by the corners | `F2_half`, exactly as printed for x ≤ .707 |
| 3751 | numerators at most .5, .5625, giving 1.2 | `numerators_half`, `denominators`, `upper_arith` |
| 3753 | F² ≤ a(2-a)(1-K²); F³ ≤ a | `F2_le`; `F3_le_a` |
| 3755 | a(2-a)³(1-K²)³ < 1, largest at a = .5 | `a_lt_one`, `a_largest` |
| 3755 | for Q take v = K since t+v > 0 | `Q_v` |
| 3755 | -Q_T ≥ 1-Ks/.37 ≥ 2(.531-.75x) at v = K | `Q_T` |
| 3755, 3760 | -P_T ≥ 1 for t ≥ 0, and throughout | `P_T` |
| 3757 | F² ≤ B = a(2-a)-K²+.01-(K+.2)z, by z² ≥ .2z-.01 | `Bz`, `F2_le_B` |
| 3758 | F³ ≤ B^{3/2} ≤ B-.128 ≤ a-.707z | `F3_chain`; the numerator a+dt ≥ a-.707z is `num_z` |
| 3760 | convexity at .32 ≤ B ≤ .595; a²-a ≥ -.25; z ≤ .207 | `B_range`, `B_pow` (by convexity), `F3_chain` |
| 3762 | tangent 1/F ≥ (D+(v-K)(K-Tt))/D^{3/2} | `tangent_v`; that it is the tangent: `tangent_v_is` |
| 3762 | after clearing denominators the difference is concave in v | `cleared_concave` |
| 3762 | a-dv concave decreasing; multiplier positive increasing; p√D < 1 | `concave_reasons` (five parts) |
| 3765 to 3767 | the three checks | `check1`, `check2`, `check3` |
| 3770 | degrees 4, 8, 8; least coefficients 7251, 2, 728 millionths on 0 ≤ s ≤ .615 | `dif_eq`, `bernstein_least` (bounds and exact floors) |
| 3770 | replace s^j in entry i of degree n by .615^j C(i,j)/C(n,j) | `entry`, `entry_rule` (these are the Bernstein coefficients) |
| 3770 | this proves (16.1) | `lower63`, `eq16_1P`, `eq16_1Q` |
| 3774 | ∂γᵢ ≤ χᵢ ∂αᵢ, χᵢ ∈ {0,1}; the rows cover the possibilities and give Y ≤ y | `clip_table` (where γ₁, γ₂ have derivatives along the diagonal) |
| 3778 | row 1 1: (s+.137u)/.408 | `IsRow`, `row1_Y` |
| 3779 | row 0 1: .63x-.074 | `IsRow`, `row2_Y` |
| 3780 | row 0 0: 0 | `IsRow`, `clip_table` |
| 3785 | t ≥ Tv+(17/81)√((1-T²)(1-v²)) ≥ K+.137u-.408y, by separate concavity and corners | `row1_chain`; concavity and corners in `Strip.row1_aux` |
| 3788 | cos(A_*+G) = 17/81 | `cos_AG` |
| 3788 | otherwise γ₁ is constant; in the last case both χ vanish | `clip_const` |
| 3788 | α₂ ≥ A_* gives v ≤ Tt+√((1-T²)(1-t²))/3 | `row2_start` |
| 3788 | for t ≤ .24 the right side ≤ √((1+8(.24)²)/9) < K, Cauchy; so t > .24 | `row2_cauchy`, `row2_t` |
| 3788 | for t > .24 the right side ≤ .63t+.259 | `row2_right` |
| 3788 | √(1-T²)/3 ≤ .259+.271(.63-T); √(1-t²) ≤ 1-t²/2; .259(.24)²/2 > .031(.13) | `row2_tools` |
| 3792 | only side 1 can have an angular edge term | `edge_only_side1` |
| 3792 to 3795 | its derivative is -A₁s times the printed factor | `facP`, `edge_derivative` (x > k) |
| 3797 | the factor increases with y; sign of C(2b-a+d)+(a-d)s/b | `edge_increases` |
| 3797 | C > 1; 2bC > (d-a)s/b; d-a < .34; s/b < 1.23 | `edge_consts`, `edge_increases` |
| 3797 to 3800 | at y = k the factor is (a-s)/√a V(s); formula of V | `factor_at_k`, `V_def` |
| 3802 | L is the upper tangent in a at .37; printed formula of L | `L_def`, `L_upper`, `L_tangent` |
| 3802 | L has positive intercept, negative slope | `L_affine` |
| 3802 | V ∝ 4(c+s)^{-1/2}+c(c+s)^{-3/2}-(c+s)^{1/2}/c | `Vx`, `V_expand` |
| 3802 | V'' ≥ 0, (sV)'' ≤ 0; s < 4c | `V_second`, `s_lt` (see note 1) |
| 3802 | LV is convex in s | `LV_convex` |
| 3802 | B by interpolation in u, then between consecutive columns | `Bint`, `factor_le_B` |
| 3806, 3807 | 1707, 817, -121; 1452, 528, -412 thousandths, rounded up by squaring | `edge_table` (all six are exact ceilings) |
| 3813 | U, V, lᵢ; yP ≥ yp ≥ Yp | `UU`, `VV`, `l1`, `l2`; `yP_chain` |
| 3816 to 3819 | the lower bound for ∂R | `low`, `dR_ge` (score of formula (9.3), either lift, for a row of the table) |
| 3822 | Y nondecreasing, p, q nonincreasing in u; the bound is concave in u | `mono_in_u`, `low_concave` |
| 3822 | at u = 0, .26 each choice is a quadratic in s on either interval | `low_eq`, `quadratic` |
| 3822 | smaller multiple by the sign of U, V; rows checked on the full intervals | `low_eq`; `low_nonneg` holds for every row on the whole strip |
| 3824 | left, mixed and right coefficients | `mixed_def`, `quadratic` |
| 3824 | minimum over three rows, two choices, two ends | `tests_length` (12), `col_min`, `Strip.col_le` |
| 3824 | the central endpoint is shared, five numbers per order | `five_numbers` |
| 3824 | 33 orders; for 30 every entry is at least .0178 | `thirty_of_33`, `Strip.ordinary`; .0178 is attained to four places: `least_178` |
| 3828 to 3830 | BCA 159 -114 208 -539 2267; DBB 1959 -158 320 -420 3721; EBA 43 -2 469 -7 2657 | `table3` (exact floors, all fifteen) |
| 3833 | each negative entry squared is less than the product of its neighbors | `neg_sq_lt` |
| 3833 | the two-draw test gives ∂R ≥ 0 | `low_nonneg`, `dR_nonneg` (the test on coefficients is `Strip.quad_nn`) |
| 3833 | the score is continuous and piecewise smooth | `score_continuous`, `score_smooth`, `exceptional_finite` |
| 3833 | both gaps can be decreased together to y = 0 or x = k | `decrease_together` |
| 3833 | at x = k continue by Section 11 | `final_gap` (see note 2) |
| 3837 | the final gap is x-y | `final_gap` |
| 3837 | only here is h ≥ .63 used | `gap_final` is the only theorem of the section with the hypothesis `HeightGe .63` |
| 3837 | r = u/2, b = (1+r-y)/2; the mean of directions 2, 3 has dot b with direction 1 and h with the normal | `projection` (with vectors) |
| 3839 | (1.5-x)/2 ≥ b²+h²(1-b)²/(1-h²), by projection onto their span | `projection` (with vectors, in any inner product space) |
| 3841 | use h ≥ .63 | `height_mono`; from the condition on the dots: `projection_dots` |
| 3843, 3844 | the chain .7062-y-(.2062+r-y)²/1.2062, .7062-(.2062+r)²/1.2062, k+.6(1-r) | `gap_chain` (all three inequalities), `gap_final`, `Strip.stripGap` |
| 3846 | the middle expression decreases in y | `middle_decreases` |
| 3846 | the last test is tightest at r = .13 | `tightest` |

Notes
1. "To see the latter two signs ... use s < 4c." With the printed expansion both signs hold for every s > -c, term by term, so s < 4c is
   not needed for them. `s_lt` proves s < 4c, and that it makes V positive (which replacing (a-s)/√a by L uses). Wording only.
2. `final_gap` takes the statement of Section 11 (`Ch9.InnerSquareMotion`) as a hypothesis. It is proved in `InnerSquare.lean`.
3. The main proof (`Strip/SpeedBound.lean`) uses .352 because it lets x reach .7076. For the printed range x ≤ .707 the corners give .353651, so the
   text's .353 is right.
4. The tests on `five`, `Strip.special`, `Strip.ordinary` and the Bernstein entries are exact rational arithmetic in the kernel (`decide +kernel`).
5. Differentiability in `dR_ge` and `edge_derivative` is stated at interior points of the strip; the motion itself is proved on the closed strip.
