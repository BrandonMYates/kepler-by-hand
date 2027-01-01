# Section 17.3 "The chord and the other ray" (TeX lines 3942 to 3994)
Lean namespaces: `Ch17.` = KeplerHand/Ch17/{Sec3,Est3,ChordRayA,Calc}.lean, `PA.` = KeplerHand/Ch17/PrintedA.lean.
`Dom l X Y`: 0 <= λ <= .6, X, Y in [.5,.63]. `PA.Reg X Y`: "the two regions" (Y <= X, or X = .5). No printed number fails.

| Line | Printed item | Lean | Status |
|---|---|---|---|
| 3944 | square [.5,.63]^2, X fixed | Ch17.Dom | proved |
| 3946 | H = Z'/Z = ((1-X²)Y+(λ-X)(t-XY))/D | Ch17.Hf, nH, Zf, Zf_dY | proved |
| 3947 | β = (1-2λX+λ²)/D; H' = 2H²+β | Ch17.be, Hf_dY | proved |
| 3949 | max{.63(K-.25), .1(.63²+.193)} < .1 | PA.max_lt_tenth (used through PA.num_first, num_second) | new |
| 3949 | numerator of H > .30155-.1 | PA.num_gt | new form of Ch17.nH_gt |
| 3949 | D decreases in either variable | PA.Dd_strict (strict), Ch17.Dd_antiX, Dd_antiY | new |
| 3949 | D <= .75²; H > .35 | Ch17.Dd_le; H_gt | proved |
| 3949 | at X=Y=.63: D = p(2-p-2(.63)²) | PA.corner_D_eq | new |
| 3949 | > .175 by checking λ = 0, .6 | Ch17.Dd_corner, Dd_gt; PA.corner_D_check | new (check) |
| 3949 | Z < 2.4 everywhere | PA.Z_lt_strict | new |
| 3949 | for Y <= X increase Y to X | Ch17.H_mono | proved |
| 3949 | on the diagonal H increases, factorization of D | PA.H_diag_eq, H_diag_mono | new |
| 3951 | value at the last corner | PA.H_corner_eq | new |
| 3954 | it increases in λ | Ch17.Hc_mono | proved |
| 3954 | H < 2.24; H < 1.35 for λ <= .25 | Ch17.H_lt; H_lt' | proved |
| 3954 | X = .5: D > .267, H < 1.65; D > .436, H < 1.16 for λ <= .25 | Ch17.line_D, line_H, line_D', line_H' | proved |
| 3954 | concavity in λ of D and h_*D+D'/2, h_* = 1.65, 1.16, at Y = .63 | PA.line_concave, line_ends (D' = -2 nH: Ch17.Dd_dY) | new |
| 3956 | Z⁻¹(α₁',α₂',α₃') = (S,N,-C-J), S = A+B, N = -A+B+C-J | Ch17.al1_dY, al2_dY, al3_dY, Sf, Nf | proved |
| 3961 | A, B, C, J | Ch17.Af, Bf, Cf, Jf | definitions |
| 3968 | α₂'', α₃'' < 0 on the two regions | PA.second_signs | new form of Ch17.al2_2, al3_2 |
| 3968 | α₂''', α₃''' < 0 on X = .5 | PA.third_signs | new form of Ch17.line_al2_3, al3_3 |
| 3968 | C-J = λ(Y-Xt)/(1-t²) >= 0 | PA.CJ_eq | new |
| 3968 | λ/(1+t)-λ/p < .25 | Ch17.ratio_lt | proved |
| 3968 | (Z(C+J))' > 0 | PA.ZCJ_deriv_pos | new |
| 3968 | (ZU)'' = ZU(2u²+2Hu+3H²+β) > 0, U = C, J | PA.ZC_second, ZJ_second | new |
| 3970 | C <= .5 for Y <= X | Ch17.C_le_half | proved |
| 3970 | X = .5: C <= (c+λ)/(2(c+.87λ)) < .54 | PA.line_C_chain | new |
| 3970 | J/(1+t) <= 1/(2(1+K)) by 1+t >= 1+K-λ | Ch17.J_ratio, t_lo | proved |
| 3972 | N' formula and bound -.355-.088λ+.54λ/(.592+.74λ) < 0 | PA.N1_chain, N1_constants | new |
| 3976 | A/(1-Y) >= 2(.5-K)+λ; B/(1+Y) >= .17-.556λ | Ch17.A_ov; B_ov | proved |
| 3978 | N_X formula | Ch17.N_dX | proved |
| 3980 | parenthesis negative, -.46/1.193+.356 < 0 | PA.paren_neg | new |
| 3980 | N_X <= 0 for λ <= .5, <= .134 otherwise | PA.N_X_bounds | new |
| 3980 | N at X=Y=.5, decreases, negative at .25, < -.18 at .5 | Ch17.N_base_eq, N_base_anti, N_base_vals | proved |
| 3980 | N > 0 requires λ < .25, N <= .21-.90λ | PA.N_pos_facts (from Ch17.N_facts) | new form |
| 3980 | N' <= -.355+.83λ, H < 1.35, N'+HN < 0 | PA.N1_HN | new form |
| 3980 | X = .5, λ <= .25: N' <= -.386+.83λ | Ch17.line_N1 | proved |
| 3982 | combined estimate A/(1-Y)+B/(1+Y) | Ch17.line_comb | proved |
| 3985 | the sum increases in Y | PA.sum_mono (λ <= .25, the printed range) | new |
| 3985 | N'' <= ... < -.47 | Ch17.line_N2, N1_dY | proved |
| 3985 | 3HN+2N' <= 3(1.16)(.21)-.772 < -.041 for N > 0 | PA.line_3HN | new |
| 3985 | N''+H(3HN+2N')+βN < 0; -.47-.35(.041)+.21/.436 < 0; also for N <= 0 | PA.line_N_last | new |
| 3987 | S, S' maximal at X=Y=.63 | Ch17.S_le, S1_le | proved |
| 3987 | S increases in X; S' > 0 at X = .63 | PA.S_mono_X; Ch17.S1_pos_edge | new; proved |
| 3987 | S' increases in X by (1-λ)/(1-Y)² > (1+λ)/(1+Y)² | PA.S1_mono_X | new |
| 3987 | S'' > 0; S > 0; A >= .5-K+λ/2; B >= min(0,(.5+K-2.5λ)/3) | Ch17.S2_pos; S_pos; A_lo; B_lo | proved |
| 3987 | S² <= 1.2²D, S'+2.24S < 2.8 at the corner | Ch17.corner_S | proved |
| 3987 | at λ = 0, .6, concavity of the differences | PA.corner_S_check | new |
| 3987 | α₁' <= 1.2; .13²α₁''/2 <= .06 | PA.chord_al1 | new form |
| 3987 | α₂' <= 2.4(.21) < .51 | PA.chord_al2 | new |
| 3987 | C+J <= n = 1-λ/(2m) | Ch17.nn, CJ_le_n | proved |
| 3987 | -α₃' <= 1.75 | Ch17.al3_1_le with al3_dY | proved |
| 3987 | 1.75²D-n² > 0, endpoints and concavity | PA.corner_n_ends, corner_n_concave, corner_n_strict | new |
| 3987 | (n²)'' = 2(n'+n/m)²-2(n/m)² >= -2(.8)²; n/m <= 9/(8(1+K)) | PA.nn_d, nn1_d, nn_sq_second; Ch17.nm_le | new; proved |
| 3987 | ∂_b²F(s-b,b) <= 2M, choices 0, 1, 2 | PA.chord_second; with the chord: Ch17.chordF | new; proved |
| 3987 | .26(.13)(.51) < .02; .26(.06) = .0156; .0156+.26(.13)(1.2) < .06; .26(.13)(1.75) < .06 | PA.choice_numbers | new |
| 3989 | ray A: X, Y and angles 2, 3 interchanged | Ch17.lineD1, lineD2, lineD3 | proved |
| 3989 | S < .41, S' < 1.57, S'' < 8.04 | Ch17.line_S, line_S1, line_S2 | proved |
| 3989 | convexity in Y, affinity in λ | PA.line_S_shape | new |
| 3989 | A < .531; -.198 < B < .303 | Ch17.line_A; line_B | proved |
| 3991 | α₁'' = Z(S'+HS) < 4.4; α₁''' = Z(...) < 36 | PA.line_al1_derivs | new form of Ch17.line_al1 |
| 3994 | the other angles: nonpositive second and third derivatives | PA.second_signs, third_signs | new form |
| 3994 | E_A from (17.1) in derivative form | Ch17.er_rolle, er_const, rayA1, rayA1v, rayA_F | proved |
| 3994 | .13³(36)/6 < .015; .26(.13³(36)+3(.13)²(4.4))/6 < .015 | PA.EA_numbers | new |
