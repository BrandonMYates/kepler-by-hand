# Section 3, first half: up to and including the verification of (S7a) (TeX lines 939 to 1104)
**No printed number fails. Nothing is missing.** Names without a prefix are in `KeplerHand.Ch3Printed` (file `Ch3Printed/First.lean`, not
imported by the main proof). `S.` means `KeplerHand.Supported.`, `S7a.` means `KeplerHand.Supported.S7a.` Three standard axioms.
The second half is in Sec03b.md.

| Printed | Lean |
|---|---|
| supported set; Z(S); Lemma, both alternatives | `IsSupported`; `Zsum`; `newS` |
| h > .63, dots ≤ .63 | `IsHullTri.height`, `adm_of_face`; `contactSmall` |
| table of W and p; C on LL, HL; K, C, D_e on HH | `S.Wt`, `S.pr3`; `S.Cf`; `S.Tf` |
| the two transfers sum to ≤ 0 | `transfer_pair`, `transfer_sum_nonpos` |
| (S1); summation display | `S.S1` (proved `s1`); `supp_sum`, `supp_final` |
| prices increase with degree; 4.98, 4.752 on both sides | `price_increasing`; `newS_first`, `newS_second` |
| LLL, LLH from (2.4); increase > .69 slope; α-A > -.69 | `easyCases`; `price_slope` |
| sin² chain, 1.316(.37)/1.315² > sin² .55 | `sine_chain` |
| cos bound decreasing in xy; .63/√(1-.63²) < cos .55 | `cosine_bound`; conclusion `angLower`, `suppAngle` |
| T; .452 < T ≤ .4522+1.072y < .592; T < .5+y-1.5y² ≤ c | `Thh`, `Thh_chord`, `hh_switch`; `hh_contact` |
| (.63-.25)/.75, angles > 1 | `cos_box`, `box_number`, `ang_gt_one` |
| -.493Σu; δ ≤ ρu+.8u² | `sum_delta_ge`; `three_ang_le` |
| components A_j, A_k; the display for cos α_i; attained | `components`, `component_cos`, `three_cos_ge`; `maxAng_attained` |
| derivative (1+u)m(u) ≤ (1+u)(ρ+.88u) ≤ ρ+1.6u | `hasDerivAt_maxAng`, `deriv_le` |
| .218; .943; .798; slope cost | `quad_max`; `const_L`, `const_H`; `three_aux`, `threeContacts` |
| t, S, β; Y_m, J_m | `circT`, `circS`, `circB`; `curvJ` (p J_m), `Ch2Printed.J_second` |
| φ < .984, abs(θ) ≤ φ | `phi`, `phi_bounds`, `abs_theta_le` |
| t_i ≤ t_j+t_k-1 ≤ .26; h ≤ √.63 < .795; s < .3973; y > .5867+s | `nonpositive_angle`; `Hex.circ_neg`, `Hex.circ_pair` (Ch8A/CircleFacts) |
| .922, .714, .70, 1-.37/p < .387, p ≤ .6031, h < .70 | `angle_numbers`, `p_bound` |
| HH and HL branches, r ≤ .086, 2.12 < λ < 2.312 | `HH_branch`, `HL_branch` |
| no switch at a nonpositive angle | `S.quarter`, `S.lam_facts` |
| J₀ = h sin 2θ/S²; transfer curvature 1.18, 1.30 | `S.curvJ0`; `transfer_curvature` |
| (S7a): c, b; k, S_* | `S.s7a_lower`, `S.s7a_upper`; `S7a_k` |
| other HH branch: S ≤ .815, R < .944 | `other_HH_branch`, `R_values` |
| HHH: display with tan φ; θ_k ≤ 0 | `HHH_display`; `S.pairHHH` (for .295 to .325) |
| sin 2y ≥ sin 2φ ≥ √(1-S_*²), sin 2s; four comparisons | `sine_partner`; `four_comparisons` |
| LHH: .922, -.387, R > .42, h < .869 | `S.qual_HH`, `S.h_lt`, `R_values` |
| table of losses and gains, .527, .725, .532, .847 | `LHH_table`, `R_values`, `S.sin_small`; used as `S.qual_HH`, `S.qual_HL` |
| abs(J₀(-s)) ≤ 4 sin 2s; J₀(y) ≥ .63(.922)/.815² | `J0_bounds` |
| .161, .375, .40, 1.09 | `third_tests` |
| two contacts | `S.twoContactsSuffice` |
| sin s ≤ .63-.37/a; k_actual²; maximum at 2.925/4.075 | `k_actual`; `S.gk_deriv`, `S.gk_max` |
| f = X^{-7/4}(2-Lη), V, η, bounds for η | `f_formula`; integral and tangent, chord: `S7a.eta_eq`, `eta_lower`, `eta_upper` |
| N₁, N₂ concave in a; their forms | `S7a.N1_concave`, `N2_concave`, `N1_form`, `N2_form` |
| 1+1.75az ≤ X^{7/4} ≤ Q; remainder at 1.064 below -.063; Q convex | `S7a.pow_tangent`, `pow_upper`, `quadRem_mono`, `quadRem_zero`, `quadRem_end`, `Qup_convex` |
| a = 0 | `S7a.N1_zero`, `N2_zero` |
| P₁, P₂; the six rows of coefficients within .001 | `S7a.polyP1`, `polyP2`, `P1_eq`, `P2_eq`; the six `S7a.table_*` |
| nonnegative; 1.31, 2.49, .62 | the six `S7a.P1_nonneg_*`, `P2_nonneg_*` |
| (21/16)(1.228)^{-1/4} > 1.2; Q₋; .228 | `taylor_numbers`, `S7a.pow_lower` |
| ∂_a N₂ formula ≤ 1.75z | `S7a.N2_deriv`, `N2_deriv_le` |
| the cubics; .006, .002, .025, .021 | `S7a.cubic_1` to `cubic_4` |
