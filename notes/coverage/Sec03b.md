# Section 3, second half: from "An HL side free" to the end (TeX lines 1105 to 1273)
**No printed number fails. Nothing is missing.** Names are in `KeplerHand.Supported` unless marked `Ch3B.`; files `Ch3B/*.lean`.
The statements in `Ch3B/Printed2.lean`, `Printed3.lean`, `Printed4.lean` are as printed and are not imported by the main proof.
Axioms: propext, Classical.choice, Quot.sound.

## An HL side free
| Printed | Lean |
|---|---|
| t, X, Y, v = X+Y-1, d = Y-X, Z = α_i, b_i | `Xc`, `Yc`, `vv`, `ang t X Y`, `sgnAng t X Y`; hypotheses collected in `Two`, from `two_of_lifts` |
| abs(d) ≤ .13 | `HL_d` |
| K₀ = 2.46+.46c, K, δ, M | written out; score `VHL`, `value_eq` |
| M ≥ 2.69; abs(δ) ≤ .264 | `HL_M`; `HL_delta` |
| transfer vanishes on the fixed contact | `Tf`, and `contact - contact = 0` in `Ch3B.freeSides` |
| dR/dZ ≥ W_i-K/2-abs(δd)/(1-t), C = 0 and C > 0 | `HL_dR_zero`, `HL_dR_pos` |
| ... > 0; K ≤ 2.46+.72(.26) | `HL_slope_pos`; `HL_K` |
| -db/dZ = (2+t+v)/(2(1+t)) ≤ 1 | `HL_dbdZ`, `HL_ratio` |
| derivative of (1+t)^{1/3} b, with b cot b; ≤ 1; limiting value at zero | `HL_dqdZ`, `b_cot`, `HL_dqdZ_le` |
| (2.12) gives J_{1/3} ≥ 0; abs(b) ≤ 1.2L | `below_cube` |
| s ≤ .589 | `below_s` |
| A ≤ rs²/2 < .11s | `HL_A` |
| λ(1+v)^{1/3} < K₀; K-K₀ ≤ .26(.26) | `HL_lam_lt`; `HL_KK0` |
| display R-R(v) ≥ L{...} ≥ 0 | `HL_below` |
| the minimum is at three contacts | `VHL_ge` |

## An HH side free
| Printed | Lean |
|---|---|
| δ = .13(b-c), δd ≥ 0 | `HH_delta`, `HH_skew` |
| y, v, d, H, F, F₀ | written out; `gramD`, `√(gramD ..)` |
| max(a,y) ≤ v ≤ a+y, v ≥ a+y-3ay, abs(d) ≤ abs(b-c)/2, H ≥ .25-.5v | `HH_bounds` |
| (S2), both identities | `S2` |
| the contact dot is at least T > v | `TT`, `HH_T`, `HH_T_switch` |
| F ∂_t R = ... | `HH_deriv` (ε = ±1) |
| K/(2(1+T)) = 2.66⁴/(2K³) ≤ 1.006-.48y | `HH_chord` |
| δd/(1-t) < .012 | `HH_skew` |
| .5 < F ≤ .75 on [.45,.63]×[.5,.63]² | `HH_F` |
| upper bound with -.145 or .22125 | `HH_upper` |
| it is negative, by a+2y ≤ .26 | `HH_upper_neg`; claim for t ≥ T: `VHH_anti` |

## Linearization at t = v
| Printed | Lean |
|---|---|
| σ, R₀, L, Z₀ | `sig`, `R0`; `ang` differences |
| skew term nonnegative | `HH_skew_nonneg` |
| (S3) | `S3` |
| (S4), LHH row; HHH row | `S4_LHH`; `S4_HHH` |
| (S5) | `above_core`, contract form `Ch3B.motionAbove` |
| (S6) | `below_core`, contract form `Ch3B.motionBelow` |
| .03994-.107a+.37a² > .74(.0515-.117a) | `cmp_HHH` |
| the quadratic part covers .74(.0086+.022(.13))+.295/48 | `cmp_LHH` |
| cost at most .0184+.0098(a+y) | `cost_below` |
| R₀ > .032 suffices, also after .006(.60) | `R0_HHH_low`, `cmp_HHH_below` |
| .02229-.023a+.076a² > .0184+.0098a | `cmp_LHH_pos` |
| product bound for σL, dropped term 1.08ay(.05-.077a), resulting polynomial | `cmp_LHH_expand` (an identity) |
| a³ ≥ 3(.19)²a-2(.19)³; two quadratic minima; > 0 | `cube_tangent`, `cmp_LHH_neg` |
| the comparisons put together | `fin_L`, `fin_H` |

## The right-position values
| Printed | Lean |
|---|---|
| π-A-Z₀ ≤ ρv-.169v²+.16q² | `Z0_ge` |
| .1964-.103(.26) > .169 | `num_169` |
| ρ = √2/3 | `rho_num` (7 digits) |
| transfer at v ≥ .295ε(.5+y-v)-.4425bc | `transfer_v` |
| combined correction, display | `correction` |
| v ≤ a+y-2.2ay; v² ≥ (a+y-3ay)² ≥ a²+y² | `v_upper`; `v_sq` |
| q² = (y²-bc)/(1-y)² | `q_sq` |
| χy²+.16sa y²/.87² | `chi_loss` |
| χ = .528, .632; .16(M₀+.26(.13))/.87² < χ, .4425 < χ | `chi_num` |
| the term in ay² is covered | `ay_cover` |
| first displayed bound for R₀ | `R0low`, `R0_ge` |
| second displayed line, LHH; HHH | `R0low_L`; `R0low_H` |
| (1+v)^{1/4}, both sides | `quarter_par` |
| alternating expansion through degree three | `quarter_alt` |
| √2F₀, both sides | `F0_par` |
| square to bound (1-v)√(1+v) | `par_root` |
| factor √(1-d²/(1-v)²) | `F0_factor` |
| abs(d)/(1-v) ≤ abs(q) ≤ y/.87 | `d_le_q` |
| 1-√(1-z) ≤ .504z | `sqrt_504`; the lower bound by these steps: `F0_par_low` |
| ω; the four bounds for σ_L, σ_H | `omega_bounds`, `sig_disp` |
| reduction of the four bounds to (S4) | `sig_poly_L`, `sig_poly_H` |
| 2∂₂c = (1-(x²-1)/z²)/x ≥ (2-1.26²)/1.26 > .327 | `slope_formula` |
| integration; v ≥ a+.327(b+c)/2 | `contact_slope327`; `Two.va` |
| v ≤ a+y ≤ 1.25v | `Two.vlin`, `ay_le` |

## Motion on either side
| Printed | Lean |
|---|---|
| W, r, s, z; F₀ = 2Wr; J = J_{1/4} | `rr`, `r_formula`; (2.12) as used: `twelve` |
| (S7) | `S7` |
| sin²s ≤ (.592-v)²/(1.592(.5-v)) < sin²(.73), monotone in v | `above_sin`, `above_sin_mono` |
| s < .73 | inside `above_core` (as s ≤ .73, from the strict bound) |
| x ≤ min(.592-v, .73092-2.072v) ≤ 2.5H | `T_range`, `above_x` |
| r/sin s = H√(1+x/W)/x ≥ .4√(1+2.5H/W) > .44 | `above_ratio` |
| z > .44sin²s > .36s² | `above_z` |
| u/r ≤ 1.10/.44+.256 < 2.76; u < .83 | `above_u` |
| u-sin u ≤ u³/6 ≤ r(1-cos u); 1-cos u ≥ u²/2-u⁴/24 | `above_cos` |
| the integral for x+F₀L | `above_integral` |
| the tangent bound | `above_tangent` |
| ≤ x²/(4W)(1-x/(3H)) ≤ 1/48 | `above_48` |
| H ≤ 1/4; the maximum | inside `above_48`; `max_48` |
| F₀ ≥ .707-.61v | `F0_bounds` |
| x/F₀ ≤ (...)/(.707-.61v) < .74; v = y, then y = .13 | `above_74`; `above_74_steps` |
| s ≤ arctan(tan(.398)/.63) < .589 | `below_arctan`, `arctan_cap`, `neg_sgn_le` |
| parallel components, Cauchy | `cauchy_vec` (vectors); on the dots `cauchy_parallel` |
| t ≥ -.2062+(.2062+v)²/1.2062 | `below_dot` |
| (v-t)/W maximal at v = .26, below .228 | `below_228`, `below_vt` |
| z = (v-t)/(2√(W(1+t))) < .13 | `rho_eq`, `below_z` |
| φ(-z) ≥ 1-z/2 | `phi_ge` |
| A ≥ r(1-cos s)/√(1+z²) ≥ sz/2; z² ≤ s²/8 | `below_A` |
| tan(s/2)/s ≥ 1/2+s²/24 | `tan_half` |
| J ≤ 0; 2.66 abs(J) ≤ product < .0069 | `below_J`, `num_0069` |
| s/sin s ≤ 1.061; A ≥ .97r(1-cos s) | `b_sin`; `le_Ar97` |
| 0 ≤ L ≤ s; rL ≤ 1.061z-.485z² < .13 | `below_transfer`; `b_rL` |
| .295W{(rL)²+(rL)L²/3} < .0098W | `below_transfer` |
| L ≤ .13/r ≤ .26√((1.26-y)/(.24+y)) | `below_transfer`, `below_r` |
| < .60-1.08y; endpoints; concave | `below_60`; `below_endpoints`; `below_concave` |
| the lemma, (S1) | `Ch3B.s1` (from Section 2's triangle inequality) |

## Notes for the text
- The maximum of (v-t)/W is exactly at v = .26: the critical point satisfies (.2062+v+.7938)² = .7938·2 = 1.26². Its value is about .22699.
- .295(.5) = .1475, so the printed -.145 in the bound for F ∂_t R is on the safe side.
- .16(M₀+.26(.13))/.87² is .5272 (LHH) and .6244 (HHH). The tightest coefficient is .29301 for .293y.
