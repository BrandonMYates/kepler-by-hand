# Coverage of Section 8 (one labeling scheme for all three hexagons)
Source: the TeX file of the paper, lines 2003 to 2538. All names are in `KeplerHand`.
Files under `KeplerHand/`: `Contracts/Hexagon.lean`, `Contracts/HexHHM.lean`, `Ch8A.lean`, `Ch8A/*.lean`, `Ch8C/*.lean`, `HexHHM.lean`, `HexHHM/*.lean`.
8.1, 8.2, 8.4: names without prefix are in `Hex.`, and `P.` is `Hex.Printed.` (`Ch8A/Printed.lean`).
8.3, 8.5, 8.6: names without prefix are in `HexHHM.` or `HexHHM.S5.`. `PH.` is `HexHHM.Printed.` (`HexHHM/Printed.lean`) everywhere.
The two Printed files hold what the text prints and the main proof does not need in that form; the main proof does not import them.
**Nothing is missing.** Every printed number is proved.

## Two bounds in 8.2
- z >= .5867+s and sin 2z > .922: `circ_pair`, `sin_two_gt`.
- s < .3973 and cos 2s > .70: `circ_neg`, `cos_two_neg`.

## Opening and 8.1 (`sub:Hexagon-1`)
| Printed | Lean |
|---|---|
| U <= .26, n = 13, three rings excluded | `RingsImpossible`, `ringsImpossible_proved` |
| the array of labels, fan, ears 1, ears 2 | `labFan`, `labEars1`, `labEars2` |
| outside vertices S1,S1,S2,S3,S4,S5; S0 inserted at R0; the fan; ears S1, S4 and diagonal S0S3 | `P.across`, `P.atR0`, `P.fan_drawing`, `P.ears1_drawing` |
| x = 2: S1,S2,S2,S3,S4,S5; triangles 123,450,013,034 | `P.ears2_drawing` |
| face counts (6,8,8), (8,10,4) | `faceCounts_fan`, `faceCounts_ears1`, `faceCounts_ears2` |
| edge counts (5,8,4,8,4,4), (7,10,8,4,2,2) | `edgeCounts_fan`, `edgeCounts_ears1`, `edgeCounts_ears2` |
| first item: face labels, HH and HM edges | `Incid`, `incid_fan`, `incid_ears1`, `incid_ears2` |
| second item: degrees | `degrees_fan`, `degrees_ears1`, `degrees_ears2` |
| second item: adjacency of M and X | `P.adjacency` |
| W_i = w_i+s_i u_i; tables w, s | `W`, `wt`, `sl` |
| table of prices | `pr` |
| C = [K-lambda(1+t)^m]_+ | `C` |
| (R1): lambda, m, epsilon | `lam`, `ex`, `eps` |
| .26 < T < .37 for HM, three corners | `hm_switch_low`, `hm_switch_high` |
| (R2) | `score`, `Face`, `R2`; proved: `r2` |
| HHH is the improved row of (B1) | `score_HHH`, `faceHHH` |
| the total of -C_i b_i | `C_nonneg` with the shared-edge inequality, in `sum_faces` |
| the total of the transfers | `transfer_nonpos` |
| the summed inequality, M_v | `sum_faces`, `Mv` |
| B_13 = 22(3A-pi)-4pi | `P.B13_eq` |
| left side over .26 is more than 5.07, from 1.46B_13, .48Y_d, .87Y_d | `left_fan`, `left_ears1`, `left_ears2` |
| M_v < 5.067 | `price_lt` |
| .89d-.26Y_d; 4(.94)-.95Y_4; d-.72Y_d less .07 per X | `P.Mv_bounds` |
| contradiction | `ring_absurd`, `ringsImpossible` |

## 8.2, pair concavity for HMX
| Printed | Lean |
|---|---|
| each term min(K,lambda(2S)^{1/3})beta-epsilon t | `Fe`, `Ee`, `score_XHM` |
| abs(theta) <= phi < .984 | `P.phi_bound`, `circ_abs_lt` |
| at -s: t <= .26, s, h < .795, the partner; h < .70 for s >= .28 | `circ_neg`, `circ_neg_h`, `circ_pair` |
| table .161, .375, .40, 1.09 | `J_small`, `J_small'`, `J_large`, `J_large'` |
| curvature h sin(2z)/S^2 of beta | `curvJ_zero_exp` |
| 1.44 < lambda < 2.12 | `lam_plain_range` |
| K >= 1.57, S <= .815; negative angle covered on HX, MX | `cover_core`, `circS_le`, `plainEdge` |
| 4(.589)(.70) > 2.367(.795)(.375) | `P.hm_numbers`, `hm_neg` |
| theta >= pi/4: t >= h^2 > .37 | `circT_ge_sq` |
| 2.44(.63)(.922)/.815^2-4(.589)(.387) > 1 | `P.hm_numbers`, `hm_high` |
| pair concavity, two contacts suffice | `hmxPair` |

## 8.2, three contacts and two HM contacts
| Printed | Lean |
|---|---|
| the lower bound with A_i, B_i, C*_ij | `Ai`, `Bi`, `Cstar`, `three_quadratic` |
| .067, .838, .460; -.082, 0, 0; -1.283, -1.077, -1.442 | `three_values` |
| at least .46b | `hmxThree` |
| .02(Z-A) <= .03(1/2-t)+.057a+.154y | `angle_estimate` |
| partials below .63+.63/sqrt(1-.63^2) < 1.45 | `partial_le`, `P.partial_num` |
| t <= .25+.75cos Z+1.45(a+y) | `dot_le_cos` |
| .0225(cos A-cos Z) >= .02(Z-A) on [A,2.348]; the sign change | `cos_chord`, `P.sign_change` |
| the new score against the row LHH of (S1) | `freeMHH`, `hhmTwoContacts` |

## 8.2, one free side at or above its switch
| Printed | Lean |
|---|---|
| v, d, delta, K; v <= .26, abs(d) <= .13 | `P.v_d` |
| (R3) | `P.R3`, `Gd`, `rb_deriv` |
| F > .54 | `gram_mid` |
| h^2/(1-h^2) formula, .54^2/(2(.74)(.25)) > .78, h > .63 | `P.height_num`, `height_mid` |
| derivative of (R3) at most 1.72b; .469b/(2(.37)^2); .589(.38)/.54; 1.22/(1.63)^2 | `gd_deriv`, `skew_le`, `skew_div`, `curv_hm`, `P.R3_numbers` |
| 1.72(.37)^2/(2(.54)) b < .46b | `gain`, `gain_lt` |
| only the switch is left on HX, HM of HMX | `freeMHX`, `freeXHM` |
| HM in HHM, negative derivative | `freeHHM`, `P.R3_numbers` |
| MX: weight at least 1.46, K <= 1.817, abs(delta) < .29 | `W_mx`, `skew_mx` |
| 1.46-1.817/2-.29(.13)/.37 > 0; t >= v and t < v; minimum at contact | `gd_mx`, `ra_anti`, `ra_below`, `freeHMX` |

## 8.2, below the switch on HM, HX
| Printed | Lean |
|---|---|
| the bounds on v, v^2, q_*; 3ay <= .75(a+y)^2 | `P.displayed_bounds`, `v_ge8`, `v_sq`, `qs_le` |
| -N <= L <= P; (.53,.045), (.40,0) | `L_lo`, `L_hi`, `P.Qs` |
| T <= .37, .28 | `switch_HM`, `switch_HX` |
| the displayed bound with R_0 = R(v) | `displaced` |
| s <= .589, s <= abs(L) <= .53 | `b_abs` |
| C = .120, F_0 >= .578, H_* <= .75 | `gain12`, `F0_578`, `P.gain_num` |
| the two gain coefficients | `P.gain_num` |
| lambda/(1+v)^{2/3} > 1.60, 1.92 | `P.lam_ratio` |
| .9428 <= J < .99, skew contribution at least -B(.99-L) | `ref13`, `skew`, `skew_B` |
| B on HM, HX | `P.Bs`, `B_HM`, `B_HX` |
| decreasing in b, set b = 0, (k,l) = (.24,.36), (.435,.475) | `skew_anti`, `skew_bound` |

## 8.2, three elementary quadratic bounds
| Printed | Lean |
|---|---|
| M_0, M_1, U_*, z_0 | `P.M0`, `P.M1`, `P.Ust`, `P.zz`, `P.M_eq` |
| R, D_+, D_-, f_-, f_+ | `P.Rv`, `P.Rp`, `P.Dp`, `P.Dm`, `P.fm`, `P.fp` |
| (R4) as printed, by the sign of L | `P.R4_printed` (`P.R4_M`, `P.R4_H`, `P.R4_X`); used as `R4` |
| f_- <= F_0 <= f_+ | `P.F0_between` |
| .5+y-1.5bc <= c(1+b,1+c) <= .5+y | inside `R4`, `P.R4_exact` |
| table, rows M, H, X | `P.table_M`, `P.table_H`, `P.table_X` |
| R_X | `RX`, `P.RX_eq` |
| row M before rounding: .101-.010c-.016c^2 and so on | `P.row_M_forms` |
| quadratic parts -(.084b+.195c)(a+b+c), -(.112b+.266c)(a+b+c) | `P.quadratic_parts` |
| bounds for pi, A, rho, 1.28^{1/3} | `P.constants` |
| row M: epsilon = Q = 0, -.40 <= L <= .572 | `rowM` |
| row H: last term nonnegative | `last_nonpos` |
| .18R > max(-D_+,D_-)^2, by the origin and three axis vertices | `P.row_H_square`, `sq_vertices`, `rowH` |
| row X: the two bounds for v-t-F_0L | `last_neg`, `last_pos` |
| (1-v)^2 <= 1-1.74v; (.589/8-.045)(.53)^2; .047 | `P.row_X_numbers` |
| the expansion at L = P | `tabX_exp`, `PX` |
| concavity, the origin, a = .26, the edge | `PX_segment`, `PX_origin`, `PX_top`, `PX_edge`, `tabX_fin` |
| .0024552-.0387b+.566b^2 | `PX_edge`, `P.row_X_numbers` |
| (R2) for HMX and all cases with two contacts | `hexBelow`, `faceHMX`, `hhmTwoContacts` |

## 8.3 (`sub:Hexagon-3`)
| Printed | Lean |
|---|---|
| q, r, phi | `qq`, `Caps.sin_qq_sq`, `Caps.r_ge`, `Caps.r_le` |
| coordinates at most phi < .984; pairs at least q > .5867; h < .869 | `Hex.Printed.phi_bound`, `Caps.abs_le_phi`, `Caps.pair_ge`, `Caps.qq_gt`, `Caps.h_lt`; .5867 in `Hex.circ_pair` |
| nonpositive coordinate has dot at most .26 | `Caps.dot_of_nonpos` |
| .27 < T < .37 | `switch_low`, `switch_high` |
| U(z), V_i(x); active and bare | `edgeF`, `score_circ`, `edge_active`, `edge_bare` |
| downward jumps; the pair argument | `Br`, `Br.pair`, `pair_min` |
| claim of the subsection | `Section3`, `no_free_pair`, `section3_of` |
| (R5), k and c | `kk`, `cR5`, `Caps.R5_active`, `Caps.R5_bare`, `Caps.R5_second` |
| p/h^2 <= 1.25; k >= 1.30tan phi; .938 < .965 | `PH.p_ratio`, `PH.k_tan`, `PH.col_938` |
| H_V, active and bare | `Hex.curv_active_edge`, `Hex.curv_bare_edge` |
| z = -s: -1.01, 1.21, .74, -.36, .27, cos 1.372 | `U_neg`, `neg_bare`, `neg_active`, `PH.negative_z` |
| x < .765, s < .179 | `PH.active_range` |
| x >= .43 active; 2.25J(.43)/h > .43 at .795 | `pos_active_high`, `J_795_43` |
| bare x >= .20 and the displayed function | `pos_bare_high`, `PH.bare_function` |
| (R6), stationary points | `PH.R6`, `R6_first`, `R6_second`, `R6_stationary` |
| p < .365/cos^2(.20), h > .787, q > .772 | `PH.short_p`, `short_h`, `short_q` |
| y, z > .572; t, Y > .46; .27 < X < .53; J < 2.988; F > .5 | `short_dot`, `PH.short_num` |
| the last display, negative | `short_dG`, `PH.short_num`, `shortBare` |
| h^2 <= .685, .305 < r < .588 | `PH.active_box` |
| z <= .45: the displayed inequality | `SmallZ`, `smallZ`, `pos_active_small` |
| convex in r; tangent at .333 above .22; tangent at .44 above .025, slope in (-.043,-.041) | `E45_convex`, `tangent_333`, `tangent_44` |
| L(w), B; 0 < L' < 4.2; 4(5.56)sin^3(.43)cos(.43) < 2.356cos(.86) | `Lw`, `BB`, `Lw_deriv`, `PH.L_deriv`, `PH.L_num` |
| U'(z), integrating (R5) | `AA_le` |
| V_1'(x) lower bound | `dV_low` |
| D_0, eta; the quotient; 1-eta bounds; 5.56 | `PH.deriv_ratio`, `PH.eta_bound`, `PH.const_556` |
| (R7) | `R7`, `r7` |
| .592; .45p; z > .66; sin 2z > .92; .126p | `high_dot`, `dU_bare`, `PH.high_z`, `PH.L_change`, `deriv_contra` |
| concave in cos 2z; .65-1.178cos 2q > 0 | `GC_concave`, `PH.net_coeff` |
| k positive, decreasing, convex | `k0_pos`, `k0_anti`, `k0_convex` |
| sin^2 z decreasing, convex; cos 2z = d cos(.06)+s sin(.06) | `sg_anti`, `sg_convex`, `PH.end_angles` |
| U_* convex, B convex, the second derivative of r f(.185/r) | `Uend_convex`, `B_convex`, `PH.second_deriv` |
| V_* concave at .45; V_*'' < 13 at phi-.03 | `V45_concave`, `Vend_concave` |
| sin 2(q-z), cos 2(q-z) in d, s | `PH.end_angles` |
| abs(d) <= .39, s > .92, 2.71, 4(1.178)(2.71) < 13 | `PH.d_s`, `ds_bound` |
| the table, each entry within .001 | `table1`, `table2`, `table3`, `table4`, `table5`, `Vend_305`, `Vend_333`, `Vend_40`, `Vend_47`, `Vend_588` |
| k'/k = -1.25(.185)/(r^2h^2) | `PH.k_log` |
| both ends of every row positive | `PH.table_ends`, `row1`, `row2`, `row3`, `row4`, `row5` |

## 8.4 (`sub:Hexagon-4`)
| Printed | Lean |
|---|---|
| Q_0 = x+y, e = p sin^2 Q_0 = (1-t)/2 in [.185,.25] | `HHPos.e_eq`, `PH.e_range` |
| two bare: 2.44h/m^2 > 2.356cot Q_0 | `two_bare`, `PH.cot_ratio` |
| equivalently the polynomial | `PH.two_bare_equiv`, `two_bare_poly` |
| .5819, .61; .61, .8 | `PH.two_bare_subst`, `PH.quartic_mono` |
| x < .58: .635, h > .63 | `PH.small_x_height` |
| Y_0 = 1-1.43(1-X) <= Y, -.044 < Y <= .37 | `PH.Y0_bound`, `HHPos.Y_low` |
| J_y >= 2.24+.65Y | `chord_Jy` |
| F < .867, X-tY > 0, the bound for the derivative | `PH.bd_constants`, `r6dG_le_bd` |
| decreasing in Y, 1.22/1.63^2 > .679(.63) | `bd_anti` |
| the coefficients .044, .712, -1.496, 1.033, -.394, .067 | `PH.quintic`, `bd_small`, `no_bare_small` |
| R(x,h), (R8) | `Rf`, `Rf_tan`, `R8_eq` |
| signs of the two derivatives | `PH.R_derivs`, `PH.R_sign`, `Rf_mono`, `Rf_endpoint` |
| the table R > , J < | `PH.R8_table_R`, `PH.R8_table_J` |
| .37/.6031 > .613; four comparisons positive | `PH.R8_comparisons`, `no_bare_neg` |
| R(.58,.63) > 3, R(.58,.78) > 2.36, R(.68,.869) > 2.36 | `PH.R_values`, `no_bare_pos` |
| Y >= max(.216,1-1.66(1-X)) | `PH.strip_Y` |
| the positive term below .57; the form in w | `PH.positive_term` |
| the two other terms below -.61 | `PH.other_terms`, `bd_strip` |
| no bare edge | `hhmBothActive` |

## 8.5 (`sub:Hexagon-5`)
| Printed | Lean |
|---|---|
| the HH switch at most .4522+1.072y, below the contact dot, at least .5+y-1.5y^2 | `PH.HH_switch`, `PH.contact_ge`, `contact_bare` |
| lambda_x, lambda_y, K | `lamHM`, `KHH` |
| X >= 1-p-sqrt(p(p-.185)) > -.106 | `larger_dot`, `PH.X_end` |
| l, g, V; (R9) | `ll`, `gg`, `Vd`, `R9`, `deriv_R9`, `R9_pos` |
| the enlarged domain, F > .57 | `Dom`, `box_F` |
| F, V concave in t, in Y, on Y = X, on Y = -.207 | `F_concave_t`, `F_concave_Y`, `F_concave_diag`, `F_concave_low`, `V_concave_t`, `V_concave_Y`, `V_concave_diag`, `V_concave_low` |
| v arctan(u/v) concave, increasing in v | `persp_concave` |
| g > -.165, l/(1+X) < .787, l/F < 1.89, V >= l/2, P, Q, .45P-.20Q+.26g > 0 | `PH.multipliers`, `gg_bounds` |
| the worst lifts | `worst_lifts` |
| endpoints in t; upper tangent at Y = X; endpoints in Y | `Glow_concave_t`, `tangent_Y`, `Glow_concave_Y` |
| table of F_L, F_R, V_L, V_R | `table_50_diag`, `table_50_low`, `table_63_diag`, `table_63_low` |
| the endpoint floors | `cubic_50_diag`, `cubic_50_low`, `cubic_63_diag`, `cubic_63_low` |
| D_*, .9280, 1.2335, D^*, .014 | `Dlow_le`, `PH.D_chord`, `D1_le`, `Dup_sub` |
| the cubic | `cub`, `PH.cubic_form`, `cub_le` |
| 2.988(.577-.37)(.014) < .009; 2.25, 2.315, 2.9876 | `PH.last_009` |
| X = -.106+.476s; coefficients -.102, -.135, -.092, -.109 and .014, .025, .011, .033 | `PH.cubic_coeffs1`, `PH.cubic_coeffs2`, `PH.cubic_coeffs3`, `PH.cubic_coeffs4` |
| h = .63 | `section5` |

## 8.6 (`sub:Hexagon-6`)
| Printed | Lean |
|---|---|
| T(z), Y(z), Y'(z) | `circT` at h = .63, `Ys`, `Yd` |
| .586 < Q <= .70, Q(B) | `PH.Q_range`, `Qb` |
| x, y < .765, Q < 1.53, w <= .472 | `active_coord`, `PH.w_range` |
| 0 < Y' < 1.47 | `Yd_pos`, `Yd_lt` |
| J < .77, J < .176 | `J_values`, `J_le` |
| Y(m+w)+Y(m-w) >= 2Y(m)-p(.473)w^2 | `Ys_asym` |
| T(m+w)+T(m-w)-2T(m) = 4p cos Q sin^2 w | `circT_asym` |
| the constant > .32; .25(1.47)Bw-.32w^2 <= .106B^2 | `asym_const`, `PH.asym_quad`, `asymmetry_cost` |
| L(Q) | `Lf` |
| 1+a+B/2-1.10aB for the contact dots | `PH.contact_sum` |
| the lower bound for R | `score_lower` |
| 1.0829, .4302, .649 | `beta_num`, `Y_num`, `coeff_B` |
| abs(Q'(B)) < .46, -.014 | `Qd_eq`, `Qd_gt`, `coeff_a` |
| L' and L'' | `Ld`, `Ld_pos`, `Lf_concave`, `PH.S_Z`, `Yd_gt` |
| Q(B) concave | `Qb_concave` |
| the table | `Qb_zero`, `Qb_end`, `Y_zero`, `Y_end`, `L_zero`, `L_end` |
| L(Q) >= .0072-.591B | `L_chord` |
| the last line | `lower_pos`, `PH.last_numbers`, `section6` |
| all rows of (R2), the three rings excluded | `Hex.r2_final`, `Hex.r2`, `Hex.ringsImpossible_proved` |

## Tight margins (true)
- 8.4 table, row 3, last comparison: .3149 against .3030.
- 8.5: X end -.10525 against -.106; 2.988(.577-.37)(.014) = .00866 < .009; the HH switch chord is .4521 at y = 0, printed .4522.
- 8.3: the constant 2.25 2^{1/3}(.63)^{-7/3}(2/3) = 5.554 < 5.56.
- 8.2, row X: the loss for L <= 0 is .00804, against .0229.

## Not stated separately
- Remarks on how to compute by hand (roots by powering, sine and cosine series through degrees 11 and 12, arctangent series after four halvings). Lean proves the resulting numbers by verified interval arithmetic.
- The height formula of 8.2, h^2/(1-h^2) = D/(2(1-t)(1-X')(1-Y')), is (2.1). `P.height_num` takes it as an equation and proves the numbers from it; the main proof uses `height_mid`, in terms of `HeightGe`.
