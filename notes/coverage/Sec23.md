# Section 23, The volume and Kepler's bound (TeX lines 4287-4755): every printed item and its Lean name

Files are in `KeplerHand/`. Names are in namespace `KeplerHand.Vol`, except: files VolSpoke in `KeplerHand.VolSpoke` (Chord in `.ChordAux`, Ends in `.Ends`, Printed2 in `.Printed`), files VolLong in `KeplerHand.Vol.Long`, the new Printed files in a sub-namespace `Printed`.
Short names of the files:
Contracts: [K1] VolDefs, [K2] VolCells, [K3] VolSigns, [K4] VolGap, [K5] VolSector, [K6] VolSpoke, [St] Statements.
23.1: [C0] VolCells/Defs, [C1] VolCells/Paper, [C2] VolCells/Cover, [C3] VolCells/Disjoint, [C4] VolCells/Bond, [C5] VolCells/Triple, [C6] VolCells/TetVolume, [C7] VolCells/TetAngle, [C8] VolCells/Main, [C9] VolCells/ArcGeo, [CA] VolCells/ArcComb, [CP] VolCells/PrintedCells, [S1] VolSigns/Deficit, [S2] VolSigns/Dilate, [S3] VolSigns/Main, [S4] VolSigns/Schlafli, [S5] VolSigns/Bridge.
23.2: [G] VolGap, [G1] VolGap/Concave, [G2] VolGap/Const, [G3] VolGap/Radial, [G4] VolGap/Star, [GP] VolGap/Printed, [GQ] VolGap/Printed2.
23.3, 23.4: [E1] VolSector/Geom, [E2] VolSector/GeomScore, [E3] VolSector/Lemma, [E4] VolSector/LemmaPts, [E5] VolSector/Assembly, [E6] VolSector/Angles, [E7] VolSector/FlatSign, [E8] VolSector/FlatNum, [FC] VolSector/FlatCalc, [EM] VolSector/Main, [EP] VolSector/Printed, [EA] VolSector/PrintedAngles, [EQ] VolSector/Printed2.
23.5: [T] VolTurn, [T1] VolTurn/Closing, [T2] VolTurn/Count, [TP] VolTurn/Printed, [TQ] VolTurn/Printed2.
23.6: [W] VolSpoke, [W0] VolSpoke/Defs, [W1] VolSpoke/Force, [W2] VolSpoke/Chord, [W3] VolSpoke/Slope, [W4] VolSpoke/Ends, [W5] VolSpoke/Ends1, [W6] VolSpoke/Ends2, [W7] VolSpoke/Ends3, [W8] VolSpoke/Geom, [W9] VolSpoke/Move, [WF] VolSpoke/Flat, [WP] VolSpoke/Printed, [WQ] VolSpoke/Printed2.
23.7: [L] VolLong, [L0] VolLong/Defs, [L1] VolLong/Sweep, [L2] VolLong/Convex, [L3] VolLong/Tangent, [L4] VolLong/Regions, [L5] VolLong/Reduction, [L6] VolLong/Corners, [L7] VolLong/CornersA21, [L8] VolLong/CornersA22, [L9] VolLong/CornersA23, [LS] VolLong/CornersStar, [LH] VolLong/CornersPath, [LP] VolLong/Printed.
End: [M] Main, [CO] Conclusion, [D] Density.

"inside X" means that the step is made in the proof of X and has no name of its own.

MISSING: nothing known. No printed number fails. Differences between the printed step and the Lean proof are listed at the end.

Printed forms: CP, GQ, EQ, TQ, WQ, LP. The main proof does not import them; `KeplerHand/All.lean` does.

## 23.1 A finite packing suffices
| Printed | Lean |
|---|---|
| unit balls, centers at least 2 apart | `Separated` [St] |
| U, the union of the balls of radius √2 | `ballU` [C0], and written out in `VolumeDeficit` [St] |
| L(h) = (1.26-h)₊/.26, D_v = 12 - ΣL | `Lfun` `deficit` [St] |
| each D_v ≥ 0 by Theorem B | inside `finiteUnion_of` [CO] |
| (V) | `VolumeDeficit` [St], proved as `main_volume` [M] |
| the density bound follows | `density_le` `kepler_of_finiteUnion` [D] |

### Cutting the union
| Printed | Lean |
|---|---|
| circumcenter c of T in its affine span, circumradius r | `Circ` [C1] |
| inner products at most r² - 2 < 0 | `inner_centered_le` [C1] |
| two positive combinations with disjoint supports are not equal | `pos_combinations_ne` [C1] |
| affine independence | `affineIndependent_of_small` [C1] |
| no negative and no zero barycentric coordinates | `weights_pos` `exists_pos_weights` [C1] |
| display \|w-c\|² = Σλ_v\|w-v\|² - r² ≥ 4 - r² > 2 | `face_dist_sq_center` `far_site` [C1] |
| the face where the sites of T are nearest: ball about c in the perpendicular plane, cut by half-spaces | `voronoiFace` `voronoi_face_eq` `face_halfspace` [C1] |
| the plane has dimension 4 - #T | `perp_dim` [C1] |
| c is in the relative interior | `center_relInterior` [C1] |
| K | `Kset` [C0] |
| cells of the first kind; #T ≤ 3 | `Apex` `joinCell` [C0], `first_kind_card` [CP] |
| cells of the second kind | `Small4` `simpCell` [C0] |
| the interior: all barycentric weights positive | the definition of `joinCell` `simpCell` [C0] |

### The cells cover U
| Printed | Lean |
|---|---|
| the function to be minimized; the minimum exists; z is a convex combination of the points of the largest terms | `cover_minimum` [CP] |
| gradients 2(q-z), 2(v-z) | `terms_gradient` [CP] |
| these sites are the nearest to q; if ρ < √2 then q does not occur; if ρ ≥ √2 sites occur only at distance √2 | `active_sites` [CP] |
| fewest nonzero terms, the relation Σd_v(v-q) = 0, the vectors are independent | `cone_reduce` [C2] |
| the cells cover U outside a null set | `tileCover` [C2] |
| the planes have volume zero | `bad` `volume_bad` [C2] |

### The interiors are disjoint
| Printed | Lean |
|---|---|
| g on S and on K | `gS` `gK` [CP] |
| g ≥ 0, zero at the corners, on K only at y (first kind) | `g_first` [CP] |
| the same for the second kind, nowhere zero on K; other sites are farther than √2 | `g_second` [CP] |
| g - g' is the restriction of an affine function | `g_difference_affine` [CP] |
| the value at a common point, ≤ 0 and ≥ 0; g' and g vanish at the corners | `value_at_common` [CP] |
| length √2 and scalar products at most 0 | `apex_vectors` [CP] |
| cancel the common part, \|x\|² ≤ 0 | `join_inj` `split_sq` [C3] |
| two cells with a common interior point agree | `cells_agree` [CP], `tileDisjoint` [C3] |

### The cells lie in U, the table of types
| Printed | Lean |
|---|---|
| Σλ_v\|v-z\|² = r² - \|z-o\|² < 2 | `second_kind_identity` [CP] |
| Σλ_v\|v-z\|² = 2 - \|p-y\|² + \|p-z\|² < 2 | `first_kind_identity` [CP] |
| the cells lie in U | `tileSub` [C3] |
| collecting by T; the four types | `tile` [C0], and the volume by types `cells_vol` [C8] |
| type 1, type 2 (join of the bond to the arcs) | `BondCell` [C0] `bondCell` `mem_join_iff` [C4]; type 1 is the remainder in `cells_vol` `cells_solid` [C8] |
| type 3 (pyramid over three sites), each y its own cell | `apexSet` [C0] `tripleCell` `joinCell_triple` [C5] |
| type 4 | `simpCell` [C0], volume `tetVolume` [C6] |
| only cells having v as a site come near v | `tileFarSite` [C3] |
| the solid angles at v total 4π | `cells_solid` [C8] |

### One turn around a bond
| Printed | Lean |
|---|---|
| the face in the bisector plane, read radially | `cylMap` [C0] `mem_join_iff` [C4] `arcGeo` [C9] |
| the foot is the circumcenter, and its ray points along the projection of the third site | `foot_ray` [CP] |
| the order of arcs, full sectors and gaps around the midpoint | `ArcSys` [C0] `arcComb` [CA] |
| type 4: dihedral angle from foot ray to foot ray | `tetEdge` [C7], in `cells_turn` [C8] |
| type 3: angle from the foot ray to the junction ray | `pyrDih` [K3], in `cells_turn` [C8] |
| Σθ_X(e) = 2π | `cells_bond` [C8] |
| full sectors and gaps | `Turn` [K3], fields full and arc |

### The two local signs
| Printed | Lean |
|---|---|
| σ, τ, k₁, k₂ | `k₁` [K1], `k₂` [St]; σ and τ are written out; `tau_pos` [C1] |
| G_X | `tetG` [K1], `pyrScore` `arcRate` `sphRate` [K3] |
| the regular tetrahedron has score 0 | `tetrahedron_score` `tetG_regular` [C1] |
| the regular octahedron has score 0 | `octahedron_score` [C1] |
| dihedrals arccos(1/3), π - arccos(1/3) | `dihedrals` [CP] |
| 1.28862138 < k₁ < 1.28862139 ; .06471751 < k₂ < .06471752 | `k₁_bd` `k₂_bd` [E8] |
| critical, h₋ = 1.23175, h₊ = 1.3254 | `Crit` [K1], `HCrit` [K4] |
| c_X | `critCount` [K1], `triCount` [K3] |
| β(h), β_X(e) | `bump` `betaCorr` [K1] |
| Theorem (signs)(a) | `SignA4` [K5] (type 4), proved by `signA4` [E5]; types 1 to 3 `gapLemma` [G] |
| Theorem (signs)(b), (ring) | `TurnSign` [K3], proved by `turnSign` [T] |
| the corrections cancel in pairs | `corrections_cancel` [C1] |
| display 0 ≤ ΣG_X = \|U\| - 2πk₁#S + πk₂Σ(12-D_v) | `sum_of_scores` [CP] |
| 2πk₁ - 12πk₂ = 4√2 | `k_identity` [C1] |
| (V) from the signs | `deficit_generic` [S1], `volumeDeficit_of_signs` [S3] |
| solid angle = sum of the dihedrals minus π | `solidA` [K3], proved to be the solid angle by `tetSolid` [C7] |
| the lunes, total area 2π + 2Ω | `lune_areas` [CP] |
| (tetra-score) | the definition of `tetG` [K1] |
| Schläfli's formula | `Schlafli` [K3] `schlafli` [S4] |
| its proof by the projected normals | `schlafli_projection` `edge_normals_sum` [CP] |

## 23.2 A gap costs volume
| Printed | Lean |
|---|---|
| Lemma (gap), ρ = 0.00815 | `GapLemma` [K4] `gapLemma` [G]; for the cells `GapBounds` [K3] `gapBounds_of_gapLemma` [S5] |
| ℓ = 1.2315 < h₋, u = h₊ | the numbers in `gapThree_two` `sideP_big` [G] |
| type 1: (2√2)/3 - k₁/2 > 0 | `GapOne` [K4] `gapOne` [G2] |
| type 2: the score per angle | `scoreTwo` [K4], `arcRate_eq` [S5] |
| concave on each side of 1.26 | `scoreTwo_concave` [GQ] |
| positive at 1, 1.26, zero at √2, above 0.011 at ℓ, 1.26, u | `scoreTwo_values` [GQ] |
| type 2 bound | `gapTwo` [G2] |
| type 3: r < √2, H = √(2-r²), acute base | `TriOK` [K3], `acute` `angles` [S5] |
| (pyramid): H p_x(r), θ, tan(ω/2) | `scoreSide` `gapAng` `gapOmega` [K4], `sideP` `scoreSide_eq` [G3] |
| ω is the solid angle of either piece: legs arctan(y/x), arctan(H/r), product of the half-angle tangents | `omega_legs` [GQ], `omega_eq` `solid_eq` [S5] |
| the score is the sum over the three sides | `score_eq` [S5]; volume and angles `vol_eq` `dih_eq` [S5] |
| r ≥ r_x = 2/√(4-x²), equality if both others are 1 | `rx_le` `rx_sqrt` [G] |
| fixed circle: display of d²p_x/dα² | `second_display` `second_is_deriv` [GQ] |
| θ/(Hy) as an integral, ≤ 2/(3y²) + 1/(3q) | `theta_integral` [GQ] |
| y² ≥ q²/(2+q) | `y_sq_ge` [GQ] |
| (1.26-x)(2+x²)/x ≤ (3/2.26)(q-q₀) | `linear_bound` [GQ] |
| the bracket, decreasing in q, below 5.42 at q₀ | `bracket_le` `bracket_num` [GQ] |
| the right side is negative; p_x is concave in α | `second_neg` [GQ], `sideA_concave` [G1] |
| fixed side: dθ/dr = -r/(yH) | `theta_dr` [G3], and dω/dr `omega_dr` [G3] |
| display for (y/r) dp_x/dr | `radial_display` [GQ] |
| the fraction after k₁ decreases in r | `fraction_anti` [GQ] |
| L(x)/q ≤ max(0, 1-1.8(x-1)) | `L_div_le` [GQ] |
| the lower bound with 0.44 and 0.178, positive | `lower_at_rl` [GQ] |
| p_x increases with r | `sideP_mono` [G3] |
| 0.02079 > 0.02063 > p₁(r) ≥ p₁(r_ℓ) > 0.0003 | `sideP_l_rl` `sideP_one_lt` `sideP_one_rl` `printed_chain` [GP] |
| p_x ≥ p₁ > 0 on [1,ℓ] | `sideP_ge_one_pos` [GQ] |
| x ≥ ℓ: drop the term with L | `sideP_drop` [GQ] |
| G_X ≥ 0 if r ≥ r_ℓ | inside `gapThree_zero` [G] |
| G_*, ψ, tan ψ = √2/h, volume (√2/3)xh | `star` `psi` [G4], `star_eq` [G], `star_volume` [GQ] |
| the display for G_* - jψ | `star_display` [GQ], `star_deriv` [G4] |
| first term below -3.06 and -2.4 | `first_le` `first_le'` [G4] |
| at most 1.14 ; at most 1.31 ; the others nothing positive | `second_le` `last_le` `bracket_deriv_neg` [G4] |
| -(h(4-x²)ψ)' ; x(4-x²)/h increases ; ψ < 1.15 | `last_deriv` [GQ], `ratio_le` `psi_lt` [G4] |
| smallest at an end | `star_min_ends` [G4] |
| eight pyramids form an octahedron, G_*(1) = 0 | `star_one` [G4] |
| 0.0042, 0.00003, 0.0037 | `star_ends` [GP] |
| G_* ≥ 0 on [1,ℓ], G_* ≥ ρψ on [ℓ,u] | `star_bounds` [G4] |
| r < r_ℓ: half-lengths at most t = 2√(1-1/r²) < ℓ | `half_lengths_le` [GQ] |
| the chord between x = 1 and x = t, G_X ≥ G_*(t) | inside `gapThree_zero` [G] (`sideP_ge_min` `angle_aux` [G]) |
| one critical side: H/θ = √q sinθ/θ, both factors increase | `H_div_theta` [GQ], `gapAng_ratio` [G], `gapThree_one` [G] |
| arcsin(ℓ/√2) > π/3 | `arcsin_l` [GQ] |
| r ≥ 2ℓ²/√(4ℓ²-1) | `r2` `r2_le` [G] |
| p₁ > 0.0093, p_x > 0.0225 there | `at_r2` [GQ], `sideP_big` `sideP_one_big` [G] |
| the last display, 0.02715 · (2/π)√(2-u²) > ρ | `last_display` [GQ], `gapThree_two` [G] |

## 23.3 Tetrahedra with the spokes at contact
| Printed | Lean |
|---|---|
| short, long; spokes | `Short` `ShortSpokes` `longCount` [K1] |
| ℓ₋, ℓ₊, P, u₋, u₊, ℓ_max and their relations | `lengths` [EQ] |
| the scalar product 1 - i²/(2c²) ≤ -d(i) | `dd` [K5], `unit_vectors` [EQ] |
| d(ℓ₋) > 1/2 | `dd_l` [EQ] |
| no triangle of long edges, no four long edges | `no_long_triangle` `no_four_long` [EQ], `longCount_le` [E2] |
| (trianglelong) | `TriangleLong` [K5] `triangleLong` [E1] |
| an edge that meets a critical one is below ℓ_max | `meets_critical` [EQ] |
| x > u₋ longest: spokes short, 2d(u₋)² > 1 | `spokes_short` [EQ] |
| the sectors Q, H, S, A₂, A₃ are all | `SecQ` `SecH` `SecS` `SecA2` `SecA3` [K1], `sectorKinds` [E2] |
| m, c(i), α | `mm` `cc` [K1], `al` [E7], `c_pieces` [EQ], `cc_eq` [W1] |
| four contacts: x and z perpendicular | `flat_perpendicular` [EQ] |
| (G0): h, t(x,z), t(z,x), G₀ | `hh` `tt` `G₀` [K1], `flat_values` [EQ], `tetG_flat` [WF] |
| z² ≥ (16-x²) sin²(θ/2), equality at t | `z_sq_ge` [EQ] |
| θ ≤ t(x,z) | `dih_le` [E2] |
| Lemma (spokes)(a), (b), (c) | `SpokesA` `SpokesB` [K1] `SpokesC` [K6]; `spokesA` `spokesB` `spokesC` [W] |
| Lemma (concave), with the limits at (√8,√8) | `lemma_concave` [E3] |
| h∂_z t(x,z) = 2, h∂_z t(z,x) = 2xz/(16-z²) | `hasDeriv_tt` `hasDeriv_tt'` [FC] |
| the display for w | `wP` `w_formula` [E3] |
| the display for ∂w/∂z, both branches | `DP` `dw_formula` [E3] |
| negative on both squares, below -0.12 on the smaller | `D_neg` `D_small` [E3] |
| ∂²G₀/∂t² = (h/4)∂w/∂z | `d2_angle` [E3] |
| w/x ≤ (h²-z²)/12 + 0.252 + 0.362(z-2) < h²/12 | `w_bound` [E3] |
| ∂_z²G₀ < (xz/h)(-0.12 + 1/12) < 0 | `second_z` [EQ] |
| no critical edge: zeros at (2,2), (2,√8), limit at (√8,√8) | `no_critical_edge` `limit_corner` [E3] |
| 5·10⁻⁵ at (2,ℓ₊), 2·10⁻⁶ at (2,u₋), 0.018 at the others | `g_2L` `g_2v` `g_LL` `g_Lv` `g_Lr` `g_vv` [E4], together in `no_critical_edge` [E3] |
| this proves (signs)(a) | `signA4` [E5] |

## 23.4 The price of a full sector
| Printed | Lean |
|---|---|
| the charge g | `charge` [K1] |
| Table (sectors), columns Q, H, S | `TableQ` `TableH` `TableS` [K5], `tableQ` `tableH` `tableS` [E5] |
| Table (sectors), columns A₂, A₃ | `TableA2` `TableA3` [K5], `tableA2` `tableA3` [E5] |
| g + 0.05θ ≥ 0.06439 for Q | in `TableQ` [K5] |
| all of it together | `volSector` [EM] |
| G₁, t₁ | `G₁` `t₁` [K5] |
| (Qcost) | `QCost` [K5] `qCost` [E5]; on the printed ranges `qCost` [EP] |
| G₁' in [-0.12,-0.08] and [0,0.07] | `deriv_G₁` `slopeL` `slopeR` [EP] |
| G₁(x) ≤ G₁(P) + 0.12max + 0.07max | `G₁_le` [EQ] |
| above this by 0.017 at x = ℓ₋,P,u₊, z = 2.18,ℓ₊, then for all x | `exceeds_017` [EQ], `rise` [EP] |
| z ≤ 2.18: grown by less than 0.169 ; slope above 0.09 | `growth` `growth_169` `chord_slope` [EP] |
| t - t₁ < 0.47 | `qCost` [EP] |
| (Qline) | `QLine` [K5] `qLine` [E5]; printed ranges `qLine` `q_line` [EP] |
| 0 < t₁' < 1 | `slope_t₁` [EQ] |
| j < 0: concave beyond P, larger at u₊ for j = -1/30 | `middle_concave` [EQ], `qEnd` [EP] |
| G₁(P) > -0.00556, 1.399 < t₁(P) < 1.39901 | `qColumn` [EP] |
| 80.16° | `angle_degrees` [EQ] |
| H: κ, f, g ≥ f + 0.025(t-θ) | `kap` `fH` [K5], `HCost` [K5] `hCost` [E5], `charge_H` [E2] |
| f_ζ is concave on each side of P | `fZeta_concave` [EP] |
| nine points: f_P > 0.00343 ; f_P + 0.025t > 0.0504 | `nine` `hPrinted` [EP] |
| the partial derivatives of t increase ; t ≥ 1.79 + 0.6(x-ℓ₋) + (z-ℓ₋) | `partials_t` `partials_t_num` [EQ], `tt_low` [EP] |
| S: G₀ > 0.0172 | `sPrinted` [EP] |
| S: the angle is larger than 1 | `one_lt_of_far` [E6], `axis_S` [EQ] |
| s ≤ (ℓ_max²-4)/(2ℓ₋) < 0.70 ; r > 1.49 | `corner_ranges` `offset_numbers` [EQ] |
| r ≤ √(2-ℓ₋²/4) + √2 < 2.11 | `r_upper` [EQ] |
| (axis) | `axis_inequality` [EQ] |
| convex in r, r' ; cos ϑ < 0.78, ϑ > 0.67 | `axis_convex` `axis_any` [EQ], `angleAny` [E6] |
| s, s' < 0.421 | `offset_numbers` [EQ] |
| increasing in r, r' | `axis_mono` [EQ] |
| R_y(s), r ≤ R_y(s) | `Ry` [EA], `r_le_Ry` [EQ] |
| convex in s and s' after inserting R | `ax` `ax_convex` [EA] |
| cos 0.5619: at most 3.991 | `axis_short` [EA] |
| 0.58, 2.11 for s' ≤ 0.4, R for 0.4 ≤ s' ≤ 0.615: at most 3.9993 | `axis_mixed₁` `axis_mixed₂` [EA] |
| (gapangles) 0.974, 0.952 | `AngleShort` `AngleMixed` [K5] `angleShort` `angleMixed` [E6] ; cosines `cos_short` `cos_mixed` [E6] |

## 23.5 Closing the turn
| Printed | Lean |
|---|---|
| Theorem (signs)(b) | `turnSign` [T] |
| no full sector: 2πρ > 0 | `all_gap` [TQ] |
| δ = 0: neighbors share corners ; δ > 0: δ > 0.67 ; a single A needs a gap | the structure `Turn` [K3], `angleAny` [E6], inside `turnSign` [T] |
| which combinations occur, by the numbers of Q, H, S, A₂, A₃ | `count_cases` [T2] |
| g - ρθ > -0.017 for Q and for H, θ < 2.174 | `q_low` `h_low` [TQ], `hPrinted` [EP] |
| 2πρ - 3(0.017) > 0 ; -2(0.00556) + 0.0069 + 0.67ρ > 0 | `three_sectors` [TP] |
| 5(0.06439) > 0.05·2π ; 0.025·2π < 0.15708 ; the four rows 0.1573, 0.159, 0.18, 0.17 | `five_sectors` [TP] |
| four with a gap: 0.67ρ ; 3(0.00556) < 0.0172 ; 0.16 ; 0.0138 | `four_with_gap` [TP] |
| (tightest) 0.31419, 0.15709 | `tightest` [TP] |
| four without a gap: j = -1/30 ; 0.159 | `four_no_gap` [TP] |
| "positive by the first row" | `first_row` [TQ] |
| three Q and one H: -3(0.00556) + 0.00343 + 0.017 > 0 | `four_no_gap` [TP] |
| otherwise g ≥ G₁ + j(t-t₁) for 0 ≤ j ≤ 0.09 | `q_choice` [TQ] |
| the sum is at least 3G₁ + f_ζ + j(2π-3t₁-t) | `three_q_sum` [TQ], `turnF` [T1] |
| concave in x and in z on each side of P | `turn_concave_x` `turn_concave_z` [T1] |
| x ≤ 2.58, ζ = 2.62, j = 0.084: nine values above 9·10⁻⁵ | `turn_a_ll` `turn_a_lP` `turn_a_lu` `turn_a_Pl` `turn_a_PP` `turn_a_Pu` `turn_a_ml` `turn_a_mP` `turn_a_mu` `turn_low` [T1] |
| x ≥ 2.58, ζ = P, j = 0.032: six values above 2·10⁻⁴ | `turn_b_ml` `turn_b_mP` `turn_b_mu` `turn_b_ul` `turn_b_uP` `turn_b_uu` `turn_high` [T1] |
| the last configuration is positive | `turn_QQQH` [T1] |

## 23.6 The work of stretching a spoke
| Printed | Lean |
|---|---|
| x = AC, ..., z = BD | `at4` [K2] |
| F = G + Ση_iθ_i | `FF` [W0] |
| the three ranges short, general, last | `moveShort` `moveGeneral` `moveLast` [W] |
| (a), (b): four spokes one after another | `fourSpokes` `spokesA` `spokesB` [W] |
| (c): the order of the moves | `longX` `spokesC` [W] |
| d(p) ≤ 1 - 2d(ℓ₋)², p < ℓ_△ = 2.422 | `p_triangle` [WQ] |
| the tetrahedra on the way exist, the quadratic form | `form_bound` [WQ], `wPos` [W8] |
| c = 1 + p̄/2, J₀ | `J₀` `J₀_eq` [WQ] |
| J₀ increases with x, q, a, z ; 4J₀ ≥ x²+12-b² ≥ 4+p̄² | `J₀_mono` `J₀_lower` [WQ] |
| the scalar products at c+s, c-s have nonnegative sum | `pair_products` [WQ] |
| (reflect) | `Reflect` [W0] `reflect` [W8] |
| K linear, K(2) > 0, K(2)+K(p̄) ≥ 0 gives F(p) ≥ F(2) ; pairing the derivatives | `stretch` [W9] |
| E ; W dV/dp = pE/6 ; W dθ_b/dp = pb | `EE` [W0], `volume_derivative` [WQ], `hd_opp` [W1] |
| U, Ū, r, r̄, h | `Uu` `rr` `hh` [W0], `feet` [WQ] |
| W dθ_i/dp = -p i λ_i | `lam` `hd_side` [W1] |
| the four λ_i | `lambdas` [WQ] |
| the example: three Gram entries vary | `gram_entries` [WQ] |
| θ_p by Schläfli's formula | `hd_p` [W1] |
| δ_i ; the largest marks 0.0664, 0.0385, 0.026 | `cc_eq` [W1], `marks` [WQ] |
| the display for (W/p) dF/dp | `force_display` [WQ] |
| W/p = √(r r̄) sin θ_p, h = √(r r̄) cos θ_p | `W_over_p` [WQ] |
| √(1-y²) arccos y is concave, below its tangent at 1/2 | `arccos_concave` `tangent_half` [WQ], `tangent_y` [W1] |
| √(r r̄) ≤ ½(γr + r̄/γ), γ = 10/13 | `mean_ineq` [WQ] |
| φ₁, φ₂ | `ph₁` `ph₂` [W0], `phis` [WQ] |
| (force) | `Phi` [W0], `Phi_printed` [WQ], `Force` [W0] `force_of` [W1] |

### The chord
| Printed | Lean |
|---|---|
| K agrees with pΦ at 2 and p₁ ; pΦ ≥ K | `Kf` `Kf_ends` [WQ], `Chord` [W0] `chord` [W2] |
| (slacks) | `Cf` `slacks_printed` [WQ] |
| Heron's formula | `heron_printed` [WQ] |
| h is multiplied by φ₁ - C_xq - C_za + 2α/p | `h_factor` [WQ] |
| 4h = ... + XY/p² | `four_h` [WQ] |
| cubic, plus 1/p, plus simple poles | `expansion` [W2] |
| Π(e), 𝒮, 𝒰, 𝒟, 𝒱 | `Pi3` `cS` `cU` `cD` `cV` [WQ] |
| ph = 𝒮, 𝒟 at p = s, d | `ph_values` [WQ] |
| difference from the chord is -Π(e) | `chord_of_pole` [WQ] |
| (quotient), L₀, B₀ | `L₀` `B₀` `quotient_printed` [WQ] |
| \|X\|, \|Y\| ≤ 4 ; at least 1.93 + 0.53b₀ | `sq_diff` `first_terms_printed` [W2] |
| 0.96(1+b₀/4) is less than half of that | `face_half` [WQ], `face_pos` [W2] |
| by symmetry 0 ≤ d ≤ 5/6 | `d_range` [WQ], `FQ_swap` [W2] |
| the bounds for 𝒮 | `cS_bounds` [WQ] |
| -𝒮𝒰 ≤ (1+b₀/4)𝒜, 𝒜 < 0.84 | `pole_s` [WQ], `AA` `AA_le` [W2] |
| -Π(d) ≥ 1/(2pp₁) ≥ -Π(-d) ; 𝒱 ≥ ξ/(2pp₁) ; 9.6 | `cV_lower` [WQ] |
| 𝒱 ≥ -0.07/9.6 ; 𝒟 < 9 ; loss below 0.07 | `V_ge` [W2], `cD_bounds` `loss_small` [WQ] |
| -𝒟 ≤ (1+b₀/4)(5.7-4d-d²), with the two bounds for 𝒟 | `cD_bounds` [WQ] |
| 𝒱 ≤ ℬ | `BB` `V_le` [W2] |
| (p-d)/(2-d) ≥ (p+d)/(2+d) ≥ 1 | `factor_compare` [WQ] |
| 𝒜 + (5.7-4d-d²)ℬ < 0.96 | `AB_lt` [W2] |
| the polynomial of degree 8, coefficients 17, 181, 735, 1531, 1804, 1288, 666, 308, 84 | `polynomial_eight` `polynomial_coefficients` [WQ] |

### The two ends, reduced to b = 2
| Printed | Lean |
|---|---|
| Φ̄ | `bar` [WP] |
| concave in b², -1/12 + α/(4b³) < 0 | `Phi_in_b` `second_in_b` `second_in_b_neg` [WQ] |
| the slope of the chord ; B(y,j) | `chord_slope_b` `Bf` [WQ] |
| B is convex | `B_convex` [WQ] |
| partial derivatives above 0.9 at (ℓ₋,2), (2,2) | `B_partials` `partials_large` [WQ] |
| slopes 0.09, -0.051 (general) | `SlopeGeneral` [W0] `slopeGeneral` [W3] |
| slopes 0.082, -0.034 (short) | `SlopeShort` [W0] `slopeShort` [W3] |
| the slopes of Φ(2) and Φ̄ are positive | `slopes_positive` [WQ] |

### The two ends at b = 2
| Printed | Lean |
|---|---|
| 4h ≥ 8 - p² > 0, bounds for X, Y | `h_positive` [WQ], `hh_pos` [W4] |
| 0 ≤ U, Ū ≤ 1 ; λ_i ≤ 1 | `Uu_mem` `lam_le` `lam_le_xq` [W4] |
| leaving out δ_z, δ_a costs m y max(y-P,0) | `Phi_drop` [W4] |
| (interpolation), H_± | `interpolation_printed` `H_printed` [WQ], `Hm` `Hp` [W5] |
| the four reciprocals are convex, 3y > s | `reciprocals_convex` [WQ] |
| H₊ ≥ j(j+p-4/p) > 0 ; H₋ ≥ ... ≥ 0 or ≥ -0.928 | `H_bounds` [WQ] |
| half the second derivative (3y+d)/(8y³(y+d)³) | `half_second` [WQ] |
| the sum decreases in y, increases in \|d\| | `sum_monotone` [WQ] |
| 0.0087, 0.0127, 1.05, 0.011, 0.0052 | `curvature_numbers` [WQ], `ChordB_pos` `ChordB_neg` [W5] |
| -H₋ < 0.0025 if δ_j > 0 | `neg_Hm_lt` [WP] |
| chord minus ϰ(y²-c₁)(c₂-y²) | `chord_of_curvature` [WQ], `ChordB` [W5] |
| interpolate one after another | `box4` `interp` [W4] |
| general: cost below 0.015 ; 0.044(y²-4) ; 0.011(y²-4)² ; 2.08 | `cost_general` `cost_za` `sq_ge` [WQ], `drop_cost` [W4] |
| general: 0.024 at x = ℓ₋ | `gen0000` `gen0010` `gen0001` `gen0011` `gen0100` `gen0110` `gen0101` `gen0111` [W6] |
| general: 0.024 at x = u₊ | `gen1000` `gen1010` `gen1001` `gen1011` `gen1100` `gen1110` `gen1101` `gen1111` [W6] |
| general: 0.015 at x = √8 | `gen2000` `gen2010` `gen2001` `gen2011` `gen2100` `gen2110` `gen2101` `gen2111` [W6] |
| general, both quantities positive | `endsGeneral` [W4] |
| last: cost below 0.0037 | `cost_last` [WP] |
| last: 0.0046 at the four corners | `last00` `last01` `last10` `last11` [W7], `endsLast` [W4] |
| short: 0.206, -0.0453, 0.0909 at the sixteen corners | `short0000` `short0001` `short0010` `short0011` `short0100` `short0101` `short0110` `short0111` `short1000` `short1001` `short1010` `short1011` `short1100` `short1101` `short1110` `short1111` [W7] |
| short: cost below 0.048 | `cost_short` [WP] |
| short: Φ(2) > 0.15, Φ̄ > -0.10 + 0.136(...) | `short_numbers` [WQ], `endsShort` [W4] |
| the display for (ℓ₊-2)(K(2)+K(x)) ; (2+p₁)Φ̄ | `K_sum` [WQ] |
| x²-4 ≥ 4(x-2), negative discriminant | `short_positive` [WQ] |
| Lemma (spokes) | `spokesA` `spokesB` `spokesC` [W] |

## 23.7 Two or three long edges
| Printed | Lean |
|---|---|
| (A2): 0.0138, 0.07458, 0.0534 | `LongA2` `LongA3` [K1] ; `longA2` `longA3` [L] |
| the last two columns of the table | `last_columns` [LP], `tableA2` `tableA3` [E5] |
| A₂: shorten, split at P², base point β | `βA2` [L0], `longA2_q` `longA2_of` [L5], `regionA2` [L4] |
| A₃: a star or a path, since no triangle is long | `no_long_face` `longA3_of` [L5] |
| masses (2,1,1,1), (2,3,3,2) ; base points | `massStar` `massPath` `βStar` `βPath` [L0] |
| moment of inertia Σm_im_js_ij ≤ 2(Σm_i)² | `inertia` [L5] |
| the corners of the simplex | `cornerStar` `cornerPath` [L0], `simplex_corners` [LP], `simplex` `budStar_val` `budPath_val` [L4] |
| squared lengths below 8, the tetrahedra exist | `cornerStar_box` `cornerPath_box` `ptA2_box` [L4], `W2_pos` [L1] |
| W² is a determinant, log concave, 1/W convex | `logW2_concave` `invW_convex` [L2] |
| Ω/W as an integral over the triangle | `Tri` `solid_angle` [LP] |
| the square of the norm is affine in s ; Ω/W is convex | `Nt` `Nt_is_norm` [LP], `solid_convex` [L2] |
| C_{r,t}(s) | `Cq` [L1], `C_is_distance` [LP] |
| (sweep) | `fD_eq_integral` [L1], `max_r` [LP] |
| θ_e/W convex ; w²D_e convex | `thW_convex` `sqD_convex` [L2] |
| (perW) | `perW_printed` [LP] |
| the first three terms are concave, the superlevel set convex | `superlevel` [L4] |
| y(P-y)(P+y)² decreases, w ≥ w₀(...), w₀² = 0.26 | `short_weight` [LP], `w_ge` [L3] |
| the tangent plane of w²D_e | `shortBd` [L0] `shortBd_le` [L3] |
| midpoint and Jensen ; the mean of C | `fD_ge` [L3], `mean_C` [LP] |
| the six squares add up to at most 32 | `six_squares` [LP] |
| the two bounds for the mean | `mean_bounds` [LP] |
| θ_e/W above 0.145 and 0.12 | `theta_over_W` [LP] |
| the summand, also if y > P | `long_summand` [LP], `long_le` [L3] `long3` [L4] |
| the tangent plane of 0.05θ/W | `tanTh` [L0] `tanTh_le` [L3] |
| directional derivative along s - β | `dDe` [L0] `De_line` `tangent_le` [L3] |
| X, b_r, R_r, H, θ_ij, W² | `corner_formulas` [LP] |
| ΣΩ_i = 2Σθ_e - 4π | `sum_solid` [LP] |
| enough at the corners | `rect` `region_piece` [L4], `simplex` [L4] |
| A₂, both long edges P: more than 2 | `cA2G_PP` `cA2T_PP` [L8] |
| A₂, the other pairs: more than 27 | `cA2G_mm` `cA2T_mm` `cA2G_mP` `cA2T_mP` `cA2G_mx` `cA2T_mx` [L7], `cA2G_Pm` `cA2T_Pm` `cA2G_Px` `cA2T_Px` [L8], `cA2G_xm` `cA2T_xm` `cA2G_xP` `cA2T_xP` `cA2G_xx` `cA2T_xx` [L9] |
| A₃, one corner: more than 3260 | `cStar` `cStar_0` `cStar_1` `cStar_2` `cStar_3` `cStar_4` `cStar_5` [LS] |
| A₃, path: more than 23 | `cPath` `cPath_0` `cPath_1` `cPath_2` `cPath_3` `cPath_4` `cPath_5` [LH] |
| all corners together | `cornersA2` [L6] `cornersStar` [LS] `cornersPath` [LH] |
| (V) for every finite packing, Theorem A, the density corollary | `main_volume` `finiteUnion` [M], `densityOfFiniteUnion` `kepler_of_finiteUnion` [D] |

## Remarks
- (V) for a set with a circumradius equal to √2 is reached by dilation: `eventually_generic` `of_generic` [S2]. The printed text of 23.1 needs no dilation. The Lean proof of the cells does not need it either: `cellsExist'` [C8] holds for every separated set.
- "At √8 take limits" (23.6): the Lean tetrahedra have squared lengths strictly below 8, and the closed end is handled by `limit_corner` [E3] in 23.3.
- 23.7: the Lean file computes all six corners of each A₃ simplex, where the text uses the symmetry.
- Where a Printed file proves a displayed intermediate step, the main proof sometimes takes a slightly different route to the same statement. Those differences are in the folder issues, files VolCells, VolSigns, VolSector, VolTurn, VolSpoke, VolLong and Density-VolSigns.
