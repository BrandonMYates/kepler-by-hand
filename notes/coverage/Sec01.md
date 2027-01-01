# Section 1, The harmonic bound and the covering step (TeX lines 191 to 274)
`HP` = HarmonicPrinted.lean. `L1`, `L2`, `L` = LegendreInt1, LegendreInt2, LegendreInt. `HuP` = Hull/Printed.lean. `Intro` = Intro/Printed.lean.
Nothing printed is false. Three standard axioms.

| Printed | Lean | Status |
|---|---|---|
| p_i = (1+u_i)v_i, U, E = U/.26, lift, dots | `lift`, `dir`, `U`, `dot` (Defs) | definitions |
| separation is v_i.v_j <= c(1+u_i,1+u_j) | `HP.sep_iff_le_contact` | proved |
| c(x,y), contact dot | `contact` (Defs) | definition |
| c_x = (1-(y²-1)/x²)/(2y), positive, 1.26²-1 < 1 | `HP.contact_hasDerivAt_left`, `_right`, `contact_partials_pos` | proved |
| expansion with (3+u+v)/(2(1+u)(1+v)) | `HP.contact_expansion` | proved |
| that coefficient decreases in either lift | `HP.uvCoeff_decreasing` | proved |
| a_i, l_i, S = Σl_i = n-E | `HP.wa`, `HP.wl`, `HP.S_eq` | proved |
| Lemma: S < 11.991 for n >= 15 | `harmonicBound` | proved |
| Q, V, A, G, H with all constants | `Harmonic.Q`, `V`, `pA`, `pG`, `pH` | definitions |
| K_ij | `Harmonic.K` | definition |
| t <= .5+.13(a_i+a_j)-.074a_i a_j <= .686 | `HP.geometry`, `HP.bound_686` | proved |
| .26²(3+2(.26))/(2(1.26)²) > .074 | `HP.coeff_074` | proved |
| all terms nonpositive for t <= .5; K_ij <= 0 | `HP.K_offdiag` | proved |
| nine coefficients .0018, ..., -.12; the ninth degree cancels | `HP.coeffs_exceed`, `HP.cY_nine` | proved |
| .49y³ covers the negative terms, y < .2 | `HP.cubic_covers` | proved |
| H(t) <= (t-.686)Q(t) | `HP.H_le` | proved |
| A_j > 0; 40, 656, 93, 205, 161, 71, 53, 25 | `HP.schur_bounds` | proved |
| j = 9: equal and positive | `HP.ninth` | proved |
| (2j+1)tP_j = (j+1)P_{j+1}+jP_{j-1}, P_j(1) = 1 | `HP.leg_recurrence`, `HP.legP_one` | proved |
| completion of the square, ΣK dominates its constant mode | `Harmonic.mode`, `Harmonic.sum_K_ge` | proved |
| first display | `HP.displayed` | proved |
| .0005+.769s+.583m+.016s²+.062sm+.019m²+.123Σa_i l_i | `HP.rhs_exceeds` | proved |
| 1.1: H_v(y), average over the circle b ⟂ v | `L1.H_eq_cavg`, `eval_Hpoly` | proved |
| (v+ib).(v+ib) = 0, harmonic | `L1.vib_isotropic`, `L1.lap_Hpoly`, `Hpoly_homog` | proved |
| averages 1, t; the recurrence by integration over a period | `L1.cavg_zero`, `cavg_one`, `cavg_rec` | proved |
| H_v(y) = P_j(t) | `L1.H_eq_legP` | proved |
| rotation to (ρ,0), odd powers vanish, Σh_k(x1²+x2²)^k x3^(j-2k) | `L2.meridian`, `L2.eq_axial` | proved |
| 4(k+1)²h_{k+1} = -(j-2k)(j-2k-1)h_k | `L2.axial_rec` | proved |
| determined by the value at v | `L2.eq_zero_of_pole` | proved |
| the left side is harmonic, homogeneous and invariant; coefficients integrated one by one | `L1.lap_avg`, `avg_homog`, `eval_avg`; `L.lap_Kpoly`, `eval_F`, `rotInv_of` | proved |
| ∫H_v H_x(y) dS = c_j H_v(y), c_j > 0 | `L.reproducing`, `L.cj_pos` | proved |
| H_x(y) = H_y(x); Gram matrix | `L.K_symm`, `L.gram`, `L.legendrePSD_all` | proved |
| 1.2: c(1.26,1+u) >= c(1.26,1) = .63 | `Intro.contact_126_le`, `Intro.contact_126` | proved |
| adjoining 1.26v, E' = E+1 | `coverStep`; in terms of E: `Intro.covering` | proved |
| min max v.v_i > .63 | `HuP.exists_min`, `covers_iff_min` | proved |
| the hull contains the closed ball of radius .63 in its interior, and conversely | `HuP.covers_iff_ball` | proved, nearest-point argument |
| applies at n = 14 at once, at n = 13 after Section 2 | `Intro.covering_fourteen`, `Intro.covering_thirteen` | proved |
