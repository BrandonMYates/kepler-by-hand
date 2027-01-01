# Section 17, opening, 17.1 and 17.2 (TeX lines 3848 to 3941)
Lean namespace `KeplerHand.Ch17`, except files marked B: `Ch17/PrintedB.lean`, namespace `KeplerHand.Ch17PrintedB`.
`l` is λ, `11/27` is K, `16/27` is c. Status is "proved" unless a line says otherwise. Nothing is false as printed.

| TeX line | Printed item | Lean name | File |
|---|---|---|---|
| 3849 | Two sides short, third long; three corners; overview of the section | not a mathematical claim | |
| 3849 | "The same argument treats the edge term, with all three errors equal to zero" | pointer to Section 19 (`Long.EdgeRay`), see that section | Contracts/LongDefs |
| 3853 | K, c, λ = .6f, a, b, o | hypotheses of `interpolation_bound` | B |
| 3855-3856 | X, Y, v, t, p | `Long.lX`, `lY`, `lt`; `dots_eq` | Contracts/LongDefs, B |
| 3858 | α₁, α₂, α₃ opposite t, X, Y | `al` (and `Long.dev`, less A_*) | B |
| 3858 | Z = D^(-1/2) | `Zb` (ray B), `Zf` (Section 17.3) | RayB, Sec3 |
| 3858 | draws O, A, B with probabilities o, a, b | `EIJ`, `EIJ_eq` | B |
| 3860 | F_OP = F_O + half the derivative at 0 | `FOA`, `FOB`; that the entries used in the proof are these: `entW_OA`, `entW_OB` | B |
| 3862 | F, the three lift choices | `Fal`, `u` | B |
| 3862 | the entries, F_AB = (F_A+F_B-M)/2 | `FIJ` | B |
| 3864-3868, 3870 | the claim, with E_A, E_B, M | `interpolation_bound` (on the angles as printed), `twoRay` (on α-A_*) | B, Ch17 |
| 3870 | "Subtracting affine terms preserves the claim" | `EIJ_affine`, `Fal_eq` | B |
| 3872 | "Apply (D) with two rays" | `twoRay_from_D` | B |
| 3872 | second derivative at most 2M puts F above the chord less abM | `chord` | Calc |
| 3872 | the quadratic exceeds F by exactly x²(1-x)F[0,0,x,1] | `dd4`, `quad_sub` | B |
| 3872-3875 | (17.1), with its hypothesis on coefficients, and the value of Q[0,0,1,1] | `eq17_1`, `dd4'`, `dd4'_eq`; also `interp` | B, Ser |
| 3877 | a monomial contributes 1+x+...+x^(n-3) | `dd4_pow` | B |
| 3877 | alternative: at most sup F'''/6, by Rolle | `dd4_le_third`, `er_rolle` | B, Calc |
| 3877 | "leaves the three bounds M, E_A, E_B" | `chordF`, `rayA_F` (17.3), `rayB_F` | ChordRayA, Ch17 |
| 3881 | v = .26x, p₀, q, m, Q₀ | `p0`, `q0`, `m0`, `Q0`; `rayB_dots` | Table, B |
| 3883-3884 | both factorizations of D | `D_factor` | B |
| 3885, 3887 | h, R, d, j, k | `hh`, `RR`, `dd`, `jj`, `kk` | Table |
| 3887 | the two summands of d increase | `summand1_mono`, `summand2_mono` | B |
| 3887 | d < 1.81, 0 < j < 1.63, 0 <= k < .83 | `jk_bounds` | B |
| 3887 | clear Q₀, endpoints, minimum of a quadratic | `jk_cleared`, `jk_endpoints`, `quad_endpoints` | B |
| 3887 | convergence beyond v = .26 | `conv_beyond`, `conv_zz` (on abs v < .3) | B, RayB |
| 3887 | 1.81v+1.63v²+.83v³ < 1 at .26 | `conv_check` | B |
| 3889 | (17.2), series and inequality | `eq17_2` | B |
| 3892-3897 | "Differentiation gives" the recurrence, z₀, z₁, zero for missing subscripts | `zz_ode`, `zi`, `zi_rec` | RayB, B |
| 3897 | table checks n = 2, 3 | `row3`, `row4` | Table |
| 3897 | z_(n-1) <= (d+j/R) z_(n-2), n >= 4 | `step_upper` | B |
| 3899-3902 | both inequalities of the display, by rows 5 and 6 | `step_lower` | B |
| 3904 | derivative of α₁ in λ is (1-v)Z | `b1_dl` | Lam |
| 3904 | coefficients of α₁ from degree two on below those at .6 | `al1_coef_le`, `coef_lam` | B, Lam |
| 3906-3909 | α₁' = ZP, -α₂' = -α₃' = Z(P/2+L), P, L | `angles_dv`, `Pf`, `Lf` | B, RayB |
| 3911 | P_i, their values and positivity | `P_coef` | B |
| 3911 | f_n and positivity | `f_coef` | B |
| 3913 | f_n - R f_(n-1) >= P_n-(R-h)P_(n-1) > 0, n >= 3 | `ff_ratio` | Coef2 |
| 3915 | .58, .63, .86, 1.14R > 4/3 | `P_consts` | B |
| 3915 | 1.14 f_n >= (1+1/n) f_(n-1), n >= 2 | `ff_114` | Coef2 |
| 3915 | coefficients of vα₁ at most those of 1.14α₁ | `neg_al2_coef` (last clause), `aco_114` | B, RayBound |
| 3917 | u < h for u = 1/3, λ/m | `u_lt_h` | B |
| 3917 | pairing; coefficient at least z_n(1-u/R) | `gg_mem`, `geom_coef` | Coef2, B |
| 3917 | row 7 gives coefficients of ZL >= 0 | `ZL_coef` | B |
| 3917 | constant coefficient of P/2+L, >= .395, concavity | `PL_const`, `PL0_concave`, `PL0_ends` | B |
| 3917 | linear coefficient, printed lower bound, > -.09 | `PL_linear` | B |
| 3917 | -α₂ nonnegative from degree two, dominates α₁/2 from three | `neg_al2_coef` | B |
| 3917 | (17.1) applies with Q | `Q_dominates` | B |
| 3919-3920 | .1708, .0838, .2994 | `three_values` | B |
| 3922 | cot α₁ = (t-XY)Z; derivative .26ZP; the angle bound of 9.4 | `cot_al1`, `al1_dx`, `delta_gt` | B, EndPt |
| 3922 | "Substitution gives .042" | `three_values` (last two clauses), `rayB_F` | B, Ch17 |
| 3924 | Bernstein coefficients in λ/.6, polynomial after the multiplier | `Row`, `bernS` | Table |
| 3928-3937 | rows 1 to 8, each with multiplier, degree and lower bound | `row1` ... `row8` | Table |
| 3940 | z₂, z₃ | `zz2`, `zz3` | Table |
| 3940 | replace (λ/.6)^i by C(ℓ,i)/C(n,i) in entry ℓ | `bern_monomial` | B |

Notes
- `eq17_1` takes the Taylor series on abs x < r for some r > 1, as in its use here (r = .3/.26). The text leaves this open.
- `.395` in the main proof is checked by clearing denominators; `PL0_concave` and `PL0_ends` add the printed reason.
