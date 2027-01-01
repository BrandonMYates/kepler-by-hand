# Abstract and introduction (TeX lines 47 to 190)
Files: `Intro/Printed.lean` (namespace `KeplerHand.Intro`) unless another file is named. Every number printed about the paper's own proof holds.
Only propext, Classical.choice, Quot.sound.

| Line | Printed | Lean | Status |
|---|---|---|---|
| 48 | abstract: the bounds, the deficits, twelve at distance 2, 6n-1.383 n^(2/3), λ >= √2-1 | as Theorems A, B, Corollaries C to F below | proved there |
| 65-69 | D_v and [x]_+ | `deficit` (Statements), as printed: `deficit_printed` | proved |
| 70 | counts fully at 2, not at all from 2.52, linear between | `weight_two`, `weight_far`, `weight_linear` | proved |
| 72-82 | Theorem A, (1), (2) | `Intro.theoremA`; `theoremA1`, `theoremA2` in Cons/Density | proved |
| 78 | .06471751 < k_2 < .06471752 | `Vol.k₂_bounds` (VolSigns/Score) | proved |
| 84 | all lengths halved, v at the origin | `weight_halved`, `deficit_nonneg` (Conclusion) | proved |
| 86-92 | Theorem B, (3), and equality | `weightedNeighborBound`, `weightedNeighborBound_eq_iff` (Equality); `theoremB` in Cons/Density | proved |
| 96-102 | Corollary C, (4π/3)/(4√2) = π/√18, covolume 4√2 | `density_const`; `corollaryC` in Cons/Density; `abs_det_L` (Density) | proved |
| 104-114 | λ-truncated density, Corollary D | Contracts/Cons, `corollaryD` in Cons/Truncated | proved |
| 116 | √2-1 = .4142... | `sqrt_two_sub_one` | proved |
| 120-126 | Corollaries E, F | `corollaryE` in Cons/Truncated, `corollaryF_printed` in Cons/CorollaryFPrinted | proved |
| 128, 132 | .926, .7797, .773055 | literature | out of scope |
| 132 | π/√18 = .74048... | `density_digits` | proved |
| 136 | Liu's constants .035, .10553 | literature | out of scope |
| 138 | distances vary by up to 26 percent | `percent` | proved |
| 144 | p_i = (1+u_i)v_i | `lift`, `dir` (Defs) | definitions |
| 144 | a lift costs u_i/.26 of a contact | `lift_cost` | proved |
| 144 | total lift at least .26(n-12) | `total_lift` (an equivalence with the neighbor bound) | proved |
| 144 | A_* is the angle of the equilateral triangle of side π/3 | `equilateral` | proved |
| 146-180 | Figure 1: G = 2π-5A_* ≃ 7.36°, Y_6 = 6A_*-2π ≃ 63.17° | `figure_G`, `figure_Y6` (within half a unit of the last digit) | proved |
| 182 | the deviations sum to -Y_d = 2π-dA_* | `deviations` | proved |
| 182 | deleting edges on cycles, vertices minus edges plus faces is two | `euler` | the formula is proved; the argument differs, see DIFFERENCES.md |
| 182 | 2n-4 faces, degree sum 6n-12 | `three_faces`, `face_count`, `degree_sum` | proved |
| 184 | H = Σ[d_i-5]_+ = n-12+Σ[5-d_i]_+ | `degree_excess` | proved |
| 186 | outline of the first half | the sections themselves | pointer |
| 188 | score zero for the regular tetrahedron and a quarter of the octahedron | `Vol.score_tetrahedron`, `Vol.score_octahedron` | proved |

## Reading the arithmetic
| Printed | Lean | Status |
|---|---|---|
| lower endpoints for positive terms, upper for subtracted ones | `rounded` | proved |
| basis C(d,j) x^j (1-x)^(d-j), nonnegative, sum one | `bern`, `bern_nonneg`, `bern_sum` | proved |
| coefficient of x^i at index j is C(j,i)/C(d,i) for j >= i, else zero | `bern_monomial` | proved |
| so nonnegative coefficients suffice on [0,1] | `bern_positive` | proved |
| π/4 = 4 arctan(1/5) - arctan(1/239) | `machin` | proved |
| A_* = 2 arctan(1/√2) | `astar_arctan` | proved |
| arctan t = 2 arctan(t/(1+√(1+t²))) | `arctan_half` | proved |
| brings \|t\| below .2 | `below_fifth` (three steps, every t), `below_fifth_two` (two steps, \|t\| <= 1) | proved |
| consecutive sums through degrees 23 and 25 | `degrees`, `arctan_enclosure`, `arctan_enclosure_neg`, `arctan_width` (width below 10⁻¹⁸) | proved |
| roots bracketed by powers | `root_bracket` | proved |
| constants enclosed in Section 9.4 | `PaperConst.astar`, `PaperConst.pi`, `PaperConst.sqrtTwo` (Numerics/Paper) | proved |
