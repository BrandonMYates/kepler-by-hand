# Section 18, The geometric range and the extra lift (TeX lines 3996 to 4041)
Lean names without a file are in `KeplerHand/Ch18/Printed.lean`, namespace `KeplerHand.Ch18Printed`.
`Mixed` = `Ch18Mixed.lean` (namespace `Ch18`), `Long` = `Contracts/LongDefs.lean`, `Ch17` = files of Section 17.
Every item is proved as printed. Nothing is false. Axioms: propext, Classical.choice, Quot.sound.

| Line | Printed | Lean | Status |
|---|---|---|---|
| 3998 | what the section shows | | not a mathematical claim |
| 4004 | X = .5+.13s, Y = .5+.13b | `lX`, `lY` (Long) | definition |
| 4004 | v = X+Y-1, d = X-Y, g = 1-v | `dictionary` | proved |
| 4007 | K, c, λ = .6f, t = K-λg, p = 1-t | `lt` (Long), `dictionary` | proved |
| 4007 | α_i opposite t, X, Y | `dev` (Long) | definition |
| 4009 | the range of f includes the required geometry | `range_vec` (f in [0,1] with t = K-.6fg) | proved |
| 4009 | projection of the midpoint onto the span of the normal and the first vector | `projection` | proved, unit vectors |
| 4011 | (1+t)/2 >= h0^2 + ((X+Y)/2-h0^2)^2/(1-h0^2) | `midpoint_vec` (gives h0^2 < 1 too); on the dots `midpoint` (Mixed) | proved |
| 4013 | derivative g^2/(4(1-h0^2)^2) in h0^2 | `rhs_deriv`, `rhs_mono` | proved |
| 4015 | t >= -.2062+(.2062+v)^2/1.2062 | `at_63`, first part of `range_vec` | proved |
| 4015 | ... > K-.6g | `quadratic_gt`, second part of `range_vec` | proved |
| 4017 | positive leading term, negative discriminant | `quadratic` | proved |
| 4017 | the determinant stays positive, D > .175 | `det_gt`, `longDet` (Mixed) | proved |
| 4021 | a further lift occurs at vertex 3 in choice 2 | statement of Section 9 | context |
| 4023-4031 | the bound P_* (18.4), τ = .444 or .6 | `extraLift` (Mixed) | proved, with s3 >= 0 (the paper's data) |
| 4033 | α3' < 0 at fixed X | `angle3_deriv_neg` | proved |
| 4033 | first Y to X | `path_one` | proved |
| 4033 | then to .63 along path B | `path_two` | proved |
| 4035 | cos α3 at the corner | `corner_arg` (Mixed) | proved |
| 4037 | dα3/df at the corner | `corner_deriv` (Mixed) | proved |
| 4039 | (1+t)^2 D increases in t | `sqD_anti` (Mixed) | proved |
| 4039 | D > 1/6 there | `corner_D` | proved |
| 4039 | dD/dt = 2(.63^2-t) > -.022 there | `corner_dD`, `corner_dD_gt` | proved |
| 4039 | the angle is concave in f | `corner_concave` (Mixed) | proved |
| 4039 | the chord between the endpoints | `corner_chord` | proved |
| 4039 | A-.22 and A-.67 at f = 0, 1 | `corner_ends` | proved from the series |
| 4039 | cosine series, degree 18, at 1.23096-.22 | `cos18_zero` | proved, strict on both sides |
| 4039 | cosine series, degree 18, at 1.23096-.67 | `cos18_one` | proved, strict on both sides |
| 4039 | A < 1.23096 with degree 16 | `cos16`, `Astar_lt` | proved |
| 4028, 4039 | α3 >= A-.22-.45f | `liftAngle` (Mixed) | proved |
| 4041 | -.13 <= .5-X <= 0, .74 <= g <= 1 | `side_terms` | proved |

For the printed text vectors are used, and the series is the printed one.
