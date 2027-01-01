# Section 6, "Two choices of a supported triangle" (TeX lines 1621 to 1714)
Files in `KeplerHand/Ch6/`: [T] PrintedText, [L] Local, [P] Price, [X] Hex, [2] Hex2, [3] Hex3; [C] Contracts/Ch6.lean; [B] Ch3B/Right and Ch3B/FreeHH. Names are in `KeplerHand.Ch6` ([B]: `KeplerHand.Supported`).
"inside X": the step is made in the proof of X and has no name of its own. MISSING: nothing. No printed number fails; every table entry is the correct rounding upwards.

| Printed | Lean |
|---|---|
| the two graphs with four units of excess are excluded | `belt`, `excess_ne_four` (Ch6.lean) |
| `U <= .26`; height above `.63`; dots at most `.63` | hypotheses of `BeltImpossible`, `BeltLocal`; `HeightGe 0.63`, `Height63` |

## A second transfer inequality
| Printed | Lean |
|---|---|
| labels `H, F, L` of the marked face, the fourth vertex, the others | `l2a, l2b, l3a, l3b` (HexDefs), `Allowed` [C] |
| `W = w + su`; table of `w`, `s` | `W` [C] |
| price table, `.48 .763 .536 .763 .716 1.176 .798 .875` | `priceN` [C] (in thousandths) |
| edge coefficients of the fourteen-point proof on `LL, HL, FL`; of the supported-set proof on `HH` | `C` [C], `cedge_FL`, `cedge_LF` [L] |
| transfer `.325 (c(1+b,1+c) - t)`; `D_e >= 0` | `term` [C], `transfer_nonneg` [T] |
| signs opposite `L` and `H` | `sg` [C] |
| **(B1)** | `BeltLocal` [C], `beltLocal` [L] |
| `LLL, FLL` unchanged | inside `beltLocal` |
| `HLL`: the new term `u_H(.180 + .26(alpha_H - A))` | `hll_new_term` [T] |
| it is nonnegative by `alpha_H > .55` | `gainH` [L] |

### An angle cap suffices for HHL
| Printed | Lean |
|---|---|
| the gain `a(.233 - .26(Z-A)) + .03(c(1+b,1+c) - t)` | `hhl_gain` [T] |
| `Z <= 2`: both terms nonnegative | inside `gainL` [L] |
| each signed angle is at most the arccosine | `cos_sgn_ge` [L] |
| the arccosine is below `1.174` | `cap_value`, `sgn_cap` [L] |
| `t <= .63^2 + .6031 cos Z` | `cosine_rule_bound` [T] ; `.6031 = 1 - .63^2`: `two_caps` |
| the inequality to be checked | `capFn` [L] |
| it decreases | `capFn_anti` [L] |
| exceeds `.003` at `Z = 2.348` | `capFn_end` [L] ; `2.348 = 2(1.174)`: `two_caps` [T] |

### The stronger transfer for HHH
| Printed | Lean |
|---|---|
| only two contacts are needed; the resulting statement | `TwoContactsSuffice`, `freeSideHHH6` (Ch3B.lean), used in `beltLocal` |
| three contacts follow from (S1) | inside `beltLocal` |
| above the switch, the display `-1.46 - .26a + ... + .325(.75) < 0`, `a + 2y <= .26` | `above_switch` [T] ; the derivative and the monotonicity: `n_neg`, `VHH_anti` [B] |
| below the switch, (S3) with `.325` | `VHH_below` [B] |
| the constant term increases by `.077(a+2y) - .03(c - v)` | `constant_term_change` [T] |
| the slope decreases by `.03 F_0` | `slope_change` [T] |
| `c <= .5 + y` | `R0_poly_H` hypothesis `hk`, met in `VHH_H` [B] |
| `v >= a + y - 3ay`, `.707 - .61v <= F_0 <= .7072`, `sqrt2 F_0 >= 1 - v/2 - 1.325v^2`, `y <= v` | `right_position` [T] |
| `R_0^ >= .02494 + .12y + .37a^2` | `R0_poly_H` [B], second part |
| `-.02722 <= sigma^ <= .0303 - .117a + .0183v` | `sig_poly_H6` [B] |
| `.74(.0303 + .0183y) < .02494 + .12y` | `final_numbers` [T] |
| `.0086 + .60(.02722) = .024932 < .02494` | `final_numbers` [T] |
| both signs of `L` | `fin_H6` [B] |

## The two choices in the hexagon
| Printed | Lean |
|---|---|
| the names `S_0..S_5, P, Q, X, Y, D, M, E`; positions | labels `4..9, 0, 1, 2, 3, 10, 11, 12`; `Sv`, `belt_positions` [T] |
| the face description, `v = 2, 3`, indices modulo six | `beltFaces`, `beltFaces_two`, `beltFaces_three` [T]: they are `hex2Faces`, `hex3Faces` |
| the two markings, both allowed | `markings_allowed` [T] ; `al2a, al2b` [2], `al3a, al3b` [3] |
| each marks three sixes and one five | `markings_degrees` [T] |
| `Y_d`, `B_13` | `Y`, `B` |
| the `HH` transfers cancel | `co2a, co2b` [2], `co3a, co3b` [3] |
| the terms `-C_i b_i` sum to a nonpositive number | `Ch2.SphereSum`, used in `beltImpossible` [X] |
| `B_13 + .46(3Y_6 + Y_5) <= sum u_i M_i` | inside `beltImpossible` ; left sides `left2a, left2b, left3a, left3b` [X] |
| the left side over `.26` exceeds `3.940` | `lhs_gt` [X] |
| `.536d` ; `.716(d-3) + 2(.798) + .875 - .26Y_d` ; `.48d + .566k + .130r - .46Y_d` | `Mform` [X], derived in `price_isolated`, `price_marked`, `price_unmarked` [P], `M_eq` [X] |
| `k`, `r` | `kF`, `rF` [P] ; values `k2a .. r3b` [2, 3] |
| `r` faces with two marked neighbors, `2(k-r)` with one | `marked_face_counts` [T], `sum_nF` [P] |
| the table, 26 entries, rounded upwards | `tab2`, `tab3`, `mean2`, `mean3`, `table2_rounded`, `table3_rounded` [X] |
| the example, `(3,1)` and `(2,0)`: `2.40 + 2.5(.566) + .065 - .46Y_5 < 3.9391` | `mean_example` [X] |
| the averaged right side is at most `3.940U` | `averaged_right` [T] |
| a contradiction; both arrangements are excluded | `averaged`, `beltImpossible` [X] |
