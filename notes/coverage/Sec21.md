# Section 21, Proof of the neighbor bound (TeX lines 4205 to 4235)
`Mg` = Intro/Margins.lean.

| Printed | Lean | Status |
|---|---|---|
| Theorem: n-E <= 12, strict for n >= 13 | `neighborBound`, `neighborBound_strict` (Conclusion) | proved |
| n <= 12: twelve only with twelve zero lifts | `neighborBound_eq_iff` | proved |
| n >= 15: n-E < 11.991 | `harmonicBound` | proved |
| covering at n = 14 when E <= 2, then E > 2 | `Intro.covering_fourteen`, `fourteenBound` | proved |
| n = 13, E <= 1: every face has plane height above .63 | `Intro.covering_thirteen`, `IsHullTri.support` | proved |
| v_i.v_j <= c(...) <= .5+(u_i+u_j)/2 <= .63 | `Mg.dots` | proved |
| 2(.63)²-1 = -.2062 | `Mg.lower_dot` | proved |
| H at least two | `excessGeTwo` (Graph) | proved |
| H >= 5, H = 4, H = 3 excluded | `main_excessLeFour`, `main_excessFour`, `main_belt`, `main_rings`, `excessGeThreeImpossible` | proved |
| H = 2: (9.3) for every face, by regions | `main_twoGaps`, `shortScore_proved`, `main_nearScore`, `main_longScore`, `main_excessTwo` | proved |
| the 22 scores added, transfers cancel, G at each degree-five vertex | `Ch9.summation`, `Ch9.co_D` to `co_N`, `Ch9.sum_gamma` (Ch9A) | proved |
| .989304898 <= ΣM_v u_v <= 3.801300637U <= 3.801300637(.26) = .98833816562, contradiction | `Ch9.Printed.left4_ge`, `Mg.last_display`, `Mg.product` | proved |
| 21.1: finite set, ball of radius 1.76, the sum is at most twelve | `card_near_le`, `near_finite`, `center_sum_le` (CenterUse) | proved |
