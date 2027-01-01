module

public import KeplerHand.Ch7B.Defs

/-! Chapter 7 ("The insertion"), Section 4 "A scalar inequality": the table of sixteen values.
`tab_i_j` is the printed lower bound for `V(h, θ)` in row `i`, column `j`, by direct substitution. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

theorem tab_1_1 : 317 / 1000 < insV 0.63 (-0.4) := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_1_2 : 37 / 1000 < insV 0.63 0.20 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_1_3 : 24 / 1000 < insV 0.63 0.44 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_1_4 : 63 / 1000 < insV 0.63 0.78 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_2_1 : 328 / 1000 < insV 0.70 (-0.4) := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_2_2 : 60 / 1000 < insV 0.70 0.20 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_2_3 : 34 / 1000 < insV 0.70 0.44 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_2_4 : 49 / 1000 < insV 0.70 0.78 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_3_1 : 341 / 1000 < insV 0.77 (-0.4) := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_3_2 : 101 / 1000 < insV 0.77 0.20 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_3_3 : 61 / 1000 < insV 0.77 0.44 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_3_4 : 44 / 1000 < insV 0.77 0.78 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_4_1 : 328 / 1000 < insV 0.834 (-0.4) := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_4_2 : 148 / 1000 < insV 0.834 0.20 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_4_3 : 102 / 1000 < insV 0.834 0.44 := by
  unfold insV Yh insQ circS circB; num_bound
theorem tab_4_4 : 53 / 1000 < insV 0.834 0.78 := by
  unfold insV Yh insQ circS circB; num_bound

end KeplerHand.Ch7B
