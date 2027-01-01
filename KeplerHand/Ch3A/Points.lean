module

public import KeplerHand.Contracts.Circle
public import KeplerHand.Numerics

/-! Chapter 3, "Why we can impose two contacts": the four tests of the cube-root curvature
`J_{1/3}/h` at `(h,x) = (.63,.28), (.63,.398), (.795,.586), (.70,.83)`. -/

@[expose] public section

namespace KeplerHand.Supported

theorem pt1 : curvJ (1/3) 0.63 0.28 ≤ 0.161 * (0.63 * (1 - 0.63 ^ 2)) := by
  unfold curvJ circB circS; num_bound
theorem pt2 : curvJ (1/3) 0.63 0.398 ≤ 0.375 * (0.63 * (1 - 0.63 ^ 2)) := by
  unfold curvJ circB circS; num_bound
theorem pt3 : 0.40 * (0.795 * (1 - 0.795 ^ 2)) ≤ curvJ (1/3) 0.795 0.586 := by
  unfold curvJ circB circS; num_bound
theorem pt4 : 1.09 * (0.70 * (1 - 0.70 ^ 2)) ≤ curvJ (1/3) 0.70 0.83 := by
  unfold curvJ circB circS; num_bound
end KeplerHand.Supported
