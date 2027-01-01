module

public import KeplerHand.Ch7B.ScalarRows
public import KeplerHand.Ch7B.ScalarHeight

/-! Chapter 7 ("The insertion"), Section 4 "A scalar inequality": `V(h, θ) > 0`. The row bounds are
in `ScalarRows`, the bounds `V_hh ≤ 25, 34, 68` in `ScalarHeight`. -/

@[expose] public section

namespace KeplerHand.Ch7B

theorem scalarPos : ScalarPos :=
  scalarPos_of (fun _ a b => height1 a b) (fun _ a b => height2 a b) (fun _ a b => height3 a b)

end KeplerHand.Ch7B
