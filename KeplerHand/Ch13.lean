module

public import KeplerHand.Ch13.Lift

/-! Chapters 13 and 14: the contracts of `Contracts/Ch13.lean`. `AngDeriv` is a contract of part Trig. -/

@[expose] public section

namespace KeplerHand

theorem ch13_axisTable (hd : AngDeriv) : AxisTable := Ax.axisTable hd
theorem ch13_axisStart : AxisStart := Ax.axisStart
theorem ch14_liftTable (hd : AngDeriv) : LiftTable := Ax.liftTable hd

end KeplerHand
