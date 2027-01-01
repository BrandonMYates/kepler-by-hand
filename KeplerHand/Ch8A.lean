module

public import KeplerHand.Ch8A.Final
public import KeplerHand.Ch8A.Below7
public import KeplerHand.HexHHM
public import KeplerHand.Ch2Angles
public import KeplerHand.Ch3B
public import KeplerHand.Ch2Local

/-! Chapter 8 (Hexagon.tex), complete.
`r2` is (R2), all rows; `rings` is the end of Section 1, that none of the three rings occurs.
They assume (S1) of Chapter 3; `ringsImpossible_proved` has no hypotheses. -/

@[expose] public section

namespace KeplerHand.Hex

theorem r2 (hS : Supported.S1) : R2 :=
  r2_final hS Ch3B.freeSideHHH6 Ch2.angleSum7 Ch2.angleOne8 hexBelow HexHHM.section3

theorem rings (hS : Supported.S1) : RingsImpossible := ringsImpossible (r2 hS)

/-- **Chapter 8**, no hypotheses. -/
theorem ringsImpossible_proved : RingsImpossible := rings (Ch3B.s1 Ch2C.triangleIneq)

end KeplerHand.Hex
