module

public import KeplerHand.Ch9Short.Final
public import KeplerHand.Trig
public import KeplerHand.Ch9A.Lifts

/-! Chapter 9, Section 8 ("Three short sides and the nearby interval") with `short.tex` and `angle-bound.tex`.
The facts from the trigonometry library and the lift reduction (5) are plugged in here; the one hypothesis left
is the endpoint estimate at `t = 11/27` of Section 9 (`LongScoreAtK`, part Ch9Long). -/

@[expose] public section

namespace KeplerHand.Ch9

/-- (3) when all three dots are at least one half. -/
theorem shortScore_proved : ShortScore := shortScore angleRatio rratMono rratConcave
/-- (3) on the adjacent interval. -/
theorem nearScore_of_atK (hK : LongScoreAtK) : NearScore :=
  nearScore angleRatio rratMono rratConcave angDeriv₁ angDeriv₂ angDeriv₃ gramDeriv contactBounds
    contactSmall liftTwo hK

end KeplerHand.Ch9
