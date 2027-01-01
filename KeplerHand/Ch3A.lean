module

public import KeplerHand.Ch3A.NewS
public import KeplerHand.Ch3A.Easy
public import KeplerHand.Ch3A.Three
public import KeplerHand.Ch3A.Two

/-! Chapter 3 up to (S7a), and Lemma `newS` from (S1). The trigonometric contracts are
discharged. What is left as a hypothesis: Chapter 2's triangle inequality for the easy cases,
its formula (7) (`Ch2.AngleSum7`) for three contacts, and (S1) for `newS`. -/

@[expose] public section

namespace KeplerHand.Ch3A

theorem suppAngle : SuppAngle := KeplerHand.suppAngle angLower height63 contactSmall
theorem easyCases (h : Ch2.TriangleIneq) : Supported.EasyCases :=
  KeplerHand.easyCases h suppAngle
theorem threeContacts (h : Ch2.AngleSum7) : Supported.ThreeContacts :=
  KeplerHand.threeContacts h contactBounds contactSmall
theorem twoContactsSuffice : Supported.TwoContactsSuffice := Supported.twoContactsSuffice
theorem newS (h : Supported.S1) : NewS := KeplerHand.newS h

end KeplerHand.Ch3A
