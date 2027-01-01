module

public import KeplerHand.Ch2C
public import KeplerHand.Ch2B
public import KeplerHand.Ch2TwoContacts
public import KeplerHand.Ch2Switch
public import KeplerHand.Ch2Angles
public import KeplerHand.Ch2ThreeContacts

/-! Chapter 2: Lemma "Triangle inequality" (4), without hypotheses. Section 3 is `Ch2.twoContacts`,
section 4 `threeContacts`, sections 5 and 6 `Ch2B.freeEdge'`, sections 7 and 8 `triangleIneq_of`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2

theorem threeContacts : ThreeContacts := threeContacts_of switchBounds angleSum7 angleOne8

/-- **Lemma (Triangle inequality)** of Chapter 2. -/
theorem triangleIneq : TriangleIneq := triangleIneq_of twoContacts threeContacts Ch2B.freeEdge'

end KeplerHand.Ch2C
