module

public import KeplerHand.Cons.TouchIso
public import KeplerHand.Cons.Exposed

/-! Corollary E with Lemma 24.1 and the isoperimetric inequality put in. -/

@[expose] public section

namespace KeplerHand.Cons

theorem corollaryE1_of_main (h13 : ThirteenBound) (hF : FiniteUnion) : CorollaryE1 :=
  corollaryE1_of_exposed h13 hF exposedArea

end KeplerHand.Cons
