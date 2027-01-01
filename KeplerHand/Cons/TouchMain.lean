module

public import KeplerHand.Cons.TouchExposed
public import KeplerHand.Main

/-! **Corollary E** for unit balls, with no hypotheses. -/

@[expose] public section

namespace KeplerHand.Cons

theorem corollaryE1 : CorollaryE1 := corollaryE1_of_main main_thirteenBound finiteUnion

end KeplerHand.Cons
