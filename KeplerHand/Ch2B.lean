module

public import KeplerHand.Ch2B.Final
public import KeplerHand.Ch2Switch

/-! Part Ch2B: `Ch2.FreeEdge` (Chapter 2, sections 5 and 6), without hypotheses. -/

@[expose] public section

namespace KeplerHand.Ch2B

theorem freeEdge' : Ch2.FreeEdge := freeEdge Ch2.switchBounds

end KeplerHand.Ch2B
