module

public import KeplerHand.Cons.Compact
public import KeplerHand.Cons.BarlowFacts

/-! Lemma 24.2 (`lem:compact`), third sentence, with the facts on Barlow packings filled in from
`BarlowFacts.lean`. Only Theorem B and Theorem 24.2 are left as hypotheses. -/

@[expose] public section

namespace KeplerHand.Cons

theorem compact3_of (hB : TheoremB) (hT : BarlowTheorem) : Compact3 := compact3 hB hT barlowFacts

end KeplerHand.Cons
