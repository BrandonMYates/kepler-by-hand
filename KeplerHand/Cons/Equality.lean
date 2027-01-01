module

public import KeplerHand.Cons.EqualityC
public import KeplerHand.Cons.Compact
public import KeplerHand.Cons.BarlowFacts

/-! Theorem 24.3 and Corollary F, from Theorem A (2), Theorem B and Theorem 24.2. Lemma 24.2 and the facts on
Barlow packings are proved in `Compact.lean` and `BarlowFacts.lean`. -/

@[expose] public section

namespace KeplerHand.Cons

theorem equalityA (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : EqualityA :=
  Equal.equalityA hA hB hT barlowDensity
theorem equalityB (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : EqualityB :=
  Equal.equalityB hA compact1 (compact2 hB hT)
theorem equalityC (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : EqualityC :=
  Equal.equalityC hA (equalityB hA hB hT) barlowFacts barlowCount compact1 (compact3 hB hT barlowFacts)
/-- **Theorem 24.3** -/
theorem equalityTheorem (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : EqualityTheorem :=
  ⟨equalityA hA hB hT, equalityB hA hB hT, equalityC hA hB hT⟩
/-- **Corollary F** -/
theorem corollaryF (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : CorollaryF :=
  Equal.corollaryF (equalityA hA hB hT) (equalityB hA hB hT)

end KeplerHand.Cons
