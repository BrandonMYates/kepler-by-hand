/-
Corollary 24.3 with Lemma 24.2 and Theorem 24.3 (c) filled in: what remains is Theorem A with (2), Theorem B and
Theorem 24.2.
-/
module

public import KeplerHand.Cons.Recurrent
public import KeplerHand.Cons.Equality

@[expose] public section

namespace KeplerHand.Cons

/-- **Corollary 24.3** from Theorems A, B and 24.2. -/
theorem corollary_recurrent (hA : TheoremA2) (hB : TheoremB) (hT : BarlowTheorem) : RecurrentTheorem :=
  recurrentTheorem (equalityC hA hB hT) (compact3 hB hT barlowFacts) fun _ hV => Equal.moving_le hA hV

end KeplerHand.Cons
