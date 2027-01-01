module

public import KeplerHand.Contracts.VolDefs

/-! Contract of part VolSpoke: Lemma "Shortening the spokes" (Chapter 23, proof in section 6).
Parts (a) and (b) are `Vol.SpokesA`, `Vol.SpokesB` in `VolDefs.lean`; part (c) is here.
Lengths in the order `x p q a b z` of `VolDefs.lean`: `x = AC, p = AB, q = BC, a = AD, b = CD, z = BD`. -/

@[expose] public section

namespace KeplerHand.Vol

/-- Lemma (spokes)(c), sector `A₂`. The long edges are `x = AC` (the critical one, which carries the
angle) and `q = BC`; they meet at `C`. By (trianglelong) with two long edges `p < 2.422`.
Shortening the four short edges to `2` does not increase `G + η θ` for `0 ≤ η ≤ 0.05`
(the paper uses `η = 0` and `η = 0.05`). -/
def SpokesC : Prop := ∀ η x p q a b z : ℝ, 0 ≤ η → η ≤ 0.05 →
  2.463 ≤ x → x ≤ 2.651 → 2.463 ≤ q → q ≤ 2.726 → 2 ≤ p → p ≤ 2.422 →
  2 ≤ a → 2 ≤ b → 2 ≤ z → a ≤ 2.464 → b ≤ 2.464 → z ≤ 2.464 →
  tetG x 2 q 2 2 2 + η * dih x 2 q 2 2 2 ≤ tetG x p q a b z + η * dih x p q a b z

end KeplerHand.Vol
