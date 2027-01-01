module

public import KeplerHand.Cons.Thirteen
public import KeplerHand.Contracts.Cons

/-! Corollary 24.1 in the form of `Contracts/Cons.lean`. The proofs are in `Cons/Thirteen.lean`. -/

@[expose] public section

namespace KeplerHand.Cons

/-- **Corollary 24.1 (a).** -/
theorem cor1a (h13 : ThirteenBound) : Cor1a := by
  intro V hV v hv F hF hvF hc
  simpa only [dist_comm v] using thirteen_sum h13 hV hv F hF hvF hc

/-- **Corollary 24.1 (b).** -/
theorem cor1b (h13 : ThirteenBound) : Cor1b := by
  intro V hV v hv hc w hw hwv hd
  have hfin : (touching V v).Finite := Set.finite_of_ncard_ne_zero (by rw [hc]; norm_num)
  have hm : ∀ x, x ∈ hfin.toFinset ↔ x ∈ V ∧ dist v x = 2 := fun x => hfin.mem_toFinset
  rw [dist_comm]
  exact thirteenth_far h13 hV hv hfin.toFinset (fun x hx => ((hm x).1 hx).1)
    (by rw [← Set.ncard_eq_toFinset_card _ hfin, hc])
    (fun x hx => by rw [dist_comm]; exact ((hm x).1 hx).2) hw hwv fun h => hd ((hm w).1 h).2

end KeplerHand.Cons
