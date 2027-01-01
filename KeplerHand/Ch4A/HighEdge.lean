module

public import KeplerHand.Ch4A.Failure
public import KeplerHand.Ch4A.HighEdgeText
public import KeplerHand.Contracts.Ch4AText

/-! Chapter 4, "Five units of excess", the graph part: the count of the marked set, and the cases
put together. -/

@[expose] public section

namespace KeplerHand
open SphereTri Ch4A Ch4B

/-- At excess five any set with all high and no low vertices has a large sum. -/
theorem goodSum_five {T : SphereTri 13} (h5 : T.excess = 5) {S : Finset (Fin 13)}
    (h1 : ∀ v, 6 ≤ T.deg v → v ∈ S) (h2 : ∀ v ∈ S, 5 ≤ T.deg v) : T.GoodSum S := by
  have e : ∑ v ∈ S, T.deg v = 5 * S.card + 5 := by
    have e1 : T.excess = ∑ v ∈ S, (T.deg v - 5) := by
      unfold SphereTri.excess
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
      have := mt (h1 v) hv; omega
    have e2 : ∑ v ∈ S, T.deg v = ∑ v ∈ S, ((T.deg v - 5) + 5) :=
      Finset.sum_congr rfl fun v hv => by have := h2 v hv; omega
    rw [e2, Finset.sum_add_distrib, ← e1, h5, Finset.sum_const, smul_eq_mul]; ring
  have : S.card ≤ 13 := by simpa using Finset.card_le_univ S
  unfold SphereTri.GoodSum
  rw [e]
  exact ⟨by omega, .inl (by omega)⟩

/-- "Five units of excess", the graph part: a supported set of large sum, or a set with one defect
to which the third row of the table for `Z(S)` applies. -/
theorem excessFive_cases (h2 : ExcessGeTwo) (hE : ExcessTwoIso) (hR : ExcessThreeRings)
    (hN : ExcessFiveNoThree) {T : SphereTri 13} (h5 : T.excess = 5) (hs : ∀ v, T.deg v ≤ 7)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) (hI : T.NoIndepThree) :
    (∃ S, IsSupported T S ∧ T.GoodSum S) ∨
      ∃ S a b, SupportedBut T S a b ∧ 5 * Y 6 + 5 * Y 5 ≤ Zsum T S := by
  by_cases ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces →
      ({a, b, d} : Finset (Fin 13)) ∈ T.faces → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d
  · by_cases h3 : ∃ v, T.deg v = 3
    · obtain ⟨S, hS, h3, h4⟩ := markedSet h2 hE hR T h5.le (fun _ => h3) hI hs h7 ho
      exact .inl ⟨S, hS, goodSum_five h5 h3 h4⟩
    · push Not at h3
      exact .inl (hN T h5 h3 hs h7 hI ho)
  · push Not at ho
    obtain ⟨a, b, c, d, hc, hd, hcd, ha, hb, dc, dd⟩ := ho
    exact highEdge_text hR h5 hI hs h7 hc hd hcd ha hb (by omega) (by omega)

end KeplerHand
