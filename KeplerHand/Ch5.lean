module

public import KeplerHand.Ch5.DegThree
public import KeplerHand.Ch5.Inputs
public import KeplerHand.Ch5.RingExists
public import KeplerHand.Ch5.Positions
public import KeplerHand.Iso

/-! Chapter 5 (`Ring13.tex`). `excessThreeRings` is the lemma "The ring for three units of excess"
together with "Positions in the ring": first item `degThree'` (Ch5/DegThree.lean), second item
`Ch5.ringExists` (Ch5/RingExists.lean), positions `ringPositions` (Ch5/Positions.lean). -/

@[expose] public section

namespace KeplerHand

theorem excessThreeRings : ExcessThreeRings := by
  intro T hT hI
  by_cases h3 : ∃ v, T.deg v = 3
  · obtain ⟨v, hv⟩ := h3
    exact .inl (degThree' T hT v hv)
  · push Not at h3
    obtain ⟨x, A, r, s, hx, hr⟩ :=
      Ch5.ringExists noSepTriangle (fourCycleTwo (.inr rfl)) (ringCount (.inr rfl)) T hT hI h3
    refine .inr (ringPositions T x A r s ?_ hr hx)
    -- no separating triangle
    have h4 : ∀ v, 4 ≤ T.deg v := fun v => by have := T.three_le_deg v; have := h3 v; omega
    refine SphereTri.noSep_flag noSepTriangle (by simp) ⟨h4, ?_⟩
    have h1 := T.excess_add
    have : ∀ v, (5 - T.deg v) = if T.deg v = 4 then 1 else 0 := by
      intro v; have := h4 v; split_ifs <;> omega
    simp only [this] at h1
    rw [Finset.card_filter]
    omega

/-- At excess three a vertex of degree three gives the labeled insertion graph. -/
theorem iso_of_isInsertion {T : SphereTri 13} (hT : T.excess = 3) (h : IsInsertion T) :
    T.IsoTo insertionFaces := by
  obtain ⟨v, hv, -⟩ := h
  exact degThree' T hT v hv

end KeplerHand
