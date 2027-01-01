module

public import KeplerHand.Ch4B.ThreeMain
public import KeplerHand.Ch4B.Seven
public import KeplerHand.Ch4B.HighEdge
public import KeplerHand.Ch4A.FlipFacts

/-! Chapter 4, "Four units of excess": at excess four only the two hexagons (F9) occur. -/

@[expose] public section

namespace KeplerHand
open Finset SphereTri

theorem excessFourHexagon (hE : ExcessTwoIso) (hI : NoIndepThreeHull) (h7 : DegLeSeven)
    (h2 : NoTwoSevens) (hN : NoGoodSet) (hM : MarkedSet) (hs : ExcessFourSepThree) :
    ExcessFourHexagon := by
  intro p T hp hH hu he
  have hI := hI p T hp hH hu
  have h7 := h7 p T hp hH hu
  have h2 := h2 p T hp hH hu
  have hN := hN p T hp hH hu
  have hs := hs T he
  by_cases ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces →
      ({a, b, d} : Finset (Fin 13)) ∈ T.faces → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      5 ≤ T.deg c ∨ 5 ≤ T.deg d
  · -- otherwise some supported set has a large sum
    exfalso
    obtain ⟨S, hS, hg⟩ : ∃ S, IsSupported T S ∧ T.GoodSum S := by
      by_cases h3 : ∃ t, T.deg t = 3
      · obtain ⟨t, ht⟩ := h3
        exact Ch4B.three_good hs he hI ho ht
      push Not at h3
      by_cases hP : ∃ P, T.deg P = 7
      · obtain ⟨P, hP⟩ := hP
        exact Ch4B.seven_good (hs.flag h3) he hI ho hP
      push Not at hP
      have h6 : ∀ v, T.deg v ≤ 6 := fun v => by have := h7 v; have := hP v; omega
      obtain ⟨S, hS, hh, hl⟩ := hM T (by omega) (fun h => by omega) hI h7 h2 ho
      refine ⟨S, hS, ?_⟩
      by_cases hc : S.card ≤ 9
      · exact Ch4B.good_nine he hh hl hc
      -- all vertices of degree at least five lie in `S`: there are at most ten of them
      have hsum := Ch4B.sum_highs he hh hl
      have hdef : ∑ v, (5 - T.deg v) = 3 := by have := T.excess_add; omega
      have hlow : (univ.filter fun v => T.deg v < 5).card = 3 := by
        rw [card_filter, ← hdef]
        refine sum_congr rfl fun v _ => ?_
        have := T.three_le_deg v; have := h3 v
        split_ifs <;> omega
      have hsub : S ⊆ univ.filter fun v => ¬ T.deg v < 5 := fun v hv => by
        have := hl v hv; simp; omega
      have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin 13))) (fun v => T.deg v < 5)
      rw [hlow, card_univ, Fintype.card_fin] at hcard
      have heq := eq_of_subset_of_card_le hsub (by omega)
      refine ⟨by omega, .inr ⟨by rw [heq]; omega, h6, fun v hv => ?_⟩⟩
      rw [heq]; simp; omega
    exact hN S hS hg
  · push Not at ho
    obtain ⟨P, Q, X, Y, hX, hY, hXY, hP, hQ, dX, dY⟩ := ho
    exact Ch4B.high_edge hE he hI h2
      (canFlip_of_low hX hY hXY (by omega) (by omega) (by omega)) hP hQ (by omega) (by omega)

end KeplerHand
