module

public import KeplerHand.VolSigns.Sum
public import KeplerHand.VolSigns.Dilate

/-! Formula (V) from the two signs and the list of cells. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real MeasureTheory

private theorem tau_pos : 0 < 4 * π - 20 * (3 * arccos (1 / 3) - π) := by
  have h5 : √5 < 2.24 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h5' : 0 ≤ √5 := Real.sqrt_nonneg _
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : cos (2 * (π / 5)) < 1 / 3 := by
    rw [Real.cos_two_mul, Real.cos_pi_div_five]; nlinarith
  have h : arccos (1 / 3) < 2 * (π / 5) := by
    rw [← Real.arccos_cos (x := 2 * (π / 5)) (by positivity) (by linarith [Real.pi_pos])]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc (by norm_num)
  linarith

theorem k_rel : 2 * π * k₁ - 12 * π * k₂ = 4 * √2 := by
  have h := tau_pos
  have hp := Real.pi_pos
  unfold k₁ k₂
  dsimp only
  generalize arccos (1 / 3) = A at *
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * π - 20 * (3 * A - π) := ⟨_, rfl⟩
  rw [← hT] at h ⊢
  rw [show A = (24 * π - T) / 60 by linarith]
  field_simp
  ring

theorem deficit_generic (hA : SignA4) (hG : GapBounds) (hT : TurnSign) {S : Finset V3}
    (hS : Separated (S : Set V3)) (C : Cells S) :
    4 * √2 * S.card + π * k₂ * ∑ v ∈ S, deficit S v ≤
      (volume (⋃ v ∈ S, Metric.ball v √2)).toReal := by
  have h1 := total_nonneg C hS hA hG hT
  rw [total_eq] at h1
  have h2 : ∑ v ∈ S, ∑ w ∈ S.erase v, K (dist v w) = 12 * k₂ * S.card - k₂ * ∑ v ∈ S, deficit S v := by
    have : ∀ v, ∑ w ∈ S.erase v, K (dist v w) = 12 * k₂ - k₂ * deficit S v := by
      intro v
      simp only [K_eq, ← Finset.mul_sum, deficit, dist_comm v]
      ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h2] at h1
  linear_combination h1 - (S.card : ℝ) * k_rel

theorem deficitOfSigns : DeficitOfSigns := fun hA hG hT hC =>
  of_generic fun S hS hg => by
    obtain ⟨C⟩ := hC S hS hg
    exact deficit_generic hA hG hT hS C

end Vol
end KeplerHand
