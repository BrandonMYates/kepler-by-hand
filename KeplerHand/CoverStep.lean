module

public import KeplerHand.Statements

/-! Chapter 1, passing down by one neighbor. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
namespace KeplerHand

theorem coverStep : CoverStep := by
  intro n p hp h v hv
  by_contra hne
  push Not at hne
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have key : ∀ i, 1 ≤ dist ((1.26 : ℝ) • v) (p i) := by
    intro i
    have h1 := hp.one_le i
    have hpos : 0 < ‖p i‖ := by linarith
    have h2 : ⟪v, p i⟫ ≤ 0.63 * ‖p i‖ := by
      have := hne i
      rw [dir, inner_smul_right, inv_mul_le_iff₀ hpos] at this
      linarith
    rw [dist_eq_norm, ← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      real_inner_sub_sub_self]
    simp only [inner_smul_left, inner_smul_right, hvv, conj_trivial, real_inner_self_eq_norm_sq]
    nlinarith
  have hq : IsLocal (Fin.cons ((1.26 : ℝ) • v) p : Fin (n + 1) → V3) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, norm_smul, hv]; norm_num
      · simpa using hp.one_le i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, norm_smul, hv]; norm_num
      · simpa using hp.le i
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using key j
      | succ i =>
        induction j using Fin.cases with
        | zero => rw [dist_comm]; simpa using key i
        | succ j => simpa using hp.sep i j (fun h => hij (by rw [h]))
  have hU := h _ hq
  have : U (Fin.cons ((1.26 : ℝ) • v) p : Fin (n + 1) → V3) = 0.26 + U p := by
    simp only [U, lift, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_smul, hv]
    norm_num
  linarith

end KeplerHand
