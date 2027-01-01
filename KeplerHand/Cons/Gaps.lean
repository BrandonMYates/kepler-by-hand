module

public import KeplerHand.Contracts.Shell
public import KeplerHand.Hull.Angle

/-! Section 24: the gaps around a point (`gapsExist`), used by "Contacts at a point" and "Covering".
The points are written in polar coordinates about `x` and sorted by their angle. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Real
namespace KeplerHand

/-- Different angles in `(-π, π]`, in cyclic order, have positive gaps of sum `2π`. -/
theorem cyclic_gaps {k : ℕ} (θ : Fin (k + 2) → ℝ) (h1 : ∀ i, -π < θ i) (h2 : ∀ i, θ i ≤ π)
    (hinj : Function.Injective θ) : ∃ (σ : Equiv.Perm (Fin (k + 2))) (g : Fin (k + 2) → ℝ),
    (∀ i, 0 < g i) ∧ ∑ i, g i = 2 * π ∧ (∀ i, cos (g i) = cos (θ (σ i) - θ (σ (i + 1)))) ∧
    ∀ i, sin (g i) = sin (θ (σ (i + 1)) - θ (σ i)) := by
  classical
  set σ := Tuple.sort θ
  have hm : Monotone (θ ∘ σ) := Tuple.monotone_sort θ
  have hs : StrictMono (θ ∘ σ) := hm.strictMono_of_injective (hinj.comp σ.injective)
  refine ⟨σ, fun i => θ (σ (i + 1)) - θ (σ i) + if i = Fin.last (k + 1) then 2 * π else 0,
    fun i => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = Fin.last (k + 1)
    · simp only [hi, ite_true]
      have := h1 (σ (Fin.last (k + 1) + 1))
      have := h2 (σ (Fin.last (k + 1)))
      linarith
    · simp only [hi, ite_false]
      have h : i < i + 1 := Fin.lt_add_one_iff.2 (lt_of_le_of_ne (Fin.le_last i) hi)
      have := hs h
      simp only [Function.comp] at this
      linarith
  · have e : ∑ i, θ (σ (i + 1)) = ∑ i, θ (σ i) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 2))) (fun i => θ (σ i))
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e]
    simp
  · simp only
    split_ifs
    · rw [cos_add_two_pi, ← cos_neg, neg_sub]
    · rw [add_zero, ← cos_neg, neg_sub]
  · simp only
    split_ifs
    · rw [sin_add_two_pi]
    · rw [add_zero]

/-- The gaps around `x`, with the coordinates in a frame `e₁, e₂` perpendicular to `x`. -/
theorem gaps_frame {k : ℕ} {x e₁ e₂ : V3} {w : Fin (k + 2) → V3} (hx : ‖x‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (hc : ∀ i, ⟪x, w i⟫ ^ 2 < 1)
    (hne : ∀ i j, i ≠ j → angX ⟪x, w i⟫ ⟪x, w j⟫ ⟪w i, w j⟫ ≠ 0)
    (hfr : ∀ z : V3, z = ⟪x, z⟫ • x + ⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂) :
    ∃ (σ : Equiv.Perm (Fin (k + 2))) (g : Fin (k + 2) → ℝ), (∀ i, 0 < g i) ∧
    ∑ i, g i = 2 * π ∧ (∀ i, cos (g i) =
      (⟪w (σ i), w (σ (i + 1))⟫ - ⟪x, w (σ i)⟫ * ⟪x, w (σ (i + 1))⟫) /
        √((1 - ⟪x, w (σ i)⟫ ^ 2) * (1 - ⟪x, w (σ (i + 1))⟫ ^ 2))) ∧
    ∀ i, √((1 - ⟪x, w (σ i)⟫ ^ 2) * (1 - ⟪x, w (σ (i + 1))⟫ ^ 2)) * sin (g i) =
      ⟪e₁, w (σ i)⟫ * ⟪e₂, w (σ (i + 1))⟫ - ⟪e₂, w (σ i)⟫ * ⟪e₁, w (σ (i + 1))⟫ := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set z : Fin (k + 2) → ℂ := fun i => ⟨⟪e₁, w i⟫, ⟪e₂, w i⟫⟩ with hz
  have inn : ∀ i j, ⟪w i, w j⟫ = ⟪x, w i⟫ * ⟪x, w j⟫ + (⟪e₁, w i⟫ * ⟪e₁, w j⟫ +
      ⟪e₂, w i⟫ * ⟪e₂, w j⟫) := by
    intro i j
    conv_lhs => rw [hfr (w j)]
    simp only [inner_add_right, inner_smul_right]
    rw [real_inner_comm x (w i), real_inner_comm e₁ (w i), real_inner_comm e₂ (w i)]
    ring
  have nz : ∀ i, ‖z i‖ = √(1 - ⟪x, w i⟫ ^ 2) := by
    intro i
    have h := inn i i
    rw [real_inner_self_eq_norm_sq, hw i] at h
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [hz]
    linarith
  have key : ∀ i j, ⟪w i, w j⟫ - ⟪x, w i⟫ * ⟪x, w j⟫ =
      √((1 - ⟪x, w i⟫ ^ 2) * (1 - ⟪x, w j⟫ ^ 2)) * cos (Complex.arg (z i) - Complex.arg (z j)) := by
    intro i j
    rw [inn i j, sqrt_mul (by linarith [hc i]), ← nz i, ← nz j, cos_sub]
    have a1 := Complex.norm_mul_cos_arg (z i)
    have a2 := Complex.norm_mul_sin_arg (z i)
    have b1 := Complex.norm_mul_cos_arg (z j)
    have b2 := Complex.norm_mul_sin_arg (z j)
    have e : ⟪x, w i⟫ * ⟪x, w j⟫ + (⟪e₁, w i⟫ * ⟪e₁, w j⟫ + ⟪e₂, w i⟫ * ⟪e₂, w j⟫) -
      ⟪x, w i⟫ * ⟪x, w j⟫ = (z i).re * (z j).re + (z i).im * (z j).im := by simp only [hz]; ring
    rw [e, ← a1, ← a2, ← b1, ← b2]; ring
  have pos : ∀ i j, 0 < √((1 - ⟪x, w i⟫ ^ 2) * (1 - ⟪x, w j⟫ ^ 2)) := fun i j =>
    sqrt_pos.2 (mul_pos (by linarith [hc i]) (by linarith [hc j]))
  obtain ⟨σ, g, g1, g2, g3, g4⟩ := cyclic_gaps (fun i => Complex.arg (z i))
    (fun i => Complex.neg_pi_lt_arg _) (fun i => Complex.arg_le_pi _) (by
      intro i j hij
      by_contra hn
      apply hne i j hn
      simp only at hij
      unfold angX
      rw [key i j, hij, sub_self, cos_zero, mul_one, div_self (pos i j).ne', arccos_one])
  refine ⟨σ, g, g1, g2, fun i => ?_, fun i => ?_⟩
  · rw [g3 i, key, mul_div_cancel_left₀ _ (pos _ _).ne']
  · rw [g4 i, sqrt_mul (by linarith [hc (σ i)]), ← nz, ← nz, sin_sub]
    have a1 := Complex.norm_mul_cos_arg (z (σ i))
    have a2 := Complex.norm_mul_sin_arg (z (σ i))
    have b1 := Complex.norm_mul_cos_arg (z (σ (i + 1)))
    have b2 := Complex.norm_mul_sin_arg (z (σ (i + 1)))
    have e : ⟪e₁, w (σ i)⟫ * ⟪e₂, w (σ (i + 1))⟫ - ⟪e₂, w (σ i)⟫ * ⟪e₁, w (σ (i + 1))⟫ =
      (z (σ i)).re * (z (σ (i + 1))).im - (z (σ i)).im * (z (σ (i + 1))).re := by simp only [hz]
    rw [e, ← a1, ← a2, ← b1, ← b2]; ring

theorem gapsExist : GapsExist := by
  intro k x w hx hw hc hne
  obtain ⟨e₁, e₂, -, -, -, -, -, hfr⟩ := Hull.exists_frame x hx
  obtain ⟨σ, g, g1, g2, g3, -⟩ := gaps_frame hx hw hc hne hfr
  exact ⟨σ, g, g1, g2, g3⟩

/-- A positive gap is at least any angle in `[0, π]` whose cosine is at least that of the gap. -/
theorem gap_ge {g α : ℝ} (hg : 0 < g) (hα : α ≤ π) (h : cos g ≤ cos α) : α ≤ g := by
  by_contra hlt
  push Not at hlt
  have := cos_lt_cos_of_nonneg_of_le_pi hg.le hα hlt
  linarith

end KeplerHand
