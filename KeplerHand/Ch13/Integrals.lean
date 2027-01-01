module

public import KeplerHand.Ch13.Lift

/-! Chapter 14: the two integral formulas for the chord error
`𝓙(P) = ((1-λ)P(0) + λP(h) - P(hλ)) / (λ(1-λ))`, as printed, for any `h`.
`Ch13/Lift.lean` uses them in the form of comparisons (`chord_const`, `chord_mul`, `chord_mono`).
Nothing depends on this file; added in review. -/

@[expose] public section

open intervalIntegral
namespace KeplerHand.Ax

/-- the chord error -/
noncomputable def chordJ (h : ℝ) (P : ℝ → ℝ) (l : ℝ) : ℝ :=
  ((1 - l) * P 0 + l * P h - P (h * l)) / (l * (1 - l))

/-- `𝓙(uP) = h² ∫₀¹ P'(u + z(h-u)) dz` -/
theorem chordJ_mul {P P1 : ℝ → ℝ} (hP : ∀ u, HasDerivAt P (P1 u) u) (hc : Continuous P1) {h l : ℝ}
    (h0 : 0 < l) (h1 : l < 1) :
    chordJ h (fun u => u * P u) l = h ^ 2 * ∫ z in (0:ℝ)..1, P1 (h * l + z * (h - h * l)) := by
  have l1 : (1 - l) ≠ 0 := by linarith
  have key : (h - h * l) * ∫ z in (0:ℝ)..1, P1 (h * l + z * (h - h * l)) = P h - P (h * l) := by
    rw [← integral_const_mul]
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun z => P (h * l + z * (h - h * l))) (f' := fun z => (h - h * l) * P1 (h * l + z * (h - h * l)))
      (fun z _ => ((hP _).comp z (((hasDerivAt_id z).mul_const (h - h * l)).const_add (h * l))).congr_deriv
        (by simp; ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [this]; congr 1 <;> congr 1 <;> ring
  generalize (∫ z in (0:ℝ)..1, P1 (h * l + z * (h - h * l))) = I at *
  unfold chordJ
  rw [div_eq_iff (mul_ne_zero h0.ne' l1)]
  linear_combination (-(h * l)) * key

/-- `𝓙(P) = h² ∬_{b,d ≥ 0, b+d ≤ 1} P''(h(bλ+d)) db dd`, as an iterated integral -/
theorem chordJ_eq {P P1 P2 : ℝ → ℝ} (hP : ∀ u, HasDerivAt P (P1 u) u) (hP1 : ∀ u, HasDerivAt P1 (P2 u) u)
    (hc : Continuous P2) {h l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    chordJ h P l = h ^ 2 * ∫ b in (0:ℝ)..1, ∫ d in (0:ℝ)..(1 - b), P2 (h * (b * l + d)) := by
  have l1 : (1 - l) ≠ 0 := by linarith
  have c1 : Continuous P1 := continuous_iff_continuousAt.2 fun u => (hP1 u).continuousAt
  have inner : ∀ b, h * ∫ d in (0:ℝ)..(1 - b), P2 (h * (b * l + d))
      = P1 (h - b * (h * (1 - l))) - P1 (b * (h * l)) := by
    intro b
    rw [← integral_const_mul]
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1 - b)
      (f := fun d => P1 (h * (b * l + d))) (f' := fun d => h * P2 (h * (b * l + d)))
      (fun d _ => ((hP1 _).comp d (((hasDerivAt_id d).const_add (b * l)).const_mul h)).congr_deriv
        (by simp; ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [this]; congr 1 <;> congr 1 <;> ring
  have o1 : h * (1 - l) * ∫ b in (0:ℝ)..1, P1 (h - b * (h * (1 - l))) = P h - P (h * l) := by
    rw [← integral_const_mul]
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun b => -P (h - b * (h * (1 - l)))) (f' := fun b => h * (1 - l) * P1 (h - b * (h * (1 - l))))
      (fun b _ => ((hP _).comp b (((hasDerivAt_id b).mul_const (h * (1 - l))).const_sub h)).neg.congr_deriv
        (by simp; ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [this, show h - 1 * (h * (1 - l)) = h * l by ring, show h - 0 * (h * (1 - l)) = h by ring]; ring
  have o2 : h * l * ∫ b in (0:ℝ)..1, P1 (b * (h * l)) = P (h * l) - P 0 := by
    rw [← integral_const_mul]
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun b => P (b * (h * l))) (f' := fun b => h * l * P1 (b * (h * l)))
      (fun b _ => ((hP _).comp b ((hasDerivAt_id b).mul_const (h * l))).congr_deriv
        (by simp; ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [this, one_mul, zero_mul]
  have e : h ^ 2 * ∫ b in (0:ℝ)..1, ∫ d in (0:ℝ)..(1 - b), P2 (h * (b * l + d))
      = h * ((∫ b in (0:ℝ)..1, P1 (h - b * (h * (1 - l)))) - ∫ b in (0:ℝ)..1, P1 (b * (h * l))) := by
    rw [pow_two, mul_assoc, ← integral_const_mul, ← integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [inner]
  rw [e]
  unfold chordJ
  rw [div_eq_iff (mul_ne_zero h0.ne' l1)]
  linear_combination (-l) * o1 + (1 - l) * o2

/-- `ChordErr` is the bound `𝓙(P) ≤ C` at `h = .26`, with the denominator cleared. -/
theorem chordErr_iff {P : ℝ → ℝ} {C : ℝ} :
    ChordErr P C ↔ ∀ l, 0 < l → l < 1 → chordJ 0.26 P l ≤ C := by
  constructor
  · intro H l h0 h1
    unfold chordJ
    rw [div_le_iff₀ (mul_pos h0 (sub_pos.2 h1))]
    linarith [H l h0.le h1.le]
  · intro H l h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp
    rcases h1.eq_or_lt with rfl | h1
    · simp
    have := H l h0 h1
    unfold chordJ at this
    rw [div_le_iff₀ (mul_pos h0 (sub_pos.2 h1))] at this
    linarith

end KeplerHand.Ax
