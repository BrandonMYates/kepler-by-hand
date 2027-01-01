module

public import KeplerHand.InnerSquare.Speed

/-! Chapter 11 (`SmallSquare.tex`): the first display (`∂α₁ = P`, `∂α₂ = Q`, `∂α₃ = -vP - tQ`) and what
it gives along the diagonal. `third_le` is "the third credit is zero" of "Moving to an axis".
`increments` integrates `.64 ≤ P, Q ≤ .95` and `∂α₃ ≥ -(P+Q)/2` over a diagonal step `e`. -/

@[expose] public section

namespace KeplerHand.InnerSquare
open Real

theorem incr_ge {f f' : ℝ → ℝ} {e c : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ Set.Icc 0 e, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Set.Icc 0 e, c ≤ f' x) :
    c * e ≤ f e - f 0 := by
  have hd : ∀ x ∈ Set.Icc 0 e, HasDerivAt (fun x => f x - c * x) (f' x - c) x := by
    intro x hx
    have := (h x hx).sub ((hasDerivAt_id' x).const_mul c)
    rwa [mul_one] at this
  have : MonotoneOn (fun x => f x - c * x) (Set.Icc 0 e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 e)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]
      linarith [hc x (Set.Ioo_subset_Icc_self hx)]
  have := this ⟨le_rfl, he⟩ ⟨he, le_rfl⟩ he
  simp only [mul_zero] at this; linarith

theorem incr_le {f f' : ℝ → ℝ} {e c : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ Set.Icc 0 e, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Set.Icc 0 e, f' x ≤ c) :
    f e - f 0 ≤ c * e := by
  have := incr_ge (f := fun x => -f x) (f' := fun x => -f' x) (c := -c) he
    (fun x hx => (h x hx).neg) (fun x hx => neg_le_neg (hc x hx))
  linarith

section
variable {t v T : ℝ} (t0 : 11 / 27 ≤ t) (t1 : t ≤ 1 / 2) (v0 : 11 / 27 ≤ v) (v1 : v ≤ 1 / 2)
  (T0 : 1 / 2 ≤ T) (T1 : T ≤ 63 / 100)
include t0 t1 v0 v1 T0 T1

/-- `.64 ≤ P ≤ .95` -/
theorem speed : 0.64 ≤ speedP t v T ∧ speedP t v T ≤ 0.95 :=
  ⟨speed_ge t0 t1 v0 v1 T0 T1, speed_le t0 t1 v0 v1 T0 T1⟩

omit T1 in
/-- the third angle has no credit -/
theorem third_le : ang T t v ≤ Astar := by
  unfold ang Astar
  apply Real.arccos_le_arccos
  have ht : 0 < 1 - t ^ 2 := by nlinarith
  have hv : 0 < 1 - v ^ 2 := by nlinarith
  rw [← sqrt_mul ht.le, le_div_iff₀ (by positivity)]
  have h1 : √((1 - t ^ 2) * (1 - v ^ 2)) ≤ 1 - t * v := by
    rw [sqrt_le_left (by nlinarith)]; nlinarith [sq_nonneg (t - v)]
  nlinarith
end

/-- The three increments along the diagonal from `(t + e, v + e)` to `(t, v)`. -/
theorem increments (hAD : AngDeriv) {t v T e : ℝ} (he : 0 ≤ e) (t0 : 11 / 27 ≤ t)
    (t1 : t + e ≤ 1 / 2) (v0 : 11 / 27 ≤ v) (v1 : v + e ≤ 1 / 2)
    (T0 : 1 / 2 ≤ T) (T1 : T ≤ 63 / 100) :
    (0.64 * e ≤ ang t v T - ang (t + e) (v + e) T ∧ ang t v T - ang (t + e) (v + e) T ≤ 0.95 * e) ∧
    (0.64 * e ≤ ang v T t - ang (v + e) T (t + e) ∧ ang v T t - ang (v + e) T (t + e) ≤ 0.95 * e) ∧
    0 ≤ (ang T t v - ang T (t + e) (v + e)) + ((ang t v T - ang (t + e) (v + e) T)
      + (ang v T t - ang (v + e) T (t + e))) / 2 := by
  set P : ℝ → ℝ := fun x => (1 - T - ((v + e - x) - (t + e - x)) * (v + e - x)) /
    ((1 - (v + e - x) ^ 2) * √(gramD (t + e - x) (v + e - x) T)) with hP
  set Q : ℝ → ℝ := fun x => (1 - T - ((t + e - x) - (v + e - x)) * (t + e - x)) /
    ((1 - (t + e - x) ^ 2) * √(gramD (v + e - x) (t + e - x) T)) with hQ
  have bd : ∀ x ∈ Set.Icc 0 e, 11 / 27 ≤ t + e - x ∧ t + e - x ≤ 1 / 2 ∧ 11 / 27 ≤ v + e - x ∧
      v + e - x ≤ 1 / 2 := by
    intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1], by linarith [hx.2], by linarith [hx.1]⟩
  have dl : ∀ c x : ℝ, HasDerivAt (fun x : ℝ => c - x) (-1) x := by
    intro c x; simpa using (hasDerivAt_id x).const_sub c
  have dT : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => T) 0 x := fun x => hasDerivAt_const _ _
  have sym : ∀ x, gramD (v + e - x) (t + e - x) T = gramD (t + e - x) (v + e - x) T := by
    intro x; unfold gramD; ring
  have g2 : ∀ x, gramD (v + e - x) T (t + e - x) = gramD (t + e - x) (v + e - x) T := by
    intro x; unfold gramD; ring
  have g3 : ∀ x, gramD T (t + e - x) (v + e - x) = gramD (t + e - x) (v + e - x) T := by
    intro x; unfold gramD; ring
  have nz : ∀ x ∈ Set.Icc 0 e, √(gramD (t + e - x) (v + e - x) T) ≠ 0 ∧ 1 - (t + e - x) ^ 2 ≠ 0 ∧
      1 - (v + e - x) ^ 2 ≠ 0 := by
    intro x hx
    obtain ⟨a, b, c, d⟩ := bd x hx
    refine ⟨(sqrt_pos.2 (tri a b c d T0 T1).pos).ne', ?_, ?_⟩ <;> nlinarith
  have d1 : ∀ x ∈ Set.Icc 0 e, HasDerivAt (fun x => ang (t + e - x) (v + e - x) T) (P x) x := by
    intro x hx
    obtain ⟨a, b, c, d⟩ := bd x hx
    obtain ⟨n1, n2, n3⟩ := nz x hx
    refine (hAD _ _ _ _ _ _ x (dl _ x) (dl _ x) (dT x) (tri a b c d T0 T1)).congr_deriv ?_
    simp only [hP]; field_simp; ring
  have d2 : ∀ x ∈ Set.Icc 0 e, HasDerivAt (fun x => ang (v + e - x) T (t + e - x)) (Q x) x := by
    intro x hx
    obtain ⟨a, b, c, d⟩ := bd x hx
    obtain ⟨n1, n2, n3⟩ := nz x hx
    refine (hAD _ _ _ _ _ _ x (dl _ x) (dT x) (dl _ x) (tri a b c d T0 T1).rot).congr_deriv ?_
    simp only [hQ, g2, sym]; field_simp; ring
  have d3 : ∀ x ∈ Set.Icc 0 e, HasDerivAt (fun x => ang T (t + e - x) (v + e - x))
      (-(v + e - x) * P x - (t + e - x) * Q x) x := by
    intro x hx
    obtain ⟨a, b, c, d⟩ := bd x hx
    obtain ⟨n1, n2, n3⟩ := nz x hx
    refine (hAD _ _ _ _ _ _ x (dT x) (dl _ x) (dl _ x) (tri a b c d T0 T1).rot.rot).congr_deriv ?_
    simp only [hP, hQ, g3, sym]; field_simp; ring
  have bP : ∀ x ∈ Set.Icc 0 e, 0.64 ≤ P x ∧ P x ≤ 0.95 := by
    intro x hx; obtain ⟨a, b, c, d⟩ := bd x hx; exact speed a b c d T0 T1
  have bQ : ∀ x ∈ Set.Icc 0 e, 0.64 ≤ Q x ∧ Q x ≤ 0.95 := by
    intro x hx; obtain ⟨a, b, c, d⟩ := bd x hx; exact speed c d a b T0 T1
  have r1 := incr_ge he d1 fun x hx => (bP x hx).1
  have r2 := incr_le he d1 fun x hx => (bP x hx).2
  have r3 := incr_ge he d2 fun x hx => (bQ x hx).1
  have r4 := incr_le he d2 fun x hx => (bQ x hx).2
  have r5 := incr_ge (c := 0) he
    (fun x hx => (d3 x hx).add (((d1 x hx).add (d2 x hx)).div_const 2)) (by
      intro x hx
      obtain ⟨a, b, c, d⟩ := bd x hx
      have p := (bP x hx).1; have q := (bQ x hx).1
      nlinarith [mul_nonneg (sub_nonneg.2 b) (by linarith : 0 ≤ Q x),
        mul_nonneg (sub_nonneg.2 d) (by linarith : 0 ≤ P x)])
  simp only [Pi.add_apply, add_sub_cancel_right, sub_zero, zero_mul] at r1 r2 r3 r4 r5
  exact ⟨⟨r1, r2⟩, ⟨r3, r4⟩, by linarith⟩

end KeplerHand.InnerSquare
