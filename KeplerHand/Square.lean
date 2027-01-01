module

public import KeplerHand.FacePerm
public import KeplerHand.Contracts.Square
public import KeplerHand.Contracts.Ch9Short

/-! Chapter 9, section 7: assembly of the case of two dots at most one half. -/

@[expose] public section

namespace KeplerHand.Ch9

/-- the two axes, from sections 8 and 9 -/
theorem axisNonneg (hN : NearScore) (hL : LongScore) : AxisNonneg := by
  intro a b c x u hf hu hu' hx hx'
  rcases le_total x (5 / 54) with h | h
  · have ct : contact (1 + u) 1 = (1 + u) / 2 := by unfold contact; field_simp; ring
    have ct' : contact 1 (1 + u) = (1 + u) / 2 := by unfold contact; field_simp; ring
    have c1 : contact 1 1 = 1 / 2 := by norm_num [contact]
    constructor
    · refine hN a b c _ _ _ _ hf (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp [hu]
      · simp; linarith
      · simp [ct']
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, ct]; linarith
    · refine hN a b c _ _ _ _ hf (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp [hu]
      · simp; linarith
      · simp [ct]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, c1]; norm_num
  · have gp : 0 < 0.6 * (1 - u / 2) := by linarith
    set f := (x - 5 / 54) / (0.6 * (1 - u / 2)) with hf'
    have f0 : 0 ≤ f := div_nonneg (by linarith) gp.le
    have f1 : f ≤ 1 := (div_le_one gp).2 (by linarith)
    have fe : f * (0.6 * (1 - u / 2)) = x - 5 / 54 := div_mul_cancel₀ _ gp.ne'
    have ed : longDots (u / 0.26) 0 f = ![0.5 - x, (1 + u) / 2, 0.5] := by
      unfold longDots Long.lt Long.lX Long.lY
      congr 1
      · linear_combination -fe
      · congr 1
        · ring
        · congr 1; ring
    have l1 : longLift 1 (u / 0.26) 0 = ![u, 0, 0] := by
      simp only [longLift, Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; ring
    have l0 : longLift 0 (u / 0.26) 0 = ![0, 0, u] := by
      simp only [longLift, Matrix.cons_val_zero]; congr 2 <;> ring_nf
    have a0 : 0 ≤ u / 0.26 := by positivity
    have a1 : u / 0.26 + 0 ≤ 1 := by rw [add_zero, div_le_one (by norm_num)]; exact hu'
    have r1 := hL a b c 1 _ 0 f hf a0 le_rfl a1 f0 f1
    have r0 := hL a b c 0 _ 0 f hf a0 le_rfl a1 f0 f1
    rw [ed, l1] at r1; rw [ed, l0] at r0
    exact ⟨r1, r0⟩

theorem heightGe_swap {h a b c : ℝ} (H : HeightGe h a b c) : HeightGe h b a c := by
  unfold HeightGe gramD at *
  exact ⟨by linarith [H.1], by nlinarith [H.2]⟩

/-- `y = 0` -/
theorem axis_x (hA : AxisNonneg) {a b c : Lab} {x u : ℝ} (hf : IsFace a b c) (hu : 0 ≤ u)
    (hu' : u ≤ 0.26) (hx : 0 ≤ x) (hx' : x ≤ 5 / 54 + 0.6 * (1 - u / 2)) :
    0 ≤ score (face a b c) (sqDots x 0 u) (sqLift u) ∧
    0 ≤ score (face a b c) (sqDots x 0 u) (sqLift' u) := by
  -- interchange corners 2 and 3
  have hf' : IsFace a c b := isFace_rot (isFace_rot (isFace_swap hf))|> fun h => by
    revert hf; cases a <;> cases b <;> cases c <;> decide
  have sw : ∀ t₀ t₁ t₂ u₀ u₁ u₂ : ℝ, score (face a c b) ![t₀, t₂, t₁] ![u₀, u₂, u₁] =
      score (face a b c) ![t₀, t₁, t₂] ![u₀, u₁, u₂] := by
    intro t₀ t₁ t₂ u₀ u₁ u₂
    rw [← score_rot a c b, score_swap b c a, score_rot a b c]
  obtain ⟨h1, h2⟩ := hA a c b x u hf' hu hu' hx hx'
  rw [sw] at h1 h2
  unfold sqDots sqLift sqLift'
  rw [sub_zero]
  exact ⟨h1, h2⟩

/-- interchange of the first two corners -/
theorem score_sq_swap (a b c : Lab) (x y u : ℝ) :
    score (face b a c) (sqDots y x u) (sqLift' u) = score (face a b c) (sqDots x y u) (sqLift u) :=
  score_swap a b c _ _ _ _ _ _

/-- the inner square, both positions of the lift -/
theorem inner_nonneg (hI : InnerSquareMotion) (hA : AxisNonneg) {a b c : Lab} {x y u : ℝ}
    (hf : IsFace a b c) (hu : 0 ≤ u) (hu' : u ≤ 0.26) (hx : 0 ≤ x) (hx' : x ≤ 5 / 54)
    (hy : 0 ≤ y) (hy' : y ≤ 5 / 54) :
    0 ≤ score (face a b c) (sqDots x y u) (sqLift u) := by
  rcases le_total y x with h | h
  · refine le_trans ?_ (hI a b c x y u y hf hu hu' hx' hy' hy h le_rfl)
    rw [sub_self]
    exact (axis_x hA hf hu hu' (by linarith) (by linarith)).1
  · refine le_trans ?_ (hI a b c x y u x hf hu hu' hx' hy' hx le_rfl h)
    rw [sub_self, ← score_sq_swap]
    exact (axis_x hA (isFace_swap hf) hu hu' (by linarith) (by linarith)).2

/-- a strip, both positions of the lift -/
theorem strip_nonneg (hI : InnerSquareMotion) (hS : StripMotion) (hG : StripGap) (hA : AxisNonneg)
    {a b c : Lab} {x y u : ℝ} (hf : IsFace a b c) (hu : 0 ≤ u) (hu' : u ≤ 0.26)
    (hx : 5 / 54 ≤ x) (hx' : x ≤ 0.707) (hy : 0 ≤ y) (hy' : y ≤ 5 / 54)
    (hh : HeightGe 0.63 (0.5 - x) (0.5 - y) ((1 + u) / 2)) :
    0 ≤ score (face a b c) (sqDots x y u) (sqLift u) ∧
    0 ≤ score (face a b c) (sqDots x y u) (sqLift' u) := by
  have gap := hG x y u hu hu' hy hy' hx hx' hh
  rcases le_total y (x - 5 / 54) with h | h
  · obtain ⟨m1, m2⟩ := hS a b c x y u y hf hu hu' hx' hy' hy h le_rfl
    rw [sub_self] at m1 m2
    obtain ⟨n1, n2⟩ := axis_x hA hf hu hu' (by linarith : 0 ≤ x - y) gap
    exact ⟨n1.trans m1, n2.trans m2⟩
  · obtain ⟨m1, m2⟩ := hS a b c x y u (x - 5 / 54) hf hu hu' hx' hy' (by linarith) le_rfl h
    refine ⟨le_trans ?_ m1, le_trans ?_ m2⟩
    · exact inner_nonneg hI hA hf hu hu' (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [score_sq_swap]
      exact inner_nonneg hI hA (isFace_swap hf) hu hu' (by linarith) (by linarith) (by linarith)
        (by linarith)

theorem twoGapsNonneg (hI : InnerSquareMotion) (hS : StripMotion) (hG : StripGap)
    (hO : OuterSquareNonneg) (hN : NearScore) (hL : LongScore) : TwoGapsNonneg := by
  intro a b c x y u hf hu hu' hx hx' hy hy' hh
  have hA := axisNonneg hN hL
  rcases le_total x (5 / 54) with h | h <;> rcases le_total y (5 / 54) with k | k
  · exact inner_nonneg hI hA hf hu hu' hx h hy k
  · rw [← score_sq_swap]
    exact (strip_nonneg hI hS hG hA (isFace_swap hf) hu hu' k hy' hx h (heightGe_swap hh)).2
  · exact (strip_nonneg hI hS hG hA hf hu hu' h hx' hy k hh).1
  · exact hO a b c x y u hf hu hu' h hx' k hy'

end KeplerHand.Ch9
