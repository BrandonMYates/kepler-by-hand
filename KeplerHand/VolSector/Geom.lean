module

public import KeplerHand.Contracts.VolSector

/-! Chapter 23, section 3, "Which edges can be long?": length facts for a type 4 cell. -/

@[expose] public section

namespace KeplerHand.Vol

/-- The Gram determinant of three vectors is nonnegative. -/
theorem gram3 (u v w : V3) :
    0 ≤ inner ℝ u u * inner ℝ v v * inner ℝ w w + 2 * inner ℝ u v * inner ℝ v w * inner ℝ u w
      - inner ℝ u u * inner ℝ v w ^ 2 - inner ℝ v v * inner ℝ u w ^ 2
      - inner ℝ w w * inner ℝ u v ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  have := sq_nonneg (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
    + u 2 * (v 0 * w 1 - v 1 * w 0))
  nlinarith [this]

theorem dist_sq_center {c : ℝ} {o A B : V3} (hA : dist A o = c) (hB : dist B o = c) :
    dist A B ^ 2 = 2 * c ^ 2 - 2 * inner ℝ (A - o) (B - o) := by
  have h1 : ‖A - o‖ = c := by rw [← dist_eq_norm]; exact hA
  have h2 : ‖B - o‖ = c := by rw [← dist_eq_norm]; exact hB
  have : A - B = (A - o) - (B - o) := by abel
  rw [dist_eq_norm, this, norm_sub_sq_real, h1, h2]; ring

theorem rad2_mul (x p q : ℝ) (hx : x ≠ 0) :
    4 * x ^ 2 * rad2 x p q = 4 * x ^ 2 * p ^ 2 - (x ^ 2 + p ^ 2 - q ^ 2) ^ 2 := by
  unfold rad2 axial; field_simp; ring

/-- A triangle on a sphere of radius below `√2` is a `Corner`. -/
theorem corner_of_center {c : ℝ} {o A B C : V3} (hc : c < Real.sqrt 2) (hA : dist A o = c)
    (hB : dist B o = c) (hC : dist C o = c) (h1 : 2 ≤ dist A C) (h2 : 2 ≤ dist A B)
    (h3 : 2 ≤ dist B C) : Corner (dist A C) (dist A B) (dist B C) := by
  have c0 : 0 ≤ c := hA ▸ dist_nonneg
  have c2 : c ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have e1 := dist_sq_center hA hC
  have e2 := dist_sq_center hA hB
  have e3 := dist_sq_center hB hC
  have g := gram3 (A - o) (B - o) (C - o)
  have n : ∀ X : V3, dist X o = c → inner ℝ (X - o) (X - o) = c ^ 2 := fun X h => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h]
  rw [n A hA, n B hB, n C hC] at g
  set x := dist A C
  set p := dist A B
  set q := dist B C
  rw [show inner ℝ (A - o) (C - o) = c ^ 2 - x ^ 2 / 2 by linarith,
    show inner ℝ (A - o) (B - o) = c ^ 2 - p ^ 2 / 2 by linarith,
    show inner ℝ (B - o) (C - o) = c ^ 2 - q ^ 2 / 2 by linarith] at g
  have X : 4 ≤ x ^ 2 := by nlinarith
  have P : 4 ≤ p ^ 2 := by nlinarith
  have Q : 4 ≤ q ^ 2 := by nlinarith
  have hr := rad2_mul x p q (by linarith)
  have hpos : 0 < x ^ 2 * p ^ 2 * q ^ 2 := by positivity
  have key : x ^ 2 * (p ^ 2 * q ^ 2) ≤ c ^ 2 * (4 * x ^ 2 * rad2 x p q) := by
    rw [hr]; nlinarith [g]
  have R : 0 < rad2 x p q := by
    by_contra h
    have : c ^ 2 * (4 * x ^ 2 * rad2 x p q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h))
    nlinarith
  refine ⟨h2, h3, R, ?_⟩
  have : c ^ 2 * (4 * x ^ 2 * rad2 x p q) < 2 * (4 * x ^ 2 * rad2 x p q) :=
    mul_lt_mul_of_pos_right c2 (by positivity)
  have : x ^ 2 * (p ^ 2 * q ^ 2) < x ^ 2 * (8 * rad2 x p q) := by linarith
  exact lt_of_mul_lt_mul_left this (by positivity)

/-! ### Relabelling -/

theorem IsCell4.perm {A B C D : V3} (h : IsCell4 A B C D) :
    IsCell4 C B A D ∧ IsCell4 A D C B ∧ IsCell4 B A C D := by
  obtain ⟨i, ⟨s1, s2, s3, s4, s5, s6⟩, o, c, hc, a, b, d, e⟩ := h
  have re : ∀ (σ : Fin 4 → Fin 4), Function.Injective σ →
      AffineIndependent ℝ (![A, B, C, D] ∘ σ) := fun σ hσ => i.comp_embedding ⟨σ, hσ⟩
  refine ⟨⟨?_, ?_, o, c, hc, d, b, a, e⟩, ⟨?_, ?_, o, c, hc, a, e, d, b⟩,
    ⟨?_, ?_, o, c, hc, b, a, d, e⟩⟩
  · convert re ![2, 1, 0, 3] (by decide) using 1; funext k; fin_cases k <;> rfl
  · exact ⟨by rw [dist_comm]; exact s4, by rw [dist_comm]; exact s2, s6,
      by rw [dist_comm]; exact s1, s5, s3⟩
  · convert re ![0, 3, 2, 1] (by decide) using 1; funext k; fin_cases k <;> rfl
  · exact ⟨s3, s2, s1, by rw [dist_comm]; exact s6, by rw [dist_comm]; exact s5,
      by rw [dist_comm]; exact s4⟩
  · convert re ![1, 0, 2, 3] (by decide) using 1; funext k; fin_cases k <;> rfl
  · simp only [dist_comm B A]; exact ⟨s1, s4, s5, s2, s3, s6⟩

/-- exchange the ends of `x` -/
theorem TetLen.s1 {x p q a b z : ℝ} (h : TetLen x p q a b z) : TetLen x q p b a z := by
  obtain ⟨A, B, C, D, h, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨C, B, A, D, h.perm.1, by rw [dist_comm]; exact h1, by rw [dist_comm]; exact h3,
    by rw [dist_comm]; exact h2, h5, h4, h6⟩
/-- exchange the two other corners -/
theorem TetLen.s2 {x p q a b z : ℝ} (h : TetLen x p q a b z) : TetLen x a b p q z := by
  obtain ⟨A, B, C, D, h, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨A, D, C, B, h.perm.2.1, h1, h4, by rw [dist_comm]; exact h5, h2,
    by rw [dist_comm]; exact h3, by rw [dist_comm]; exact h6⟩
/-- exchange `A` and `B` -/
theorem TetLen.s3 {x p q a b z : ℝ} (h : TetLen x p q a b z) : TetLen q p x z b a := by
  obtain ⟨A, B, C, D, h, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨B, A, C, D, h.perm.2.2, h3, by rw [dist_comm]; exact h2, h1, h6, h5, h4⟩

/-! ### Lengths -/

theorem TetLen.corner {x p q a b z : ℝ} (h : TetLen x p q a b z) : Corner x p q := by
  obtain ⟨A, B, C, D, ⟨-, ⟨s1, s2, s3, s4, s5, s6⟩, o, c, hc, a, b, d, e⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact corner_of_center hc a b d s2 s1 s4
theorem TetLen.corner' {x p q a b z : ℝ} (h : TetLen x p q a b z) : Corner x a b := h.s2.corner

theorem TetLen.two_le {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    2 ≤ x ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ z := by
  obtain ⟨A, B, C, D, ⟨-, ⟨s1, s2, s3, s4, s5, s6⟩, -⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨s2, s1, s4, s3, s6, s5⟩

/-- `Σ s = 16 c² - |Σ u|²`, so the six squared lengths sum to less than `32`. -/
theorem TetLen.sum_lt {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    x ^ 2 + p ^ 2 + q ^ 2 + a ^ 2 + b ^ 2 + z ^ 2 < 32 := by
  obtain ⟨A, B, C, D, ⟨-, -, o, c, hc, hA, hB, hC, hD⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have c0 : 0 ≤ c := hA ▸ dist_nonneg
  have c2 : c ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have n : ∀ X : V3, dist X o = c → inner ℝ (X - o) (X - o) = c ^ 2 := fun X h => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h]
  have k : 0 ≤ inner ℝ ((A - o) + (B - o) + (C - o) + (D - o))
      ((A - o) + (B - o) + (C - o) + (D - o)) := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, n A hA, n B hB, n C hC, n D hD] at k
  rw [real_inner_comm (A - o) (B - o), real_inner_comm (A - o) (C - o),
    real_inner_comm (A - o) (D - o), real_inner_comm (B - o) (C - o),
    real_inner_comm (B - o) (D - o), real_inner_comm (C - o) (D - o)] at k
  rw [dist_sq_center hA hC, dist_sq_center hA hB, dist_sq_center hB hC, dist_sq_center hA hD,
    dist_sq_center hC hD, dist_sq_center hB hD]
  linarith

/-- Formula (trianglelong) for a face. -/
theorem Corner.long {x p q : ℝ} (hx : 2 ≤ x) (h : Corner x p q) :
    dd x ^ 2 + dd p ^ 2 + dd q ^ 2 + 2 * dd x * dd p * dd q < 1 := by
  obtain ⟨-, -, h0, h⟩ := h
  have hr := rad2_mul x p q (by linarith)
  have : x ^ 2 * (p ^ 2 * q ^ 2) < x ^ 2 * (8 * rad2 x p q) :=
    mul_lt_mul_of_pos_left h (by positivity)
  have e : x ^ 2 * (8 * rad2 x p q) = 2 * (4 * x ^ 2 * p ^ 2 - (x ^ 2 + p ^ 2 - q ^ 2) ^ 2) := by
    rw [← hr]; ring
  rw [e] at this
  unfold dd
  nlinarith

theorem triangleLong : TriangleLong := fun _ _ _ _ _ _ h => (h.corner.long h.two_le.1).le

theorem dd_nonneg {i : ℝ} (h : 2 ≤ i) : 0 ≤ dd i := by unfold dd; nlinarith

theorem Corner.sq_lt {x p q : ℝ} (hx : 2 ≤ x) (h : Corner x p q) :
    x ^ 2 < 8 ∧ p ^ 2 < 8 ∧ q ^ 2 < 8 := by
  have := h.long hx
  have a := dd_nonneg hx
  have b := dd_nonneg h.1
  have c := dd_nonneg h.2.1
  have d : 0 ≤ dd x * dd p * dd q := by positivity
  have k : ∀ i : ℝ, dd i ^ 2 < 1 → i ^ 2 < 8 := fun i hi => by
    have : dd i < 1 := by nlinarith
    unfold dd at this; linarith
  exact ⟨k _ (by nlinarith), k _ (by nlinarith), k _ (by nlinarith)⟩

theorem TetLen.sq_lt {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    x ^ 2 < 8 ∧ p ^ 2 < 8 ∧ q ^ 2 < 8 ∧ a ^ 2 < 8 ∧ b ^ 2 < 8 ∧ z ^ 2 < 8 := by
  have h2 := h.two_le
  have a := h.corner.sq_lt h2.1
  have b := h.corner'.sq_lt h2.1
  exact ⟨a.1, a.2.1, a.2.2, b.2.1, b.2.2,
    (h.s3.corner'.sq_lt h2.2.2.1).2.1⟩

end KeplerHand.Vol
