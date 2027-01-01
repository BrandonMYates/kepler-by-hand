module

public import KeplerHand.Contracts.Hexagon
public import KeplerHand.Contracts.Trig
public import KeplerHand.Contracts.Ch2Angles
public import KeplerHand.Ch3A.Three

/-! Chapter 8, Section 2, "Three contacts for HMX". The order of the labels is `X, H, M` with lifts
`a, b, c`. Formulas (7), (8) of Chapter 2 are `Ch2.AngleSum7`, `Ch2.AngleOne8`. -/

@[expose] public section

open Real
namespace KeplerHand

namespace Hex
open Supported (Lifts Adm)
open Lab

/-- `A_i` of Section 2, from the price, the weight and the sum of the weights -/
noncomputable def Ai (p w w₀ : ℝ) : ℝ := p + √2 / 3 * (2 * w - w₀)
/-- `B_i`, with `r = w - .59` and `r'` the sum of the two other `r_j` -/
noncomputable def Bi (s r r' : ℝ) : ℝ := -0.08 * 0.59 + √2 / 3 * s + 0.5 * r - 0.383 * r'
/-- `C*_ij` -/
noncomputable def Cstar (ri rj si sj : ℝ) : ℝ :=
  0.62 * 0.59 - 0.88 * (ri + rj + 0.26 * max si sj) - √2 / 3 * (si + sj) - 0.383 * 0.26 * max si sj

/-- The displayed lower bound of (R2) at three contacts, for any weights above `.59`. `x y z` stand
for the angles minus `A_*`. -/
theorem three_quadratic {a b c x y z p₁ p₂ p₃ w₁ w₂ w₃ s₁ s₂ s₃ ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26)
    (w1 : 0.59 ≤ w₁) (w2 : 0.59 ≤ w₂) (w3 : 0.59 ≤ w₃) (s1 : 0 ≤ s₁) (s2 : 0 ≤ s₂) (s3 : 0 ≤ s₃)
    (h7 : -ρ * (a + b + c) - 0.08 * (a ^ 2 + b ^ 2 + c ^ 2) + 0.62 * (a * b + b * c + c * a) ≤
      x + y + z)
    (hx : ρ * a + 0.5 * a ^ 2 - (ρ * b + 0.383 * b ^ 2 + 0.88 * (a * b))
      - (ρ * c + 0.383 * c ^ 2 + 0.88 * (a * c)) ≤ x)
    (hy : ρ * b + 0.5 * b ^ 2 - (ρ * c + 0.383 * c ^ 2 + 0.88 * (b * c))
      - (ρ * a + 0.383 * a ^ 2 + 0.88 * (b * a)) ≤ y)
    (hz : ρ * c + 0.5 * c ^ 2 - (ρ * a + 0.383 * a ^ 2 + 0.88 * (c * a))
      - (ρ * b + 0.383 * b ^ 2 + 0.88 * (c * b)) ≤ z) :
    (p₁ + ρ * (2 * w₁ - (w₁ + w₂ + w₃))) * a + (p₂ + ρ * (2 * w₂ - (w₁ + w₂ + w₃))) * b
      + (p₃ + ρ * (2 * w₃ - (w₁ + w₂ + w₃))) * c
      + (-0.08 * 0.59 + ρ * s₁ + 0.5 * (w₁ - 0.59) - 0.383 * ((w₂ - 0.59) + (w₃ - 0.59))) * a ^ 2
      + (-0.08 * 0.59 + ρ * s₂ + 0.5 * (w₂ - 0.59) - 0.383 * ((w₃ - 0.59) + (w₁ - 0.59))) * b ^ 2
      + (-0.08 * 0.59 + ρ * s₃ + 0.5 * (w₃ - 0.59) - 0.383 * ((w₁ - 0.59) + (w₂ - 0.59))) * c ^ 2
      + 1 / 2 * s₁ * a ^ 3 + 1 / 2 * s₂ * b ^ 3 + 1 / 2 * s₃ * c ^ 3
      + (0.62 * 0.59 - 0.88 * ((w₁ - 0.59) + (w₂ - 0.59) + 0.26 * max s₁ s₂) - ρ * (s₁ + s₂)
          - 0.383 * 0.26 * max s₁ s₂) * (a * b)
      + (0.62 * 0.59 - 0.88 * ((w₁ - 0.59) + (w₃ - 0.59) + 0.26 * max s₁ s₃) - ρ * (s₁ + s₃)
          - 0.383 * 0.26 * max s₁ s₃) * (a * c)
      + (0.62 * 0.59 - 0.88 * ((w₂ - 0.59) + (w₃ - 0.59) + 0.26 * max s₂ s₃) - ρ * (s₂ + s₃)
          - 0.383 * 0.26 * max s₂ s₃) * (b * c) ≤
    (w₁ + s₁ * a) * x + p₁ * a + ((w₂ + s₂ * b) * y + p₂ * b) + ((w₃ + s₃ * c) * z + p₃ * c) := by
  -- the mixed cubic losses of one pair
  have cub : ∀ {u v s t : ℝ}, 0 ≤ u → 0 ≤ v → u + v ≤ 0.26 → 0 ≤ s → 0 ≤ t →
      0 ≤ (0.26 * max s t - (s * u + t * v)) * (u * v) ∧
      0 ≤ (0.26 * max s t - (s * v + t * u)) * (u * v) := by
    intro u v s t hu hv h hs ht
    have hm : 0 ≤ max s t := hs.trans (le_max_left _ _)
    have m1 := mul_nonneg hu (sub_nonneg.2 (le_max_left s t))
    have m2 := mul_nonneg hv (sub_nonneg.2 (le_max_right s t))
    have m3 := mul_nonneg hv (sub_nonneg.2 (le_max_left s t))
    have m4 := mul_nonneg hu (sub_nonneg.2 (le_max_right s t))
    have m5 := mul_nonneg hm (sub_nonneg.2 h)
    exact ⟨mul_nonneg (by linarith) (mul_nonneg hu hv), mul_nonneg (by linarith) (mul_nonneg hu hv)⟩
  obtain ⟨c1, c1'⟩ := cub ha hb (by linarith) s1 s2
  obtain ⟨c2, c2'⟩ := cub ha hc (by linarith) s1 s3
  obtain ⟨c3, c3'⟩ := cub hb hc (by linarith) s2 s3
  have e1 := mul_le_mul_of_nonneg_left hx
    (add_nonneg (sub_nonneg.2 w1) (mul_nonneg s1 ha))
  have e2 := mul_le_mul_of_nonneg_left hy
    (add_nonneg (sub_nonneg.2 w2) (mul_nonneg s2 hb))
  have e3 := mul_le_mul_of_nonneg_left hz
    (add_nonneg (sub_nonneg.2 w3) (mul_nonneg s3 hc))
  linear_combination 0.59 * h7 + e1 + e2 + e3 + 0.88 * c1 + 0.383 * c1' + 0.88 * c2 + 0.383 * c2'
    + 0.88 * c3 + 0.383 * c3'

/-- the numerical values of the coefficients in the order `X, H, M` -/
theorem three_values :
    0.067 < Ai 0.94 0.59 3.03 ∧ 0.838 < Ai 0.89 1.46 3.03 ∧ 0.460 < Ai 0.965 0.98 3.03 ∧
    -0.082 < Bi 0.95 0 (0.87 + 0.39) ∧ 0 < Bi 0.26 0.87 (0.39 + 0) ∧ 0 < Bi 0.72 0.39 (0 + 0.87) ∧
    -1.283 < Cstar 0 0.87 0.95 0.26 ∧ -1.077 < Cstar 0 0.39 0.95 0.72 ∧
    -1.442 < Cstar 0.87 0.39 0.26 0.72 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  have m1 : max (0.95 : ℝ) 0.26 = 0.95 := by norm_num
  have m2 : max (0.95 : ℝ) 0.72 = 0.95 := by norm_num
  have m3 : max (0.26 : ℝ) 0.72 = 0.72 := by norm_num
  unfold Ai Bi Cstar
  rw [m1, m2, m3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The `HM` coefficient vanishes at a contact; `b` is the lift at `H`. -/
theorem C_HM_contact (hB : ContactBounds) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b + c ≤ 0.26) : C H M b c (contact (1 + b) (1 + c)) = 0 := by
  have h1 := (hB b c hb (by linarith) hc (by linarith)).1
  have q : b * c ≤ (b + c) ^ 2 / 4 := by nlinarith [sq_nonneg (b - c)]
  simp only [C, lam, ex, W, wt, sl]
  apply max_eq_right
  have cube : ∀ x : ℝ, 0 ≤ x → x = (x ^ 3) ^ (1 / 3 : ℝ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have t0 : 0 ≤ 1 + contact (1 + b) (1 + c) := by nlinarith
  rw [sub_nonpos, cube (1.46 + 0.26 * b + (0.98 + 0.72 * c)) (by positivity),
    cube (2.25 + 0.25 * b + 0.45 * c) (by positivity), ← Real.mul_rpow (by positivity) t0]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have t1 : 1.5 + 0.4 * (b + c) ≤ 1 + contact (1 + b) (1 + c) := by nlinarith
  have k1 : (1.46 + 0.26 * b + (0.98 + 0.72 * c)) ^ 3 ≤ 14.527 + 5 * b + 14 * c := by
    have : 0 ≤ 0.26 * b + 0.72 * c := by positivity
    have : 0.26 * b + 0.72 * c ≤ 0.1872 := by linarith
    nlinarith [mul_nonneg ‹0 ≤ 0.26 * b + 0.72 * c› (sub_nonneg.2 this),
      mul_nonneg (mul_nonneg ‹0 ≤ 0.26 * b + 0.72 * c› ‹0 ≤ 0.26 * b + 0.72 * c›)
        (sub_nonneg.2 this)]
  have k2 : 11.39 + 3.79 * b + 6.83 * c ≤ (2.25 + 0.25 * b + 0.45 * c) ^ 3 := by
    have : 0 ≤ 0.25 * b + 0.45 * c := by positivity
    nlinarith [pow_nonneg this 2, pow_nonneg this 3]
  calc _ ≤ 14.527 + 5 * b + 14 * c := k1
    _ ≤ (11.39 + 3.79 * b + 6.83 * c) * (1.5 + 0.4 * (b + c)) := by nlinarith
    _ ≤ _ := mul_le_mul k2 t1 (by positivity) (by positivity)

/-- The coefficient of an edge at `X` vanishes at a contact, since the contact dot is at least `.5`. -/
theorem C_X_contact (hB : ContactBounds) {j k : Lab} (h : (j = H ∨ j = M) ∧ k = X) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) : C j k b c (contact (1 + b) (1 + c)) = 0 := by
  have h1 := (hB b c hb (by linarith) hc (by linarith)).2.2.2.2.1
  obtain ⟨hj, rfl⟩ := h
  have key : ∀ K t : ℝ, 0 ≤ K → 0.5 ≤ t → max (K - K / 1.28 ^ (1 / 3 : ℝ) * (1 + t) ^ (1 / 3 : ℝ)) 0
      = 0 := by
    intro K t hK ht
    apply max_eq_right
    have p : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
    have : (1.28 : ℝ) ^ (1 / 3 : ℝ) ≤ (1 + t) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left this hK
  rcases hj with rfl | rfl <;> simp only [C, lam, ex] <;>
    exact key _ _ (by simp only [W, wt, sl]; positivity) h1

set_option maxHeartbeats 1000000 in
/-- **Three contacts for `HMX`.** -/
theorem hmxThree (h7 : Ch2.AngleSum7) (h8 : Ch2.AngleOne8) (hB : ContactBounds) : HMXThree := by
  intro a b c hL
  obtain ⟨ha, hb, hc, hs⟩ := hL
  have s7 := h7 a b c ⟨ha, by linarith, hb, by linarith, hc, by linarith, by linarith⟩
  have s1 := h8 a b c ⟨ha, by linarith, hb, by linarith, hc, by linarith, by linarith⟩
  have s2 := h8 b c a ⟨hb, by linarith, hc, by linarith, ha, by linarith, by linarith⟩
  have s3 := h8 c a b ⟨hc, by linarith, ha, by linarith, hb, by linarith, by linarith⟩
  unfold Ch2.ct at s7 s1 s2 s3
  have c1 := C_HM_contact hB hb hc (by linarith)
  have c2 := C_X_contact hB (j := M) (k := X) ⟨.inr rfl, rfl⟩ hc ha (by linarith)
  have c3 : C X H a b (contact (1 + a) (1 + b)) = 0 := by
    have := C_X_contact hB (j := H) (k := X) ⟨.inl rfl, rfl⟩ hb ha (by linarith)
    rw [contact_comm] at this; rw [← C_swap]; exact this
  have e : score X H M a b c (contact (1 + b) (1 + c)) (contact (1 + c) (1 + a))
      (contact (1 + a) (1 + b)) = (0.59 + 0.95 * a) * (ang (contact (1 + b) (1 + c)) (contact (1 + c) (1 + a))
          (contact (1 + a) (1 + b)) - Astar) + 0.94 * a
        + ((1.46 + 0.26 * b) * (ang (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))
          (contact (1 + b) (1 + c)) - Astar) + 0.89 * b)
        + ((0.98 + 0.72 * c) * (ang (contact (1 + a) (1 + b)) (contact (1 + b) (1 + c))
          (contact (1 + c) (1 + a)) - Astar) + 0.965 * c) := by
    unfold score term
    rw [c1, c2, c3]
    simp only [W, wt, sl, pr, eps]
    ring
  rw [e]
  clear e c1 c2 c3
  generalize ang (contact (1 + b) (1 + c)) (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) = α at s7 s1 s2 s3 ⊢
  generalize ang (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)) (contact (1 + b) (1 + c)) = β at s7 s1 s2 s3 ⊢
  generalize ang (contact (1 + a) (1 + b)) (contact (1 + b) (1 + c)) (contact (1 + c) (1 + a)) = γ at s7 s1 s2 s3 ⊢
  have q := three_quadratic (p₁ := 0.94) (p₂ := 0.89) (p₃ := 0.965) (w₁ := 0.59) (w₂ := 1.46)
    (w₃ := 0.98) (s₁ := 0.95) (s₂ := 0.26) (s₃ := 0.72) (ρ := √2 / 3) (x := α - Astar)
    (y := β - Astar) (z := γ - Astar) ha hb hc hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := three_values
  refine le_trans ?_ q
  have ab := mul_nonneg ha hb
  have ac := mul_nonneg ha hc
  have bc := mul_nonneg hb hc
  unfold Ai at v1 v2 v3
  unfold Bi at v4 v5 v6
  unfold Cstar at v7 v8 v9
  have n1 := mul_nonneg ha (sub_pos.2 v1).le
  have n2 := mul_nonneg hb (sub_pos.2 v2).le
  have n3 := mul_nonneg hc (sub_pos.2 v3).le
  have n4 := mul_nonneg (sq_nonneg a) (sub_pos.2 v4).le
  have n5 := mul_nonneg (sq_nonneg b) (sub_pos.2 v5).le
  have n6 := mul_nonneg (sq_nonneg c) (sub_pos.2 v6).le
  have n7 := mul_nonneg ab (sub_pos.2 v7).le
  have n8 := mul_nonneg ac (sub_pos.2 v8).le
  have n9 := mul_nonneg bc (sub_pos.2 v9).le
  have t1 : 0 ≤ a ^ 3 := by positivity
  have t2 : 0 ≤ b ^ 3 := by positivity
  have t3 : 0 ≤ c ^ 3 := by positivity
  -- absorb `ab, bc` with `a + c ≤ .26` and `ac`, `a²` with `a ≤ .26`
  have l1 := mul_nonneg hb (sub_nonneg.2 (by linarith : a + c ≤ 0.26))
  have l2 := mul_nonneg hc (sub_nonneg.2 (by linarith : a ≤ 0.26))
  have l3 := mul_nonneg ha (sub_nonneg.2 (by linarith : a ≤ 0.26))
  have fin : 0.46 * b ≤ 0.067 * a + 0.838 * b + 0.460 * c - 0.082 * a ^ 2 - 1.283 * (a * b)
      - 1.077 * (a * c) - 1.442 * (b * c) := by nlinarith
  refine fin.trans ?_
  norm_num at n1 n2 n3 n4 n5 n6 n7 n8 n9 ⊢
  linarith

end Hex
end KeplerHand
#print axioms KeplerHand.Hex.hmxThree
