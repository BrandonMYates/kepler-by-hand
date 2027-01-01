module

public import KeplerHand.Ch8A.Below4

/-! Chapter 8, Section 2: the table after (R4), the three rows, and `hexBelow`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

section
variable {a b c t : ℝ}

/-! ### Data of an admissible face -/
theorem face_data (hA : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) :
    Two a b c (Xc a c) (Yc a b) ∧ TriDots t (Xc a c) (Yc a b) ∧
    HeightGe 0.63 t (Xc a c) (Yc a b) := by
  have h := two_of_lifts trigLibBelow hA.toLifts
  have t1 := (contactBounds b c hA.h₂ (by linarith [hA.h₁, hA.h₃, hA.sum]) hA.h₃
    (by linarith [hA.h₁, hA.h₂, hA.sum])).2.2.2.2.2
  have hh := height63 t (Xc a c) (Yc a b)
    (abs_le.2 ⟨hA.lo₁.le, by linarith [hA.le₁]⟩)
    (abs_le.2 ⟨by linarith [h.X0], by linarith [h.X1]⟩)
    (abs_le.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) hA.height
  exact ⟨h, hh.1, hA.height⟩

theorem cube_le {x y : ℝ} (hx : 0 < x) (h : x ^ (1 / 3 : ℝ) ≤ y) : x ≤ y ^ 3 := by
  have : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num
  rw [← this]; gcongr
theorem psq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 0.26) : ((1 + v) ^ (1 / 3 : ℝ)) ^ 2 ≤ 1.1667 := by
  have p3 : ((1 + v) ^ (1 / 3 : ℝ)) ^ 3 = 1 + v := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have p0 : 0 ≤ (1 + v) ^ (1 / 3 : ℝ) := by positivity
  generalize (1 + v) ^ (1 / 3 : ℝ) = p at *
  by_contra hc; push Not at hc
  have : (1.1667 : ℝ) ^ 3 < (p ^ 2) ^ 3 := by gcongr
  have e : (p ^ 2) ^ 3 = (1 + v) ^ 2 := by rw [← p3]; ring
  rw [e] at this
  nlinarith

theorem switch_HM (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) (ht : 0 < 1 + t)
    (h : (2.25 + 0.25 * b + 0.45 * c) * (1 + t) ^ (1 / 3 : ℝ) ≤
      1.46 + 0.26 * b + (0.98 + 0.72 * c)) : t ≤ 0.37 := by
  have h1 : (1 + t) ^ (1 / 3 : ℝ) ≤ 1.1106 := by
    by_contra hc'; push Not at hc'
    nlinarith [mul_lt_mul_of_pos_left hc' (by linarith : 0 < 2.25 + 0.25 * b + 0.45 * c)]
  have := cube_le ht h1
  norm_num at this; linarith
theorem switch_HX {K : ℝ} (hK : 0 < K) (ht : 0 < 1 + t)
    (h : K / 1.28 ^ (1 / 3 : ℝ) * (1 + t) ^ (1 / 3 : ℝ) ≤ K) : t ≤ 0.28 := by
  have p : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ p] at h
  have h1 := le_of_mul_le_mul_left h hK
  have := cube_le ht h1
  rw [← rpow_natCast, ← rpow_mul (by norm_num)] at this
  norm_num at this; linarith

/-! ### The last term of (R4) -/
section
variable {X' Y' : ℝ}
theorem last_eq (h : Two a b c X' Y') (ht : TriDots t X' Y') {L : ℝ}
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' = L) :
    X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y') * L =
      -((1 - X') * (1 - Y') * (1 - cos L) + √(gramD (X' + Y' - 1) X' Y') * (L - sin L)) := by
  have := cos_rule trigLibBelow h ht
  rw [hL] at this
  linarith
/-- (S5), (S6): row `H` -/
theorem last_nonpos (h : Two a b c X' Y') (ht : TriDots t X' Y') {L : ℝ}
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' = L) (h1 : -0.53 ≤ L) :
    X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y') * L ≤ 0 := by
  rw [last_eq h ht hL, neg_nonpos]
  have hF := (F0_bounds h).2
  have hF0 := sqrt_nonneg (gramD (X' + Y' - 1) X' Y')
  have H2 := h.H2; have v1 := h.v1; have H0 := h.H0
  have hc := cos_le_one L
  rcases le_total 0 L with h0 | h0
  · have := sin_le h0
    have := mul_nonneg H0.le (sub_nonneg.2 hc)
    have := mul_nonneg hF0 (by linarith : 0 ≤ L - sin L)
    linarith
  · obtain ⟨l, rfl⟩ : ∃ l, L = -l := ⟨-L, by ring⟩
    have l0 : 0 ≤ l := by linarith
    rw [cos_neg, sin_neg]
    have s1 := sin_ge_sub_cube l0
    have s2 : l ^ 2 * 0.485 ≤ 1 - cos l := by
      have c1 := (abs_le.1 (cos_bound (x := l) (by rw [abs_of_nonneg l0]; linarith))).2
      rw [abs_of_nonneg l0] at c1
      nlinarith [mul_nonneg (sq_nonneg l) (by nlinarith : 0 ≤ 0.2809 - l ^ 2)]
    have m1 : 0.136 * (l ^ 2 * 0.485) ≤ (1 - X') * (1 - Y') * (1 - cos l) :=
      mul_le_mul (by linarith) s2 (by positivity) H0.le
    have m2 : √(gramD (X' + Y' - 1) X' Y') * (l - sin l) ≤ 0.7072 * (l ^ 3 / 6) :=
      mul_le_mul hF (by linarith) (by linarith [sin_le l0]) (by norm_num)
    have m3 : l ^ 3 ≤ 0.53 * l ^ 2 := by nlinarith [mul_nonneg (sq_nonneg l) (by linarith : 0 ≤ 0.53 - l)]
    nlinarith [sq_nonneg l]
/-- row `X`, `L ≤ 0` -/
theorem last_neg (h : Two a b c X' Y') (ht : TriDots t X' Y') {L : ℝ}
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' = L) (h1 : L ≤ 0) :
    -L ^ 2 / 8 ≤ X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y') * L := by
  rw [last_eq h ht hL]
  have hF0 := sqrt_nonneg (gramD (X' + Y' - 1) X' Y')
  have H3 := @Two.H3 X' Y'; have v0 := h.v0; have v1 := h.v1; have H0 := h.H0
  have hc := one_sub_sq_div_two_le_cos (x := L)
  have h4 : (1 - X') * (1 - Y') ≤ 1 / 4 := by nlinarith
  have m1 : (1 - X') * (1 - Y') * (1 - cos L) ≤ 1 / 4 * (L ^ 2 / 2) :=
    mul_le_mul h4 (by linarith) (by linarith [cos_le_one L]) (by norm_num)
  have s1 : L ≤ sin L := le_sin h1
  nlinarith [mul_nonneg hF0 (sub_nonneg.2 s1)]
/-- row `X`, `L ≥ 0` -/
theorem last_pos (h : Two a b c X' Y') (ht : TriDots t X' Y') {L P : ℝ}
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' = L) (h1 : 0 ≤ L) (hP : L ≤ P) :
    -L ^ 2 * ((1 - 1.392 * (a + (b + c) / 2)) / 8 + 0.70711 * P / 6) ≤
      X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y') * L := by
  rw [last_eq h ht hL]
  have H3 := @Two.H3 X' Y'; have v0 := h.v0; have v1 := h.v1; have H0 := h.H0
  have v8 := v_ge8 h
  have hF := F0_plus h
  have hc := one_sub_sq_div_two_le_cos (x := L)
  have h4 : (1 - X') * (1 - Y') ≤ (1 - 1.392 * (a + (b + c) / 2)) / 4 := by nlinarith
  have m1 : (1 - X') * (1 - Y') * (1 - cos L) ≤ (1 - 1.392 * (a + (b + c) / 2)) / 4 * (L ^ 2 / 2) :=
    mul_le_mul h4 (by linarith) (by linarith [cos_le_one L]) (by linarith)
  have s1 := sin_ge_sub_cube h1
  have m2 : √(gramD (X' + Y' - 1) X' Y') * (L - sin L) ≤ 0.70711 * (L ^ 3 / 6) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [sin_le h1]) (by norm_num)
  have m3 : L ^ 3 ≤ P * L ^ 2 := by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.2 hP)]
  nlinarith
end
end
end KeplerHand.Hex
