module

public import KeplerHand.VolSpoke.Defs

/-! Piece GEOM: existence of the tetrahedra, and formula (reflect). -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
open Vol (tetW rad2 perp axial)

/-- two numbers of each sign -/
private lemma two_two {M a b c d : ℝ} (hM : 4 ≤ M) (hM' : M ≤ 8) (h : a + b = c + d) :
    (8 - M) / 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
      ≤ 4 * (a * c + a * d + b * c + b * d) - M * (a * b + c * d) := by
  obtain rfl : d = a + b - c := by linarith
  have h1 : 0 ≤ (3 * M / 2 - 4) * ((a - b) ^ 2 + (2 * c - a - b) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ (8 - M) * (a + b) ^ 2 := mul_nonneg (by linarith) (by positivity)
  linarith

/-- one number against three -/
private lemma one_three {M a b c d : ℝ} (hM : 4 ≤ M) (_hM' : M ≤ 8) (h : a = b + c + d) :
    (8 - M) / 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
      ≤ 4 * (a * b + a * c + a * d) - M * (b * c + b * d + c * d) := by
  subst h
  have h1 : 0 ≤ (3 * M / 2 - 4) * ((b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ (b + c + d) ^ 2 := by positivity
  linarith

private lemma opp {u v l M : ℝ} (h : 4 ≤ l ∧ l ≤ M) (huv : u * v ≤ 0) :
    4 * -(u * v) ≤ -(u * v * l) := by nlinarith [mul_nonneg (neg_nonneg.2 huv) (sub_nonneg.2 h.1)]
private lemma same {u v l M : ℝ} (h : 4 ≤ l ∧ l ≤ M) (huv : 0 ≤ u * v) :
    -(M * (u * v)) ≤ -(u * v * l) := by nlinarith [mul_nonneg huv (sub_nonneg.2 h.2)]

/-- `-∑ cᵢ cⱼ lᵢⱼ²` is positive definite on `∑ cᵢ = 0` -/
private lemma form_pos {M l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ c₁ c₂ c₃ c₄ : ℝ} (hM : 4 ≤ M) (hM' : M ≤ 8)
    (h₁₂ : 4 ≤ l₁₂ ∧ l₁₂ ≤ M) (h₁₃ : 4 ≤ l₁₃ ∧ l₁₃ ≤ M) (h₁₄ : 4 ≤ l₁₄ ∧ l₁₄ ≤ M)
    (h₂₃ : 4 ≤ l₂₃ ∧ l₂₃ ≤ M) (h₂₄ : 4 ≤ l₂₄ ∧ l₂₄ ≤ M) (h₃₄ : 4 ≤ l₃₄ ∧ l₃₄ ≤ M)
    (h0 : c₁ + c₂ + c₃ + c₄ = 0) :
    (8 - M) / 4 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2)
      ≤ -(c₁ * c₂ * l₁₂) + -(c₁ * c₃ * l₁₃) + -(c₁ * c₄ * l₁₄) + -(c₂ * c₃ * l₂₃)
        + -(c₂ * c₄ * l₂₄) + -(c₃ * c₄ * l₃₄) := by
  have pp : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ u * v := fun h h' => mul_nonneg h h'
  have nn : ∀ {u v : ℝ}, u ≤ 0 → v ≤ 0 → 0 ≤ u * v := fun h h' => mul_nonneg_of_nonpos_of_nonpos h h'
  have pn : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 0 → u * v ≤ 0 := fun h h' => mul_nonpos_of_nonneg_of_nonpos h h'
  have np : ∀ {u v : ℝ}, u ≤ 0 → 0 ≤ v → u * v ≤ 0 := fun h h' => mul_nonpos_of_nonpos_of_nonneg h h'
  rcases le_total 0 c₁ with s1 | s1 <;> rcases le_total 0 c₂ with s2 | s2 <;>
    rcases le_total 0 c₃ with s3 | s3 <;> rcases le_total 0 c₄ with s4 | s4
  · have : c₁ = 0 := by linarith
    have : c₂ = 0 := by linarith
    have : c₃ = 0 := by linarith
    have : c₄ = 0 := by linarith
    subst_vars; norm_num
  · linarith [same h₁₂ (pp s1 s2), same h₁₃ (pp s1 s3), opp h₁₄ (pn s1 s4), same h₂₃ (pp s2 s3),
      opp h₂₄ (pn s2 s4), opp h₃₄ (pn s3 s4),
      one_three (a := -c₄) (b := c₁) (c := c₂) (d := c₃) hM hM' (by linarith)]
  · linarith [same h₁₂ (pp s1 s2), opp h₁₃ (pn s1 s3), same h₁₄ (pp s1 s4), opp h₂₃ (pn s2 s3),
      same h₂₄ (pp s2 s4), opp h₃₄ (np s3 s4),
      one_three (a := -c₃) (b := c₁) (c := c₂) (d := c₄) hM hM' (by linarith)]
  · linarith [same h₁₂ (pp s1 s2), opp h₁₃ (pn s1 s3), opp h₁₄ (pn s1 s4), opp h₂₃ (pn s2 s3),
      opp h₂₄ (pn s2 s4), same h₃₄ (nn s3 s4),
      two_two (a := c₁) (b := c₂) (c := -c₃) (d := -c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (pn s1 s2), same h₁₃ (pp s1 s3), same h₁₄ (pp s1 s4), opp h₂₃ (np s2 s3),
      opp h₂₄ (np s2 s4), same h₃₄ (pp s3 s4),
      one_three (a := -c₂) (b := c₁) (c := c₃) (d := c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (pn s1 s2), same h₁₃ (pp s1 s3), opp h₁₄ (pn s1 s4), opp h₂₃ (np s2 s3),
      same h₂₄ (nn s2 s4), opp h₃₄ (pn s3 s4),
      two_two (a := c₁) (b := c₃) (c := -c₂) (d := -c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (pn s1 s2), opp h₁₃ (pn s1 s3), same h₁₄ (pp s1 s4), same h₂₃ (nn s2 s3),
      opp h₂₄ (np s2 s4), opp h₃₄ (np s3 s4),
      two_two (a := c₁) (b := c₄) (c := -c₂) (d := -c₃) hM hM' (by linarith)]
  · linarith [opp h₁₂ (pn s1 s2), opp h₁₃ (pn s1 s3), opp h₁₄ (pn s1 s4), same h₂₃ (nn s2 s3),
      same h₂₄ (nn s2 s4), same h₃₄ (nn s3 s4),
      one_three (a := c₁) (b := -c₂) (c := -c₃) (d := -c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (np s1 s2), opp h₁₃ (np s1 s3), opp h₁₄ (np s1 s4), same h₂₃ (pp s2 s3),
      same h₂₄ (pp s2 s4), same h₃₄ (pp s3 s4),
      one_three (a := -c₁) (b := c₂) (c := c₃) (d := c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (np s1 s2), opp h₁₃ (np s1 s3), same h₁₄ (nn s1 s4), same h₂₃ (pp s2 s3),
      opp h₂₄ (pn s2 s4), opp h₃₄ (pn s3 s4),
      two_two (a := c₂) (b := c₃) (c := -c₁) (d := -c₄) hM hM' (by linarith)]
  · linarith [opp h₁₂ (np s1 s2), same h₁₃ (nn s1 s3), opp h₁₄ (np s1 s4), opp h₂₃ (pn s2 s3),
      same h₂₄ (pp s2 s4), opp h₃₄ (np s3 s4),
      two_two (a := c₂) (b := c₄) (c := -c₁) (d := -c₃) hM hM' (by linarith)]
  · linarith [opp h₁₂ (np s1 s2), same h₁₃ (nn s1 s3), same h₁₄ (nn s1 s4), opp h₂₃ (pn s2 s3),
      opp h₂₄ (pn s2 s4), same h₃₄ (nn s3 s4),
      one_three (a := c₂) (b := -c₁) (c := -c₃) (d := -c₄) hM hM' (by linarith)]
  · linarith [same h₁₂ (nn s1 s2), opp h₁₃ (np s1 s3), opp h₁₄ (np s1 s4), opp h₂₃ (np s2 s3),
      opp h₂₄ (np s2 s4), same h₃₄ (pp s3 s4),
      two_two (a := c₃) (b := c₄) (c := -c₁) (d := -c₂) hM hM' (by linarith)]
  · linarith [same h₁₂ (nn s1 s2), opp h₁₃ (np s1 s3), same h₁₄ (nn s1 s4), opp h₂₃ (np s2 s3),
      same h₂₄ (nn s2 s4), opp h₃₄ (pn s3 s4),
      one_three (a := c₃) (b := -c₁) (c := -c₂) (d := -c₄) hM hM' (by linarith)]
  · linarith [same h₁₂ (nn s1 s2), same h₁₃ (nn s1 s3), opp h₁₄ (np s1 s4), same h₂₃ (nn s2 s3),
      opp h₂₄ (np s2 s4), opp h₃₄ (np s3 s4),
      one_three (a := c₄) (b := -c₁) (c := -c₂) (d := -c₃) hM hM' (by linarith)]
  · have : c₁ = 0 := by linarith
    have : c₂ = 0 := by linarith
    have : c₃ = 0 := by linarith
    have : c₄ = 0 := by linarith
    subst_vars; norm_num

/-- a positive definite form in three variables has positive determinant -/
private lemma det_pos {P X A d₁ d₂ d₃ : ℝ} (hA : 0 < A)
    (H : ∀ u v w : ℝ, 0 < u ^ 2 + v ^ 2 + w ^ 2 →
      0 < P * u ^ 2 + X * v ^ 2 + A * w ^ 2 + 2 * d₁ * u * v + 2 * d₂ * u * w + 2 * d₃ * v * w) :
    0 < P * X * A + 2 * d₁ * d₂ * d₃ - P * d₃ ^ 2 - X * d₂ ^ 2 - A * d₁ ^ 2 := by
  have h1 : 0 < X * A - d₃ ^ 2 := by
    have h := H 0 A (-d₃) (by positivity)
    have e : P * 0 ^ 2 + X * A ^ 2 + A * (-d₃) ^ 2 + 2 * d₁ * 0 * A + 2 * d₂ * 0 * (-d₃)
      + 2 * d₃ * A * (-d₃) = A * (X * A - d₃ ^ 2) := by ring
    rw [e] at h
    exact pos_of_mul_pos_right h hA.le
  have h := H (X * A - d₃ ^ 2) (d₂ * d₃ - d₁ * A) (d₁ * d₃ - X * d₂) (by positivity)
  have e : P * (X * A - d₃ ^ 2) ^ 2 + X * (d₂ * d₃ - d₁ * A) ^ 2 + A * (d₁ * d₃ - X * d₂) ^ 2
      + 2 * d₁ * (X * A - d₃ ^ 2) * (d₂ * d₃ - d₁ * A) + 2 * d₂ * (X * A - d₃ ^ 2) * (d₁ * d₃ - X * d₂)
      + 2 * d₃ * (d₂ * d₃ - d₁ * A) * (d₁ * d₃ - X * d₂)
      = (X * A - d₃ ^ 2) * (P * X * A + 2 * d₁ * d₂ * d₃ - P * d₃ ^ 2 - X * d₂ ^ 2 - A * d₁ ^ 2) := by
    ring
  rw [e] at h
  exact pos_of_mul_pos_right h h1.le

theorem wPos : WPos := by
  rintro x p q a b z ⟨⟨hx, hx'⟩, ⟨hq, hq'⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hz, hz'⟩⟩ hp hp'
  have sq : ∀ {t : ℝ}, 2 ≤ t → 4 ≤ t ^ 2 := fun h => by nlinarith
  obtain ⟨M, hM8, m1, m2, m3, m4, m5, m6⟩ : ∃ M : ℝ, M < 8 ∧ x ^ 2 ≤ M ∧ p ^ 2 ≤ M ∧ q ^ 2 ≤ M ∧
      a ^ 2 ≤ M ∧ b ^ 2 ≤ M ∧ z ^ 2 ≤ M :=
    ⟨max (x ^ 2) (max (p ^ 2) (max (q ^ 2) (max (a ^ 2) (max (b ^ 2) (z ^ 2))))),
      by simp only [max_lt_iff]; exact ⟨hx', hp', hq', ha', hb', hz'⟩,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine det_pos (P := p ^ 2) (X := x ^ 2) (A := a ^ 2) (by positivity) fun u v w h => ?_
  -- corners `A B C D` carry `-(u+v+w), u, v, w`
  have := form_pos (M := M) (c₁ := -(u + v + w)) (c₂ := u) (c₃ := v) (c₄ := w)
    ((sq hx).trans m1) hM8.le ⟨sq hp, m2⟩ ⟨sq hx, m1⟩ ⟨sq ha, m4⟩ ⟨sq hq, m3⟩ ⟨sq hz, m6⟩
    ⟨sq hb, m5⟩ (by ring)
  have h2 : 0 < (8 - M) / 4 * ((-(u + v + w)) ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) :=
    mul_pos (by linarith) (by nlinarith [sq_nonneg (u + v + w)])
  refine (h2.trans_le this).trans_eq ?_
  ring

theorem tetWEq : TetWEq := by
  intro x p q a b z hx
  have e : wSq x p q a b z
      = x ^ 2 * (rad2 x p q * rad2 x a b - perp x p q a b z ^ 2) := by
    unfold wSq rad2 perp axial
    field_simp
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
  rfl

/-- `4b²J₀ ≥ b²(x² + 12 - b²)` in the squared lengths -/
private lemma J_lower {X Q A B Z : ℝ} (hX : 4 ≤ X) (hX' : X < 8) (hQ : 4 ≤ Q) (hA : 4 ≤ A)
    (hA' : A < 8) (hB : 4 ≤ B) (hZ : 4 ≤ Z) :
    B * (X + 12 - B) ≤ 2 * B * (X + Q) - (B + X - A) * (B + Q - Z) := by
  have h1 : 0 ≤ (Z - 4) * (B + X - A) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (Q - 4) * (B + A - X) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (A - 4) * B := mul_nonneg (by linarith) (by linarith)
  linarith

theorem reflect : Reflect := by
  rintro x q a b z p' c s ⟨⟨hx, hx'⟩, ⟨hq, hq'⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hz, hz'⟩⟩ hc hs hsc hp1 hp2
  have sq : ∀ {t : ℝ}, 2 ≤ t → 4 ≤ t ^ 2 := fun h => by nlinarith
  have hJ := J_lower (sq hx) hx' (sq hq) (sq ha) ha' (sq hb) (sq hz)
  -- `S = 4b²(J(c+s)+J(c-s))/2`
  have hs2 : s ^ 2 ≤ (c - 2) ^ 2 := pow_le_pow_left₀ hs hsc 2
  have hS : 0 ≤ 2 * b ^ 2 * (x ^ 2 + q ^ 2) - (b ^ 2 + x ^ 2 - a ^ 2) * (b ^ 2 + q ^ 2 - z ^ 2)
      - 2 * b ^ 2 * (c ^ 2 + s ^ 2) := by
    have h1 : 2 * (c ^ 2 + s ^ 2) ≤ x ^ 2 + 12 - b ^ 2 := by
      have : c ^ 2 + (c - 2) ^ 2 = 2 + p' ^ 2 / 2 := by rw [hc]; ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    linarith
  have hc0 : 0 ≤ c * s := mul_nonneg (by linarith) hs
  have key : wSq x (c + s) q a b z - wSq x (c - s) q a b z
      = c * s * (2 * b ^ 2 * (x ^ 2 + q ^ 2) - (b ^ 2 + x ^ 2 - a ^ 2) * (b ^ 2 + q ^ 2 - z ^ 2)
      - 2 * b ^ 2 * (c ^ 2 + s ^ 2)) := by
    unfold wSq; ring
  linarith [mul_nonneg hc0 hS]

end VolSpoke
end KeplerHand
