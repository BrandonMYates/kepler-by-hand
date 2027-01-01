module

public import KeplerHand.VolSpoke.Defs

/-! Piece SLOPE: "The two ends, reduced to `b = 2`". -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke

/-- `C_{yj}` in the form of the second line of formula (slacks) -/
noncomputable def Cs (α dy dj p y j : ℝ) : ℝ :=
  ((α - (dy + dj)) / (y + j - p) + (3 * α - (dy + dj)) / (y + j + p)
    + (α + (dy - dj)) / (p - y + j) + (α - (dy - dj)) / (p + y - j)) / 2 - α / p

/-- `C_{yj} - α/p` as it appears in `Φ` -/
private lemma face_eq {α dy dj p y j : ℝ} (hp : 0 < p) (h1 : 0 < y + j - p) (h2 : 0 < y + j + p)
    (h3 : 0 < p - y + j) (h4 : 0 < p + y - j) :
    ((α * (1 - y / p) - dy) * y * (1 - Uu p y j) + (α * (1 - j / p) - dj) * j * Uu p y j) / rr p y j
      = Cs α dy dj p y j - α / p := by
  have hr : rr p y j = (y + j - p) * (y + j + p) * (p - y + j) * (p + y - j) / (4 * p ^ 2) := by
    unfold rr Uu; field_simp; ring
  have hU : Uu p y j = (p ^ 2 + y ^ 2 - j ^ 2) / (2 * p ^ 2) := rfl
  rw [hr, hU]; unfold Cs
  have := hp.ne'; have := h1.ne'; have := h2.ne'; have := h3.ne'; have := h4.ne'
  field_simp
  ring

private lemma tangent {n t t₀ : ℝ} (hn : 0 ≤ n) (ht : 0 < t) (h0 : 0 < t₀) :
    n / t₀ - n / t₀ ^ 2 * (t - t₀) ≤ n / t := by
  have : n / t - (n / t₀ - n / t₀ ^ 2 * (t - t₀)) = n * (t - t₀) ^ 2 / (t * t₀ ^ 2) := by
    field_simp; ring
  have : 0 ≤ n * (t - t₀) ^ 2 / (t * t₀ ^ 2) := by positivity
  linarith

/-- `B(y,j) = y² + j² + 12 C_{yj}` is convex; it is smallest at the corner `(y₀,2)` if both
partial derivatives are positive there; as in the paper they exceed `0.9`. -/
private lemma B_lower {α dy dj p y₀ y j : ℝ} (hy : y₀ ≤ y) (hj : 2 ≤ j) (hy0 : 2 ≤ y₀)
    (h3 : 0 < p - y + j) (h4 : 0 < p + y - j) (_hp : 0 < p) (hp4 : p < 4) (hd : y₀ < p + 2)
    (n1 : 0 ≤ α - (dy + dj)) (n2 : 0 ≤ 3 * α - (dy + dj)) (n3 : 0 ≤ α + (dy - dj))
    (n4 : 0 ≤ α - (dy - dj))
    (gy : 0.9 < 2 * y₀ + 6 * (-((α - (dy + dj)) / (y₀ + 2 - p) ^ 2)
      - (3 * α - (dy + dj)) / (y₀ + 2 + p) ^ 2 + (α + (dy - dj)) / (p - y₀ + 2) ^ 2
      - (α - (dy - dj)) / (p + y₀ - 2) ^ 2))
    (gj : 0.9 < 4 + 6 * (-((α - (dy + dj)) / (y₀ + 2 - p) ^ 2)
      - (3 * α - (dy + dj)) / (y₀ + 2 + p) ^ 2 - (α + (dy - dj)) / (p - y₀ + 2) ^ 2
      + (α - (dy - dj)) / (p + y₀ - 2) ^ 2)) :
    y₀ ^ 2 + 2 ^ 2 + 12 * Cs α dy dj p y₀ 2 ≤ y ^ 2 + j ^ 2 + 12 * Cs α dy dj p y j := by
  have t1 := tangent (t := y + j - p) (t₀ := y₀ + 2 - p) n1 (by linarith) (by linarith)
  have t2 := tangent (t := y + j + p) (t₀ := y₀ + 2 + p) n2 (by linarith) (by linarith)
  have t3 := tangent (t := p - y + j) (t₀ := p - y₀ + 2) n3 h3 (by linarith)
  have t4 := tangent (t := p + y - j) (t₀ := p + y₀ - 2) n4 h4 (by linarith)
  have g1 := mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.9).trans gy.le) (sub_nonneg.2 hy)
  have g2 := mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.9).trans gj.le) (sub_nonneg.2 hj)
  have q1 := sq_nonneg (y - y₀)
  have q2 := sq_nonneg (j - 2)
  unfold Cs
  generalize (α - (dy + dj)) / (y₀ + 2 - p) ^ 2 = A1 at *
  generalize (3 * α - (dy + dj)) / (y₀ + 2 + p) ^ 2 = A2 at *
  generalize (α + (dy - dj)) / (p - y₀ + 2) ^ 2 = A3 at *
  generalize (α - (dy - dj)) / (p + y₀ - 2) ^ 2 = A4 at *
  linarith

private lemma Phi_split {α f₁ f₂ g g' x p q a b z dx dq da dz : ℝ} :
    Phi α f₁ f₂ g g' x p q a b z dx dq da dz
      = EE x p q a b z / 6 - α * b * (1 - b / p) + hh x p q a b z * (f₁
        - ((α * (1 - x / p) - dx) * x * (1 - Uu p x q) + (α * (1 - q / p) - dq) * q * Uu p x q)
          / rr p x q
        - ((α * (1 - z / p) - dz) * z * (1 - Uu p z a) + (α * (1 - a / p) - da) * a * Uu p z a)
          / rr p z a)
      + ((α * (1 - x / p) - dx) * x * Uu p z a + (α * (1 - q / p) - dq) * q * (1 - Uu p z a)
        + (α * (1 - z / p) - dz) * z * Uu p x q + (α * (1 - a / p) - da) * a * (1 - Uu p x q)
        - f₂ / 2 * (g * rr p x q + g' * rr p z a)) := by
  unfold Phi
  simp only [div_eq_mul_inv]
  ring

/-- the difference quotient of `Φ` in `b²` -/
private lemma Phi_diff {α f₁ f₂ g g' x p q a b z dx dq da dz : ℝ} (hp : 0 < p) (hb : 0 < 2 + b)
    (h1 : 0 < x + q - p) (h2 : 0 < x + q + p) (h3 : 0 < p - x + q) (h4 : 0 < p + x - q)
    (k1 : 0 < z + a - p) (k2 : 0 < z + a + p) (k3 : 0 < p - z + a) (k4 : 0 < p + z - a) :
    Phi α f₁ f₂ g g' x p q a b z dx dq da dz - Phi α f₁ f₂ g g' x p q a 2 z dx dq da dz
      = (b ^ 2 - 4) * (((x ^ 2 + q ^ 2 + 12 * Cs α dx dq p x q) + (z ^ 2 + a ^ 2
        + 12 * Cs α dz da p z a) - 2 * p ^ 2 - 4 - b ^ 2) / 24 - α / (2 + b) - f₁ / 2) := by
  rw [Phi_split, Phi_split, face_eq hp h1 h2 h3 h4, face_eq hp k1 k2 k3 k4]
  have e1 : EE x p q a b z - EE x p q a 2 z
      = (b ^ 2 - 4) * (x ^ 2 + q ^ 2 + z ^ 2 + a ^ 2 - 2 * p ^ 2 - 4 - b ^ 2) / 4 := by
    unfold EE; ring
  have e2 : hh x p q a b z = hh x p q a 2 z - (b ^ 2 - 4) / 2 := by unfold hh; ring
  have e3 : (b ^ 2 - 4) * (α / (2 + b)) = α * (b - 2) := by field_simp; ring
  rw [e2]
  linear_combination e1 / 6 + e3

/-- `b²/24 + α/(2+b)` increases -/
private lemma b_end {α b T : ℝ} (hα : α < 0.974991) (hα0 : 0 < α) (hb : 2 ≤ b) (hT : b ≤ T) :
    b ^ 2 / 24 + α / (2 + b) ≤ T ^ 2 / 24 + α / (2 + T) := by
  have e : α / (2 + b) - α / (2 + T) = (T - b) * (α / ((2 + b) * (2 + T))) := by
    have : 2 + b ≠ 0 := by linarith
    have : 2 + T ≠ 0 := by linarith
    field_simp; ring
  have h : α / ((2 + b) * (2 + T)) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 h),
    mul_nonneg (sub_nonneg.2 hT) (by linarith : (0:ℝ) ≤ T + b - 4)]

private lemma finish {Φb Φ2 R k m b : ℝ} (hb : 2 ≤ b) (h : Φb - Φ2 = (b ^ 2 - 4) * R) (hk : k ≤ R)
    (hm : m = k * (b ^ 2 - 4)) : Φ2 + m ≤ Φb := by
  have := mul_nonneg (by nlinarith : 0 ≤ b ^ 2 - 4) (sub_nonneg.2 hk)
  linarith

private lemma le_rt8 {x : ℝ} (hx : x ^ 2 ≤ 8) : x < 2.8285 := by nlinarith

theorem slopeGeneral : SlopeGeneral := by
  intro α f₁ f₂ ⟨a0, a1, f0, f1, _, _⟩ x q a b z dx da dz hx hx8 hq hq' ha ha' hb hb' hz hz8
    x0 x1 d0 d1 z0 z1
  have hx' := le_rt8 hx8
  have hz' := le_rt8 hz8
  have hT := b_end a1 (by linarith) hb hb'
  constructor
  · have D := Phi_diff (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (x := x) (p := 2)
      (q := q) (a := a) (b := b) (z := z) (dx := dx) (dq := 0) (da := da) (dz := dz)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have B1 := B_lower (α := α) (dy := dx) (dj := 0) (p := 2) (y₀ := 2.463) (y := x) (j := q)
      hx hq (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have B2 := B_lower (α := α) (dy := dz) (dj := da) (p := 2) (y₀ := 2) (y := z) (j := a)
      hz ha (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    refine finish hb D (k := 0.09) ?_ rfl
    have : 0.09 ≤ ((2.463 ^ 2 + 2 ^ 2 + 12 * Cs α dx 0 2 2.463 2) + (2 ^ 2 + 2 ^ 2
        + 12 * Cs α dz da 2 2 2) - 2 * 2 ^ 2 - 4 - 2.726 ^ 2) / 24 - α / (2 + 2.726) - f₁ / 2 := by
      unfold Cs; norm_num; linarith
    linarith
  · have D := Phi_diff (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (x := x)
      (p := 2.464) (q := q) (a := a) (b := b) (z := z) (dx := dx) (dq := 0) (da := da) (dz := dz)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have B1 := B_lower (α := α) (dy := dx) (dj := 0) (p := 2.464) (y₀ := 2.463) (y := x) (j := q)
      hx hq (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have B2 := B_lower (α := α) (dy := dz) (dj := da) (p := 2.464) (y₀ := 2) (y := z) (j := a)
      hz ha (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    rw [sub_eq_add_neg]
    refine finish hb D (k := -0.051) ?_ (by ring)
    have : -0.051 ≤ ((2.463 ^ 2 + 2 ^ 2 + 12 * Cs α dx 0 2.464 2.463 2) + (2 ^ 2 + 2 ^ 2
        + 12 * Cs α dz da 2.464 2 2) - 2 * 2.464 ^ 2 - 4 - 2.726 ^ 2) / 24 - α / (2 + 2.726)
        - f₁ / 2 := by
      unfold Cs; norm_num; linarith
    linarith

theorem slopeShort : SlopeShort := by
  intro α f₁ f₂ ⟨a0, a1, f0, f1, _, _⟩ x q a b z hx hx' hq hq' ha ha' hb hb' hz hz'
  have hT := b_end a1 (by linarith) hb hb'
  constructor
  · have D := Phi_diff (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (x := x) (p := 2)
      (q := q) (a := a) (b := b) (z := z) (dx := 0) (dq := 0) (da := 0) (dz := 0)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have B : ∀ y j : ℝ, 2 ≤ y → y ≤ 2.464 → 2 ≤ j → j ≤ 2.464 → _ := fun y j h1 h2 h3 h4 =>
      B_lower (α := α) (dy := 0) (dj := 0) (p := 2) (y₀ := 2) (y := y) (j := j)
      h1 h3 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have B1 := B x q hx hx' hq hq'
    have B2 := B z a hz hz' ha ha'
    refine finish hb D (k := 0.082) ?_ rfl
    have : 0.082 ≤ ((2 ^ 2 + 2 ^ 2 + 12 * Cs α 0 0 2 2 2) + (2 ^ 2 + 2 ^ 2
        + 12 * Cs α 0 0 2 2 2) - 2 * 2 ^ 2 - 4 - 2.464 ^ 2) / 24 - α / (2 + 2.464) - f₁ / 2 := by
      unfold Cs; norm_num; linarith
    linarith
  · have D := Phi_diff (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (x := x)
      (p := 2.464) (q := q) (a := a) (b := b) (z := z) (dx := 0) (dq := 0) (da := 0) (dz := 0)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have B : ∀ y j : ℝ, 2 ≤ y → y ≤ 2.464 → 2 ≤ j → j ≤ 2.464 → _ := fun y j h1 h2 h3 h4 =>
      B_lower (α := α) (dy := 0) (dj := 0) (p := 2.464) (y₀ := 2) (y := y) (j := j)
      h1 h3 (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have B1 := B x q hx hx' hq hq'
    have B2 := B z a hz hz' ha ha'
    rw [sub_eq_add_neg]
    refine finish hb D (k := -0.034) ?_ (by ring)
    have : -0.034 ≤ ((2 ^ 2 + 2 ^ 2 + 12 * Cs α 0 0 2.464 2 2) + (2 ^ 2 + 2 ^ 2
        + 12 * Cs α 0 0 2.464 2 2) - 2 * 2.464 ^ 2 - 4 - 2.464 ^ 2) / 24 - α / (2 + 2.464)
        - f₁ / 2 := by
      unfold Cs; norm_num; linarith
    linarith

end VolSpoke
end KeplerHand
