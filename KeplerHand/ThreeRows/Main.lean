module

public import KeplerHand.ThreeRows.Path

/-! Chapter 10: assembly of the motion. -/

@[expose] public section

open Real Set
namespace KeplerHand.ThreeRows

/-- `N = D + M²` for the unscaled sides. -/
def NN (P b c : ℝ) : ℝ := 2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2

theorem NN_rot (P b c : ℝ) : NN b c P = NN P b c := by unfold NN; ring

/-- What holds at each position of the motion. -/
structure Pos (x P b c : ℝ) : Prop where
  hx : 0 < x
  hP : 1/2 ≤ x * P
  hb : 1/2 ≤ x * b
  hc : 1/2 ≤ x * c
  hP' : x * P ≤ 1.207
  hb' : x * b ≤ 1.207
  hc' : x * c ≤ 1.207
  hs : x * P + x * b + x * c ≤ 2.714
  hN : 0 < NN P b c - x * (2 * (P * b * c))
  F0 : 0.59 ≤ x * √(NN P b c - x * (2 * (P * b * c)))
  F1 : x * √(NN P b c - x * (2 * (P * b * c))) ≤ 1

theorem Pos.rot {x P b c : ℝ} (h : Pos x P b c) : Pos x b c P := by
  have e1 := NN_rot P b c
  have e2 : b * c * P = P * b * c := by ring
  exact ⟨h.hx, h.hb, h.hc, h.hP, h.hb', h.hc', h.hP', by linarith [h.hs],
    by rw [e1, e2]; exact h.hN, by rw [e1, e2]; exact h.F0, by rw [e1, e2]; exact h.F1⟩

theorem gram_scale (x P b c : ℝ) : gramD (1 - x * P) (1 - x * b) (1 - x * c)
    = x ^ 2 * (NN P b c - x * (2 * (P * b * c))) := by unfold gramD NN; ring
theorem gramM2_scale (x P b c : ℝ) : gramM2 (1 - x * P) (1 - x * b) (1 - x * c)
    = x ^ 2 * (x * (2 * (P * b * c))) := by unfold gramM2; ring

theorem sqrt_gram {x P b c : ℝ} (hx : 0 < x) : √(gramD (1 - x * P) (1 - x * b) (1 - x * c))
    = x * √(NN P b c - x * (2 * (P * b * c))) := by
  rw [gram_scale, sqrt_mul (by positivity), sqrt_sq hx.le]
theorem sqrt_gramM2 {x P b c : ℝ} (hx : 0 < x) : √(gramM2 (1 - x * P) (1 - x * b) (1 - x * c))
    = x * √(x * (2 * (P * b * c))) := by
  rw [gramM2_scale, sqrt_mul (by positivity), sqrt_sq hx.le]

theorem height_scale {P b c x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h0 : 0 < P * b * c)
    (h : HeightGe 0.63 (1 - P) (1 - b) (1 - c)) :
    HeightGe 0.63 (1 - x * P) (1 - x * b) (1 - x * c) := by
  obtain ⟨h1, h2⟩ := h
  have e : gramD (1 - P) (1 - b) (1 - c) = NN P b c - 2 * (P * b * c) := by unfold gramD NN; ring
  rw [e] at h1 h2
  have hle : NN P b c - 2 * (P * b * c) ≤ NN P b c - x * (2 * (P * b * c)) := by nlinarith
  refine ⟨by rw [gram_scale]; exact mul_pos (by positivity) (by linarith), ?_⟩
  rw [gram_scale]
  have h3 : x * (2 * 0.63 ^ 2 * (P * b * c)) ≤ (1 - 0.63 ^ 2) * (NN P b c - x * (2 * (P * b * c))) := by
    have : x * (2 * 0.63 ^ 2 * (P * b * c)) ≤ 1 * (2 * 0.63 ^ 2 * (P * b * c)) :=
      mul_le_mul_of_nonneg_right hx1 (by positivity)
    have h2' : 2 * 0.63 ^ 2 * (P * b * c) ≤ (1 - 0.63 ^ 2) * (NN P b c - 2 * (P * b * c)) := by
      convert h2 using 2; ring
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]

theorem pos_of_height (h63 : Height63) (hG : GramThreeRows) {P b c x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hP : 1/2 ≤ x * P) (hb : 1/2 ≤ x * b) (hc : 1/2 ≤ x * c) (hP2 : P ≤ 2) (hb2 : b ≤ 2)
    (hc2 : c ≤ 2) (h : HeightGe 0.63 (1 - P) (1 - b) (1 - c)) : Pos x P b c := by
  have P0 : 0 < P := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have b0 : 0 < b := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have c0 : 0 < c := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have hh := height_scale hx hx1 (by positivity) h
  have a1 : |1 - x * P| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have a2 : |1 - x * b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have a3 : |1 - x * c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨-, -, -, k1, k2, k3, k4⟩ := h63 _ _ _ a1 a2 a3 hh
  obtain ⟨-, k5, k6⟩ := hG (1 - x * P) (1 - x * b) (1 - x * c) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [sqrt_gram hx] at k5 k6
  have hD := hh.1
  rw [gram_scale] at hD
  exact ⟨hx, hP, hb, hc, by linarith, by linarith, by linarith, by linarith,
    pos_of_mul_pos_right hD (by positivity), k5, k6⟩

/-- the signed angle along the motion -/
theorem sgn_path (hS : SgnArctan) {P b c x : ℝ} (h : Pos x P b c) :
    sgnAng (1 - x * P) (1 - x * b) (1 - x * c)
      = arctan ((b + c - P) / √(NN P b c - x * (2 * (P * b * c)))) := by
  have hφ := sqrt_pos.2 h.hN
  have hx := h.hx
  have hT : TriDots (1 - x * P) (1 - x * b) (1 - x * c) :=
    ⟨by linarith [h.hP'], by linarith [h.hP], by linarith [h.hb'], by linarith [h.hb],
      by linarith [h.hc'], by linarith [h.hc], by
        rw [gram_scale]; exact mul_pos (by positivity) h.hN⟩
  rw [hS _ _ _ hT, sqrt_gram hx]
  congr 1
  rw [show rdot (1 - x * P) (1 - x * b) (1 - x * c) = x * (b + c - P) by unfold rdot; ring]
  field_simp

theorem edge_path {P b c x : ℝ} (hx : 0 < x) :
    rdot (1 - x * P) (1 - x * b) (1 - x * c) / √(gramM2 (1 - x * P) (1 - x * b) (1 - x * c))
      = (b + c - P) / √(x * (2 * (P * b * c))) := by
  rw [sqrt_gramM2 hx,
    show rdot (1 - x * P) (1 - x * b) (1 - x * c) = x * (b + c - P) by unfold rdot; ring]
  exact mul_div_mul_left _ _ hx.ne'

/-- `Ψ` along the motion in terms of the dots. -/
theorem Psi_eq (hS : SgnArctan) {K a d e f P b c x : ℝ} (h : Pos x P b c) :
    Psi K a d e f P (b + c - P) (NN P b c) (2 * (P * b * c)) x =
      K * sgnAng (1 - x * P) (1 - x * b) (1 - x * c)
      - a * yy (1 - x * P) ^ 2 * (rdot (1 - x * P) (1 - x * b) (1 - x * c)
          / √(gramM2 (1 - x * P) (1 - x * b) (1 - x * c)))
      + (d * (1/2 - (1 - x * P)) + e * yy (1 - x * P) + f * yy (1 - x * P) ^ 2) := by
  rw [sgn_path hS h, edge_path h.hx]
  have : yy (1 - x * P) = max (x * P - 16/27) 0 := by unfold yy; congr 1; ring
  rw [this]; unfold Psi; ring

theorem pair_aux {p u v : ℝ} (hp : 1/2 ≤ p) (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) (hu' : u ≤ 1.207)
    (h : v + p - u ≤ 0) :
    0 ≤ u * (v + p - u) * (2 * (2 - v)) + 2 * (2 - u) * (v * (p + u - v)) := by
  have h1 : 1 ≤ p + u - v := by linarith
  have h2 : -0.207 ≤ v + p - u := by linarith
  have a1 : -(1.207 * 0.207) ≤ u * (v + p - u) := by nlinarith
  have a2 : 0.793 ≤ (2 - u) := by linarith
  have a3 : v ≤ v * (p + u - v) := by nlinarith
  have a4 : 0.793 * v ≤ (2 - u) * (v * (p + u - v)) := by nlinarith
  have a5 : u * (v + p - u) * (2 - v) ≥ -(1.207 * 0.207) * (2 - v) :=
    mul_le_mul_of_nonneg_right a1 (by linarith)
  nlinarith

theorem pair_nonneg {p u v : ℝ} (hp : 1/2 ≤ p) (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) (_ : p ≤ 1.207)
    (hu' : u ≤ 1.207) (hv' : v ≤ 1.207) :
    0 ≤ u * (v + p - u) * (2 * (2 - v)) + 2 * (2 - u) * (v * (p + u - v)) := by
  rcases le_total (v + p - u) 0 with h | h
  · exact pair_aux hp hu hv hu' h
  rcases le_total (p + u - v) 0 with h' | h'
  · have := pair_aux hp hv hu hv' (by linarith : u + p - v ≤ 0)
    nlinarith
  · have a1 : 0 ≤ u * (v + p - u) * (2 * (2 - v)) :=
      mul_nonneg (mul_nonneg (by linarith) h) (by linarith)
    have a2 : 0 ≤ 2 * (2 - u) * (v * (p + u - v)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) h')
    linarith

/-- The angle opposite `P` does not decrease in `x`. -/
theorem ang_mono (hS : SgnArctan) {P b c x : ℝ} (h1 : x ≤ 1)
    (h : ∀ y ∈ Icc x 1, Pos y P b c) :
    ang (1 - x * P) (1 - x * b) (1 - x * c) ≤ ang (1 - 1 * P) (1 - 1 * b) (1 - 1 * c) := by
  have hh := h x ⟨le_rfl, h1⟩
  have h1' := h 1 ⟨h1, le_rfl⟩
  have P0 : 0 < P := by linarith [h1'.hP]
  have b0 : 0 < b := by linarith [h1'.hb]
  have c0 : 0 < c := by linarith [h1'.hc]
  have hm1 : 0 < 2 * (b * c * P) := by positivity
  have hm2 : 0 < 2 * (c * P * b) := by positivity
  have e : ∀ y ∈ Icc x 1, ang (1 - y * P) (1 - y * b) (1 - y * c) =
      Psi 1 0 0 0 0 b (c + P - b) (NN b c P) (2 * (b * c * P)) y
      + Psi 1 0 0 0 0 c (P + b - c) (NN c P b) (2 * (c * P * b)) y := by
    intro y hy
    rw [Psi_eq hS (h y hy).rot, Psi_eq hS (h y hy).rot.rot, ang_eq_sgn]; ring
  rw [e x ⟨le_rfl, h1⟩, e 1 ⟨h1, le_rfl⟩]
  refine mono_of_left (f := fun y => Psi 1 0 0 0 0 b (c + P - b) (NN b c P) (2 * (b * c * P)) y
      + Psi 1 0 0 0 0 c (P + b - c) (NN c P b) (2 * (c * P * b)) y)
    (f' := fun y => Psi' 1 0 0 0 0 b (c + P - b) (NN b c P) (2 * (b * c * P)) y
      + Psi' 1 0 0 0 0 c (P + b - c) (NN c P b) (2 * (c * P * b)) y) h1 ?_ ?_ ?_
  · exact (cont_Psi hm1 fun y hy => ⟨(h y hy).hx, (h y hy).rot.hN⟩).add
      (cont_Psi hm2 fun y hy => ⟨(h y hy).hx, (h y hy).rot.rot.hN⟩)
  · intro y hy
    exact (hasDeriv_Psi b0 hm1 (h y hy).hx (h y hy).rot.hN).add
      (hasDeriv_Psi c0 hm2 (h y hy).hx (h y hy).rot.rot.hN)
  · intro y hy
    have k := h y hy
    have k1 := k.rot
    have k2 := k.rot.rot
    have g1 := Psi'_ge (K := 1) (a := 0) (l := 0) (L := 0) (d := 0) (e := 0) (f := 0) le_rfl k1.hx
      k1.hP k1.hb k1.hc k1.hP' (by linarith [k1.hs]) k1.hN
    have g2 := Psi'_ge (K := 1) (a := 0) (l := 0) (L := 0) (d := 0) (e := 0) (f := 0) le_rfl k2.hx
      k2.hP k2.hb k2.hc k2.hP' (by linarith [k2.hs]) k2.hN
    have n1 := k1.hN
    have n2 := k2.hN
    have ee : NN c P b - y * (2 * (c * P * b)) = NN b c P - y * (2 * (b * c * P)) := by
      unfold NN; ring
    unfold TT at g1 g2
    simp only [zero_mul, mul_zero, add_zero, ite_self, sub_zero, one_mul] at g1 g2
    change _ ≤ y ^ 2 * √(NN b c P - y * (2 * (b * c * P))) *
      Psi' 1 0 0 0 0 b (c + P - b) (NN b c P) (2 * (b * c * P)) y at g1
    change _ ≤ y ^ 2 * √(NN c P b - y * (2 * (c * P * b))) *
      Psi' 1 0 0 0 0 c (P + b - c) (NN c P b) (2 * (c * P * b)) y at g2
    rw [ee] at g2
    have hf : 0 < y ^ 2 * √(NN b c P - y * (2 * (b * c * P))) := by
      have := sqrt_pos.2 n1; have := k.hx; positivity
    refine nonneg_of_mul_nonneg_right ?_ hf
    rw [mul_add]
    refine le_trans ?_ (add_le_add g1 g2)
    have q1 : 0 < 2 * (2 - y * b) := by linarith [k.hb']
    have q2 : 0 < 2 * (2 - y * c) := by linarith [k.hc']
    rw [div_add_div _ _ q1.ne' q2.ne']
    refine div_nonneg ?_ (by positivity)
    have := k.hP; have := k.hb; have := k.hc; have := k.hP'; have := k.hb'; have := k.hc'
    generalize y * P = p at *
    generalize y * b = u at *
    generalize y * c = v at *
    exact pair_nonneg ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

theorem TT_affine (K a l L d e f B p q X Y : ℝ) : TT K a l L d e f B p q X Y
    = (1 - B) / 0.41 * TT K a l L d e f 0.59 p q X Y + (B - 0.59) / 0.41 * TT K a l L d e f 1 p q X Y := by
  unfold TT; ring

/-- The smooth majorant of the change does not decrease in `x`. -/
theorem sum_mono {P b c x K₁ K₂ K₃ a₁ a₂ a₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃ l₁ l₂ l₃ : ℝ}
    (h1 : x ≤ 1) (h : ∀ y ∈ Icc x 1, Pos y P b c)
    (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂) (K3 : 0 ≤ K₃) (A1 : 0 ≤ a₁) (A2 : 0 ≤ a₂) (A3 : 0 ≤ a₃)
    (s1 : K₁ + a₁ + |l₁| + |l₂ + l₃| + |d₁| + |e₁| + |f₁| ≤ 6)
    (s2 : K₂ + a₂ + |l₂| + |l₃ + l₁| + |d₂| + |e₂| + |f₂| ≤ 6)
    (s3 : K₃ + a₃ + |l₃| + |l₁ + l₂| + |d₃| + |e₃| + |f₃| ≤ 6)
    (hr : ∀ B, B = 0.59 ∨ B = 1 → ∃ m₁ m₂ m₃ : ℝ, 0.009 ≤ m₁ + m₂ + m₃ ∧
      Rows K₁ a₁ l₁ (l₂ + l₃) d₁ e₁ f₁ B m₁ ∧ Rows K₂ a₂ l₂ (l₃ + l₁) d₂ e₂ f₂ B m₂ ∧
      Rows K₃ a₃ l₃ (l₁ + l₂) d₃ e₃ f₃ B m₃) :
    Psi K₁ a₁ d₁ e₁ f₁ P (b + c - P) (NN P b c) (2 * (P * b * c)) x
      + Psi K₂ a₂ d₂ e₂ f₂ b (c + P - b) (NN b c P) (2 * (b * c * P)) x
      + Psi K₃ a₃ d₃ e₃ f₃ c (P + b - c) (NN c P b) (2 * (c * P * b)) x ≤
    Psi K₁ a₁ d₁ e₁ f₁ P (b + c - P) (NN P b c) (2 * (P * b * c)) 1
      + Psi K₂ a₂ d₂ e₂ f₂ b (c + P - b) (NN b c P) (2 * (b * c * P)) 1
      + Psi K₃ a₃ d₃ e₃ f₃ c (P + b - c) (NN c P b) (2 * (c * P * b)) 1 := by
  have h1' := h 1 ⟨h1, le_rfl⟩
  have P0 : 0 < P := by linarith [h1'.hP]
  have b0 : 0 < b := by linarith [h1'.hb]
  have c0 : 0 < c := by linarith [h1'.hc]
  have hm0 : 0 < 2 * (P * b * c) := by positivity
  have hm1 : 0 < 2 * (b * c * P) := by positivity
  have hm2 : 0 < 2 * (c * P * b) := by positivity
  refine mono_of_left
    (f := fun y => Psi K₁ a₁ d₁ e₁ f₁ P (b + c - P) (NN P b c) (2 * (P * b * c)) y
      + Psi K₂ a₂ d₂ e₂ f₂ b (c + P - b) (NN b c P) (2 * (b * c * P)) y
      + Psi K₃ a₃ d₃ e₃ f₃ c (P + b - c) (NN c P b) (2 * (c * P * b)) y)
    (f' := fun y => Psi' K₁ a₁ d₁ e₁ f₁ P (b + c - P) (NN P b c) (2 * (P * b * c)) y
      + Psi' K₂ a₂ d₂ e₂ f₂ b (c + P - b) (NN b c P) (2 * (b * c * P)) y
      + Psi' K₃ a₃ d₃ e₃ f₃ c (P + b - c) (NN c P b) (2 * (c * P * b)) y) h1 ?_ ?_ ?_
  · exact ((cont_Psi hm0 fun y hy => ⟨(h y hy).hx, (h y hy).hN⟩).add
      (cont_Psi hm1 fun y hy => ⟨(h y hy).hx, (h y hy).rot.hN⟩)).add
      (cont_Psi hm2 fun y hy => ⟨(h y hy).hx, (h y hy).rot.rot.hN⟩)
  · intro y hy
    exact ((hasDeriv_Psi P0 hm0 (h y hy).hx (h y hy).hN).add
      (hasDeriv_Psi b0 hm1 (h y hy).hx (h y hy).rot.hN)).add
      (hasDeriv_Psi c0 hm2 (h y hy).hx (h y hy).rot.rot.hN)
  · intro y hy
    have k := h y hy
    have k1 := k.rot
    have k2 := k.rot.rot
    have g0 := Psi'_ge (K := K₁) (a := a₁) (l := l₁) (L := l₂ + l₃) (d := d₁) (e := e₁) (f := f₁) A1
      k.hx k.hP k.hb k.hc k.hP' (by linarith [k.hs]) k.hN
    have g1 := Psi'_ge (K := K₂) (a := a₂) (l := l₂) (L := l₃ + l₁) (d := d₂) (e := e₂) (f := f₂) A2
      k1.hx k1.hP k1.hb k1.hc k1.hP' (by linarith [k1.hs]) k1.hN
    have g2 := Psi'_ge (K := K₃) (a := a₃) (l := l₃) (L := l₁ + l₂) (d := d₃) (e := e₃) (f := f₃) A3
      k2.hx k2.hP k2.hb k2.hc k2.hP' (by linarith [k2.hs]) k2.hN
    have b0 := fun B m (hB : B = 0.59 ∨ B = 1) => corner_bound (K := K₁) (a := a₁) (l := l₁)
      (L := l₂ + l₃) (d := d₁) (e := e₁) (f := f₁) (B := B) (m := m) (p := y * P) (q := y * b + y * c)
      K1 A1 (by rcases hB with h | h <;> rw [h] <;> norm_num)
      (by rcases hB with h | h <;> rw [h] <;> norm_num) s1
    have b1 := fun B m (hB : B = 0.59 ∨ B = 1) => corner_bound (K := K₂) (a := a₂) (l := l₂)
      (L := l₃ + l₁) (d := d₂) (e := e₂) (f := f₂) (B := B) (m := m) (p := y * b) (q := y * c + y * P)
      K2 A2 (by rcases hB with h | h <;> rw [h] <;> norm_num)
      (by rcases hB with h | h <;> rw [h] <;> norm_num) s2
    have b2 := fun B m (hB : B = 0.59 ∨ B = 1) => corner_bound (K := K₃) (a := a₃) (l := l₃)
      (L := l₁ + l₂) (d := d₃) (e := e₃) (f := f₃) (B := B) (m := m) (p := y * c) (q := y * P + y * b)
      K3 A3 (by rcases hB with h | h <;> rw [h] <;> norm_num)
      (by rcases hB with h | h <;> rw [h] <;> norm_num) s3
    have hP := k.hP; have hb := k.hb; have hc := k.hc; have hs := k.hs
    have low : ∀ B, B = 0.59 ∨ B = 1 → 0 ≤
        TT K₁ a₁ l₁ (l₂ + l₃) d₁ (if 16/27 < y * P then e₁ else 0) f₁ B (y * P) (y * b + y * c) (y * P * (y * b + y * c - y * P) / (2 * (2 - y * P)))
          (max (y * P - 16/27) 0 * (2 * (y * P) - max (y * P - 16/27) 0/2) *
            (LL (y * P) (y * b + y * c) / (1.714 - y * P)))
        + TT K₂ a₂ l₂ (l₃ + l₁) d₂ (if 16/27 < y * b then e₂ else 0) f₂ B (y * b) (y * c + y * P) (y * b * (y * c + y * P - y * b) / (2 * (2 - y * b)))
          (max (y * b - 16/27) 0 * (2 * (y * b) - max (y * b - 16/27) 0/2) *
            (LL (y * b) (y * c + y * P) / (1.714 - y * b)))
        + TT K₃ a₃ l₃ (l₁ + l₂) d₃ (if 16/27 < y * c then e₃ else 0) f₃ B (y * c) (y * P + y * b) (y * c * (y * P + y * b - y * c) / (2 * (2 - y * c)))
          (max (y * c - 16/27) 0 * (2 * (y * c) - max (y * c - 16/27) 0/2) *
            (LL (y * c) (y * P + y * b) / (1.714 - y * c))) := by
      intro B hB
      obtain ⟨m1, m2, m3, hm, r1, r2, r3⟩ := hr B hB
      have := b0 B m1 hB r1 hP k.hP' (by linarith) (by linarith)
      have := b1 B m2 hB r2 hb k.hb' (by linarith) (by linarith)
      have := b2 B m3 hB r3 hc k.hc' (by linarith) (by linarith)
      linarith
    have low1 := low _ (Or.inl rfl)
    have low2 := low _ (Or.inr rfl)
    change _ ≤ y ^ 2 * √(NN P b c - y * (2 * (P * b * c))) *
      Psi' K₁ a₁ d₁ e₁ f₁ P (b + c - P) (NN P b c) (2 * (P * b * c)) y at g0
    change _ ≤ y ^ 2 * √(NN b c P - y * (2 * (b * c * P))) *
      Psi' K₂ a₂ d₂ e₂ f₂ b (c + P - b) (NN b c P) (2 * (b * c * P)) y at g1
    change _ ≤ y ^ 2 * √(NN c P b - y * (2 * (c * P * b))) *
      Psi' K₃ a₃ d₃ e₃ f₃ c (P + b - c) (NN c P b) (2 * (c * P * b)) y at g2
    change TT _ _ _ _ _ _ _ (y * √(NN P b c - y * (2 * (P * b * c)))) _ _ _ _ + _ - _ ≤ _ at g0
    change TT _ _ _ _ _ _ _ (y * √(NN b c P - y * (2 * (b * c * P)))) _ _ _ _ + _ - _ ≤ _ at g1
    change TT _ _ _ _ _ _ _ (y * √(NN c P b - y * (2 * (c * P * b)))) _ _ _ _ + _ - _ ≤ _ at g2
    have ee1 : NN b c P - y * (2 * (b * c * P)) = NN P b c - y * (2 * (P * b * c)) := by
      unfold NN; ring
    have ee2 : NN c P b - y * (2 * (c * P * b)) = NN P b c - y * (2 * (P * b * c)) := by
      unfold NN; ring
    rw [ee1] at g1
    rw [ee2] at g2
    have hF0 := k.F0
    have hF1 := k.F1
    have hf : 0 < y ^ 2 * √(NN P b c - y * (2 * (P * b * c))) := by
      have := sqrt_pos.2 k.hN; have := k.hx; positivity
    refine nonneg_of_mul_nonneg_right ?_ hf
    rw [TT_affine] at g0 g1 g2
    generalize y * √(NN P b c - y * (2 * (P * b * c))) = F at *
    have w1 := mul_nonneg (div_nonneg (sub_nonneg.2 hF1) (by norm_num) : (0:ℝ) ≤ (1 - F) / 0.41) low1
    have w2 := mul_nonneg (div_nonneg (sub_nonneg.2 hF0) (by norm_num) : (0:ℝ) ≤ (F - 0.59) / 0.41) low2
    linarith

theorem gamma_le {α β : ℝ} (h : α ≤ β) :
    min Ggap (max (β - Astar) 0) - min Ggap (max (α - Astar) 0) ≤ β - α := by
  rcases min_cases Ggap (max (β - Astar) 0) with h1 | h1 <;>
  rcases min_cases Ggap (max (α - Astar) 0) with h2 | h2 <;>
  rcases max_cases (β - Astar) 0 with h3 | h3 <;>
  rcases max_cases (α - Astar) 0 with h4 | h4 <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h4.1]

theorem motion_of_trig (h63 : Height63) (hG : GramThreeRows) (hS : SgnArctan) : Motion := by
  intro R₀ w g A D E H l t hT hab ht hh
  obtain ⟨P, hPdef⟩ : ∃ P : Fin 3 → ℝ, P = fun i => 1 - t i := ⟨_, rfl⟩
  have hP : ∀ i, 1/2 ≤ P i := fun i => by rw [hPdef]; linarith [ht i]
  have hP2 : ∀ i, P i ≤ 2 := fun i => by rw [hPdef]; linarith [(abs_le.1 (hab i)).1]
  have htP : t = fun i => 1 - 1 * P i := by rw [hPdef]; funext i; ring
  obtain ⟨j, hj⟩ := Finite.exists_min P
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / 2 / P j := ⟨_, rfl⟩
  have Pj : 0 < P j := by linarith [hP j]
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxj : x * P j = 1/2 := by rw [hx]; field_simp
  have hx1 : x ≤ 1 := by rw [hx, div_le_one Pj]; exact hP j
  have hh' : HeightGe 0.63 (1 - P 0) (1 - P 1) (1 - P 2) := by simpa [hPdef] using hh
  have hge : ∀ y, x ≤ y → ∀ i, 1/2 ≤ y * P i := fun y hy i => by
    rw [← hxj]; exact mul_le_mul hy (hj i) Pj.le (hx0.le.trans hy)
  have hpos : ∀ y ∈ Icc x 1, Pos y (P 0) (P 1) (P 2) := fun y hy =>
    pos_of_height h63 hG (hx0.trans_le hy.1) hy.2 (hge y hy.1 0) (hge y hy.1 1) (hge y hy.1 2)
      (hP2 0) (hP2 1) (hP2 2) hh'
  have q0 : 0 < P 0 := by linarith [hP 0]
  have q1 : 0 < P 1 := by linarith [hP 1]
  have q2 : 0 < P 2 := by linarith [hP 2]
  refine ⟨fun i => 1 - x * P i, ?_, ?_, ⟨j, by simp only [hxj]; norm_num⟩, ?_,
    height_scale hx0 hx1 (by positivity) hh', ?_⟩
  · intro i
    have := hge x le_rfl i
    have : x * P i ≤ 1 * P i := mul_le_mul_of_nonneg_right hx1 (by linarith [hP i])
    have := hP2 i
    rw [abs_le]; constructor <;> linarith
  · intro i; linarith [hge x le_rfl i]
  · intro i
    have : x * P i ≤ 1 * P i := mul_le_mul_of_nonneg_right hx1 (by linarith [hP i])
    rw [htP]; linarith
  · have pp := hpos x ⟨le_rfl, hx1⟩
    have p1 := hpos 1 ⟨hx1, le_rfl⟩
    have m0 := ang_mono hS hx1 hpos
    have m1 := ang_mono hS hx1 fun y hy => (hpos y hy).rot
    have m2 := ang_mono hS hx1 fun y hy => (hpos y hy).rot.rot
    have gl := hT.g_le
    have s0 := hT.size 0
    have s1 := hT.size 1
    have s2 := hT.size 2
    have i1 : (0 + 1 : Fin 3) = 1 := rfl
    have i2 : (0 + 2 : Fin 3) = 2 := rfl
    have i3 : (1 + 1 : Fin 3) = 2 := rfl
    have i4 : (1 + 2 : Fin 3) = 0 := rfl
    have i5 : (2 + 1 : Fin 3) = 0 := rfl
    have i6 : (2 + 2 : Fin 3) = 1 := rfl
    simp only [i1, i2, i3, i4, i5, i6] at s0 s1 s2
    have key := sum_mono hx1 hpos (l₁ := l 0) (l₂ := l 1) (l₃ := l 2)
      (by linarith [gl 1, gl 2]) (by linarith [gl 2, gl 0]) (by linarith [gl 0, gl 1])
      (hT.A_nonneg 0) (hT.A_nonneg 1) (hT.A_nonneg 2) s0 s1 s2 (by
        intro B hB
        obtain ⟨m, hm, hr⟩ := hT.rows B hB
        rw [Fin.sum_univ_three] at hm
        exact ⟨m 0, m 1, m 2, hm, hr 0, hr 1, hr 2⟩)
    rw [Psi_eq hS pp, Psi_eq hS pp.rot, Psi_eq hS pp.rot.rot, Psi_eq hS p1, Psi_eq hS p1.rot,
      Psi_eq hS p1.rot.rot] at key
    have n0 := mul_le_mul_of_nonneg_left (gamma_le m0) (hT.g_nonneg 0)
    have n1 := mul_le_mul_of_nonneg_left (gamma_le m1) (hT.g_nonneg 1)
    have n2 := mul_le_mul_of_nonneg_left (gamma_le m2) (hT.g_nonneg 2)
    rw [htP]
    unfold zeroScore corner
    simp only [Fin.sum_univ_three, i1, i2, i3, i4, i5, i6]
    simp only [ang_eq_sgn] at n0 n1 n2 ⊢
    linarith

end KeplerHand.ThreeRows
