module

public import KeplerHand.VolSpoke.Ends1
public import KeplerHand.VolSpoke.Ends2
public import KeplerHand.VolSpoke.Ends3

/-! Piece ENDS: interpolation in the four squared lengths and the three ranges. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
namespace Ends

theorem step {f : ℝ → ℝ} {y₁ y₂ κ y A B : ℝ} (h : ChordB f y₁ y₂ κ) (h0 : 0 < y₁) (h12 : y₁ < y₂)
    (hy : y₁ ≤ y ∧ y ≤ y₂) (h1 : A + B * y₁ ^ 2 ≤ f y₁) (h2 : A + B * y₂ ^ 2 ≤ f y₂) :
    A + B * y ^ 2 - κ * ((y ^ 2 - y₁ ^ 2) * (y₂ ^ 2 - y ^ 2)) ≤ f y := by
  have hc := h y hy.1 hy.2
  have hD : 0 < y₂ ^ 2 - y₁ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h12 h0.le two_ne_zero)
  have a1 : 0 ≤ y ^ 2 - y₁ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ h0.le hy.1 2)
  have a2 : 0 ≤ y₂ ^ 2 - y ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (h0.le.trans hy.1) hy.2 2)
  have m1 := mul_le_mul_of_nonneg_left h1 a2
  have m2 := mul_le_mul_of_nonneg_left h2 a1
  refine le_of_mul_le_mul_left ?_ hD
  linear_combination m1 + m2 + hc

theorem quarter (Y A B : ℝ) : (Y - A) * (B - Y) ≤ (B - A) ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * Y - A - B)]

theorem ChordB_comb {f g : ℝ → ℝ} {y₁ y₂ κ μ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ChordB f y₁ y₂ κ) (hg : ChordB g y₁ y₂ μ) :
    ChordB (fun y => a * f y + b * g y) y₁ y₂ (a * κ + b * μ) := by
  intro y h1 h2
  have m1 := mul_le_mul_of_nonneg_left (hf y h1 h2) ha
  have m2 := mul_le_mul_of_nonneg_left (hg y h1 h2) hb
  linear_combination m1 + m2

/-- interpolation in the four squared lengths one after another -/
theorem box4 {F : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ q₁ q₂ a₁ a₂ z₁ z₂ κ c₀ cx ca cz : ℝ}
    (x0 : 0 < x₁) (q0 : 0 < q₁) (a0 : 0 < a₁) (z0 : 0 < z₁)
    (x12 : x₁ < x₂) (q12 : q₁ < q₂) (a12 : a₁ < a₂) (z12 : z₁ < z₂)
    (hx : ∀ q a z, (q₁ ≤ q ∧ q ≤ q₂) → (a₁ ≤ a ∧ a ≤ a₂) → (z₁ ≤ z ∧ z ≤ z₂) →
      ChordB (fun x => F x q a z) x₁ x₂ κ)
    (hq : ∀ x a z, (x₁ ≤ x ∧ x ≤ x₂) → (a₁ ≤ a ∧ a ≤ a₂) → (z₁ ≤ z ∧ z ≤ z₂) →
      ChordB (fun q => F x q a z) q₁ q₂ κ)
    (ha : ∀ x q z, (x₁ ≤ x ∧ x ≤ x₂) → (q₁ ≤ q ∧ q ≤ q₂) → (z₁ ≤ z ∧ z ≤ z₂) →
      ChordB (fun a => F x q a z) a₁ a₂ κ)
    (hz : ∀ x q a, (x₁ ≤ x ∧ x ≤ x₂) → (q₁ ≤ q ∧ q ≤ q₂) → (a₁ ≤ a ∧ a ≤ a₂) →
      ChordB (fun z => F x q a z) z₁ z₂ κ)
    (hc : ∀ x q a z, (x = x₁ ∨ x = x₂) → (q = q₁ ∨ q = q₂) → (a = a₁ ∨ a = a₂) →
      (z = z₁ ∨ z = z₂) → c₀ + cx * x ^ 2 + ca * a ^ 2 + cz * z ^ 2 ≤ F x q a z)
    {x q a z : ℝ} (hxm : x₁ ≤ x ∧ x ≤ x₂) (hqm : q₁ ≤ q ∧ q ≤ q₂) (ham : a₁ ≤ a ∧ a ≤ a₂)
    (hzm : z₁ ≤ z ∧ z ≤ z₂) :
    c₀ + cx * x ^ 2 + ca * a ^ 2 + cz * z ^ 2 - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2))
      - κ * ((q ^ 2 - q₁ ^ 2) * (q₂ ^ 2 - q ^ 2)) - κ * ((a ^ 2 - a₁ ^ 2) * (a₂ ^ 2 - a ^ 2))
      - κ * ((z ^ 2 - z₁ ^ 2) * (z₂ ^ 2 - z ^ 2)) ≤ F x q a z := by
  have mem : ∀ {t u v : ℝ}, u < v → (t = u ∨ t = v) → u ≤ t ∧ t ≤ v := by
    rintro t u v h (rfl | rfl) <;> constructor <;> linarith
  have s1 : ∀ q a z, (q = q₁ ∨ q = q₂) → (a = a₁ ∨ a = a₂) → (z = z₁ ∨ z = z₂) →
      (c₀ + ca * a ^ 2 + cz * z ^ 2) + cx * x ^ 2
        - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2)) ≤ F x q a z := by
    intro q a z h1 h2 h3
    refine step (hx q a z (mem q12 h1) (mem a12 h2) (mem z12 h3)) x0 x12 hxm ?_ ?_
    · linarith [hc x₁ q a z (Or.inl rfl) h1 h2 h3]
    · linarith [hc x₂ q a z (Or.inr rfl) h1 h2 h3]
  have s2 : ∀ a z, (a = a₁ ∨ a = a₂) → (z = z₁ ∨ z = z₂) →
      ((c₀ + ca * a ^ 2 + cz * z ^ 2) + cx * x ^ 2
        - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2))) + 0 * q ^ 2
        - κ * ((q ^ 2 - q₁ ^ 2) * (q₂ ^ 2 - q ^ 2)) ≤ F x q a z := by
    intro a z h2 h3
    refine step (hq x a z hxm (mem a12 h2) (mem z12 h3)) q0 q12 hqm ?_ ?_
    · linarith [s1 q₁ a z (Or.inl rfl) h2 h3]
    · linarith [s1 q₂ a z (Or.inr rfl) h2 h3]
  have s3 : ∀ z, (z = z₁ ∨ z = z₂) →
      (c₀ + cz * z ^ 2 + cx * x ^ 2 - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2))
        - κ * ((q ^ 2 - q₁ ^ 2) * (q₂ ^ 2 - q ^ 2))) + ca * a ^ 2
        - κ * ((a ^ 2 - a₁ ^ 2) * (a₂ ^ 2 - a ^ 2)) ≤ F x q a z := by
    intro z h3
    refine step (ha x q z hxm hqm (mem z12 h3)) a0 a12 ham ?_ ?_
    · linarith [s2 a₁ z (Or.inl rfl) h3]
    · linarith [s2 a₂ z (Or.inr rfl) h3]
  have s4 : (c₀ + cx * x ^ 2 + ca * a ^ 2 - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2))
        - κ * ((q ^ 2 - q₁ ^ 2) * (q₂ ^ 2 - q ^ 2))
        - κ * ((a ^ 2 - a₁ ^ 2) * (a₂ ^ 2 - a ^ 2))) + cz * z ^ 2
        - κ * ((z ^ 2 - z₁ ^ 2) * (z₂ ^ 2 - z ^ 2)) ≤ F x q a z := by
    refine step (hz x q a hxm hqm ham) z0 z12 hzm ?_ ?_
    · linarith [s3 z₁ (Or.inl rfl)]
    · linarith [s3 z₂ (Or.inr rfl)]
  linarith

theorem Uu_symm {p : ℝ} (hp : p ≠ 0) (y j : ℝ) : Uu p j y = 1 - Uu p y j := by
  unfold Uu; field_simp; ring

theorem rr_symm {p : ℝ} (hp : p ≠ 0) (y j : ℝ) : rr p j y = rr p y j := by
  unfold rr Uu; field_simp; ring

/-- the symmetry `(x,z) ↔ (q,a)` -/
theorem Phi_swap (α f₁ f₂ g g' x q a b z dx dq da dz : ℝ) {p : ℝ} (hp : p ≠ 0) :
    Phi α f₁ f₂ g g' x p q a b z dx dq da dz = Phi α f₁ f₂ g g' q p x z b a dq dx dz da := by
  have h : hh q p x z b a = hh x p q a b z := by
    unfold hh Uu; field_simp; ring
  have e : EE q p x z b a = EE x p q a b z := by unfold EE; ring
  unfold Phi
  rw [h, e, rr_symm hp x q, rr_symm hp z a, Uu_symm hp x q, Uu_symm hp z a]
  ring

/-- the symmetry `(x,q,g) ↔ (z,a,g')` -/
theorem Phi_face (α f₁ f₂ g g' x q a b z dx dq da dz p : ℝ) :
    Phi α f₁ f₂ g g' x p q a b z dx dq da dz = Phi α f₁ f₂ g' g z p a q b x dz da dq dx := by
  have h : hh z p a q b x = hh x p q a b z := by unfold hh; ring
  have e : EE z p a q b x = EE x p q a b z := by unfold EE; ring
  unfold Phi
  rw [h, e]
  ring

theorem rr_nonneg {p y j : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hy : Dom y) (hj : Dom j) :
    0 ≤ rr p y j := by
  have b1 : y < 2.83 := by nlinarith [hy.1, hy.2]
  have b2 : j < 2.83 := by nlinarith [hj.1, hj.2]
  have h1 := hy.1
  have h2 := hj.1
  have hr : rr p y j =
      ((y + (j - p)) * (y - (j - p)) * (y + (j + p)) * (j + p - y)) / (4 * p ^ 2) := by
    have : p ≠ 0 := by linarith
    unfold rr Uu; field_simp; ring
  rw [hr]
  have : 0 < y + (j - p) := by linarith
  have : 0 < y - (j - p) := by linarith
  have : 0 < j + p - y := by linarith
  have : 0 < y + (j + p) := by linarith
  positivity

theorem Uu_mem {p y j : ℝ} (hp0 : 2 ≤ p) (hy : Dom y) (hj : Dom j) :
    0 ≤ Uu p y j ∧ Uu p y j ≤ 1 := by
  have h1 : 4 ≤ y ^ 2 := by nlinarith [hy.1]
  have h2 : 4 ≤ j ^ 2 := by nlinarith [hj.1]
  have h3 : 4 ≤ p ^ 2 := by nlinarith
  have := hy.2
  have := hj.2
  unfold Uu
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]; linarith

/-- `|y² - j²| ≤ y² + j² - 8`, that is `|X| ≤ max(x², q²) - 4` -/
theorem abs_diff_le {y j : ℝ} (hy : Dom y) (hj : Dom j) : |y ^ 2 - j ^ 2| ≤ y ^ 2 + j ^ 2 - 8 := by
  have h1 : 4 ≤ y ^ 2 := by nlinarith [hy.1]
  have h2 : 4 ≤ j ^ 2 := by nlinarith [hj.1]
  rw [abs_le]; constructor <;> linarith

/-- `h > 0` at `b = 2`: with `X = x² - q²`, `Y = z² - a²` one has `|Y| ≤ 4 ≤ p²`, so `4h ≥ 8 - p²`. -/
theorem hh_pos {p x q a z : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hx : Dom x) (hq : Dom q)
    (ha : Dom a) (hz : Dom z) : 0 < hh x p q a 2 z := by
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  have hp8 : p ^ 2 < 8 := by nlinarith
  have hpp : 0 < p ^ 2 := by linarith
  have hX := abs_diff_le hx hq
  have hYs := abs_diff_le hz ha
  have hY : |z ^ 2 - a ^ 2| ≤ p ^ 2 := by
    have h1 : 4 ≤ z ^ 2 := by nlinarith [hz.1]
    have h2 : 4 ≤ a ^ 2 := by nlinarith [ha.1]
    rw [abs_le]; constructor <;> linarith [hz.2, ha.2]
  have e : 4 * hh x p q a 2 z = x ^ 2 + q ^ 2 + z ^ 2 + a ^ 2 - 8 - p ^ 2
      + (x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2) / p ^ 2 := by
    have : p ≠ 0 := by linarith
    unfold hh Uu; field_simp; ring
  have hXY : -|x ^ 2 - q ^ 2| ≤ (x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2) / p ^ 2 := by
    rw [le_div_iff₀ hpp]
    have h1 := neg_abs_le ((x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2))
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hY (abs_nonneg (x ^ 2 - q ^ 2))
    linarith
  have := abs_nonneg (z ^ 2 - a ^ 2)
  linarith

theorem hh_nonneg {p x q a z : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hx : Dom x) (hq : Dom q)
    (ha : Dom a) (hz : Dom z) : 0 ≤ hh x p q a 2 z := (hh_pos hp0 hp1 hx hq ha hz).le

/-- `λ_z ≤ 1` and `λ_a ≤ 1` at `b = 2` -/
theorem lam_le {p x q a z : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hx : Dom x) (hq : Dom q)
    (ha : Dom a) (hz : Dom z) :
    Uu p x q - (1 - Uu p z a) * (hh x p q a 2 z / rr p z a) ≤ 1 ∧
    1 - Uu p x q - Uu p z a * (hh x p q a 2 z / rr p z a) ≤ 1 := by
  have u := Uu_mem hp0 hx hq
  have v := Uu_mem hp0 hz ha
  have w := div_nonneg (hh_nonneg hp0 hp1 hx hq ha hz) (rr_nonneg hp0 hp1 hz ha)
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 v.2) w]
  · nlinarith [mul_nonneg v.1 w]

/-- `λ_x ≤ 1` and `λ_q ≤ 1` at `b = 2`, by the symmetry `(x,q) ↔ (z,a)` -/
theorem lam_le_xq {p x q a z : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hx : Dom x) (hq : Dom q)
    (ha : Dom a) (hz : Dom z) :
    Uu p z a - (1 - Uu p x q) * (hh x p q a 2 z / rr p x q) ≤ 1 ∧
    1 - Uu p z a - Uu p x q * (hh x p q a 2 z / rr p x q) ≤ 1 := by
  have h : hh x p q a 2 z = hh z p a q 2 x := by unfold hh; ring
  rw [h]
  exact lam_le hp0 hp1 hz ha hq hx

/-- leaving out `δ_z` and `δ_a` -/
theorem Phi_drop {α f₁ f₂ g g' p x q a z dx dq da dz : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464)
    (hx : Dom x) (hq : Dom q) (ha : Dom a) (hz : Dom z) (hda : 0 ≤ da) (hdz : 0 ≤ dz) :
    Phi α f₁ f₂ g g' x p q a 2 z dx dq 0 0 - dz * z - da * a
      ≤ Phi α f₁ f₂ g g' x p q a 2 z dx dq da dz := by
  obtain ⟨l1, l2⟩ := lam_le hp0 hp1 hx hq ha hz
  have h1 : 0 ≤ dz * z := mul_nonneg hdz (by linarith [hz.1])
  have h2 : 0 ≤ da * a := mul_nonneg hda (by linarith [ha.1])
  have m1 := mul_le_mul_of_nonneg_left l1 h1
  have m2 := mul_le_mul_of_nonneg_left l2 h2
  unfold Phi
  linear_combination m1 + m2

theorem drop_cost {y d : ℝ} (hy : Dom y) (hd : d ≤ 0.124457 * max (y - 2.52) 0) :
    d * y ≤ 0.011 * (y ^ 2 - 4) ^ 2 := by
  have h1 := hy.1
  have b1 : y < 2.8285 := by nlinarith [hy.2]
  have h2 : d * y ≤ 0.124457 * max (y - 2.52) 0 * y := mul_le_mul_of_nonneg_right hd (by linarith)
  refine h2.trans ?_
  rcases le_total (y - 2.52) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (y ^ 2 - 4)]
  · rw [max_eq_left h]
    have e1 : 2.08 * (y - 2.52) ≤ (y - 2) ^ 2 := by nlinarith [sq_nonneg (y - 3.04)]
    have e2 : 16 ≤ (y + 2) ^ 2 := by nlinarith
    have e3 : 2.08 * (y - 2.52) * 16 ≤ (y - 2) ^ 2 * (y + 2) ^ 2 :=
      mul_le_mul e1 e2 (by norm_num) (sq_nonneg _)
    have e4 : (y - 2.52) * y ≤ (y - 2.52) * 2.8285 := mul_le_mul_of_nonneg_left b1.le h
    have e5 : (y ^ 2 - 4) ^ 2 = (y - 2) ^ 2 * (y + 2) ^ 2 := by ring
    rw [e5]
    linarith

theorem Dom.of {y l u : ℝ} (h : l ≤ y ∧ y ≤ u) (hl : 2 ≤ l) (hu : u ^ 2 ≤ 8) : Dom y :=
  ⟨hl.trans h.1, (pow_le_pow_left₀ (by linarith [h.1]) h.2 2).trans hu⟩

/-- the chord property in one variable at `p = 2` -/
theorem C2 {α f₁ f₂ g g' j k w dy dj dw dk y₁ y₂ : ℝ} (H : Cst α f₁ f₂) (hg : 0 ≤ g) (hg' : g ≤ 13/10)
    (hj : Dom j) (hk : Dom k) (hw : Dom w)
    (hdy : 0 ≤ dy ∧ dy ≤ 0.0664) (hdj : 0 ≤ dj ∧ dj ≤ 0.0664)
    (hy1 : 2 ≤ y₁) (hy12 : y₁ < y₂) (hy2 : y₂ ^ 2 ≤ 8) :
    ChordB (fun y => Phi α f₁ f₂ g g' y 2 j w 2 k dy dj dw dk) y₁ y₂ 0.0087 := by
  refine ChordB_pos H le_rfl (by norm_num) hj.1 hj hk hw hdy.1 hdy.2 hdj.1 hdj.2 hy1 hy12.le hy2 ?_
  have : f₂ * g ≤ 0.212722 * (13/10) := mul_le_mul H.g1.le hg' hg (by norm_num)
  norm_num at this ⊢
  linarith

theorem C3 {α f₁ f₂ g g' j k w dy dj dw dk y₁ y₂ : ℝ} (H : Cst α f₁ f₂) (hg : 0 ≤ g) (hg' : g ≤ 13/10)
    (hj : Dom j) (hk : Dom k) (hw : Dom w)
    (hdy : 0 ≤ dy ∧ dy ≤ 0.0664) (hdj : 0 ≤ dj ∧ dj ≤ 0.0664) (hjj : dj = 0 ∨ 2.463 ≤ j)
    (hy1 : 2 ≤ y₁) (hy12 : y₁ < y₂) (hy2 : y₂ ^ 2 ≤ 8) :
    ChordB (fun y => Phi α f₁ f₂ g g' y 2.464 j w 2 k dy dj dw dk) y₁ y₂ 0.0127 := by
  refine ChordB_neg H hj hk hw hdy.1 hdy.2 hdj.1 hdj.2 hjj hy1 hy12.le hy2 ?_
  have : f₂ * g ≤ 0.212722 * (13/10) := mul_le_mul H.g1.le hg' hg (by norm_num)
  norm_num at this ⊢
  linarith

theorem swap_fun (α f₁ f₂ g g' x a z dx dq : ℝ) {p : ℝ} (hp : p ≠ 0) :
    (fun q => Phi α f₁ f₂ g g' x p q a 2 z dx dq 0 0)
      = fun q => Phi α f₁ f₂ g g' q p x z 2 a dq dx 0 0 :=
  funext fun _ => Phi_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp

/-- the four chord properties of a function `F` with all the lengths in the ranges, for the
general and short ranges -/
theorem interp {α f₁ f₂ dx x₁ x₂ a₂ z₂ : ℝ} (H : Cst α f₁ f₂) (hdx : 0 ≤ dx ∧ dx ≤ 0.0664)
    (hxx : dx = 0 ∨ 2.463 ≤ x₁) (x0 : 2 ≤ x₁) (x12 : x₁ < x₂) (x8 : x₂ ^ 2 ≤ 8)
    (a12 : 2 < a₂) (a8 : a₂ ^ 2 ≤ 8) (z12 : 2 < z₂) (z8 : z₂ ^ 2 ≤ 8)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {κ c₀ cx ca cz : ℝ}
    (hF : (F = (fun x q a z => Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0) ∧ κ = 0.0087) ∨
      (F = (fun x q a z => 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
        + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0) ∧
        κ = 2 * 0.0087 + 2.464 * 0.0127))
    (hc : ∀ x q a z, (x = x₁ ∨ x = x₂) → (q = 2 ∨ q = 2.464) → (a = 2 ∨ a = a₂) →
      (z = 2 ∨ z = z₂) → c₀ + cx * x ^ 2 + ca * a ^ 2 + cz * z ^ 2 ≤ F x q a z)
    {x q a z : ℝ} (hxm : x₁ ≤ x ∧ x ≤ x₂) (hqm : 2 ≤ q ∧ q ≤ 2.464) (ham : 2 ≤ a ∧ a ≤ a₂)
    (hzm : 2 ≤ z ∧ z ≤ z₂) :
    c₀ + cx * x ^ 2 + ca * a ^ 2 + cz * z ^ 2 - κ * ((x ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x ^ 2))
      - κ * ((q ^ 2 - 2 ^ 2) * (2.464 ^ 2 - q ^ 2)) - κ * ((a ^ 2 - 2 ^ 2) * (a₂ ^ 2 - a ^ 2))
      - κ * ((z ^ 2 - 2 ^ 2) * (z₂ ^ 2 - z ^ 2)) ≤ F x q a z := by
  have d0 : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.0664 := by norm_num
  have g1 : (0:ℝ) ≤ 10/13 := by norm_num
  have g2 : (10/13:ℝ) ≤ 13/10 := by norm_num
  have g3 : (0:ℝ) ≤ 13/10 := by norm_num
  have n2 : (2:ℝ) ≠ 0 := by norm_num
  have n3 : (2.464:ℝ) ≠ 0 := by norm_num
  have q8 : (2.464:ℝ) ^ 2 ≤ 8 := by norm_num
  have q12 : (2:ℝ) < 2.464 := by norm_num
  have l2 : (2:ℝ) ≤ 2 := le_rfl
  have X2 : ∀ q a z, (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ a ∧ a ≤ a₂) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun x => Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0) x₁ x₂ 0.0087 :=
    fun q a z hq ha hz => C2 H g1 g2 (.of hq l2 q8) (.of hz l2 z8) (.of ha l2 a8) hdx d0 x0 x12 x8
  have X3 : ∀ q a z, (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ a ∧ a ≤ a₂) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun x => Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0) x₁ x₂ 0.0127 :=
    fun q a z hq ha hz => C3 H g1 g2 (.of hq l2 q8) (.of hz l2 z8) (.of ha l2 a8) hdx d0
      (Or.inl rfl) x0 x12 x8
  have Q2 : ∀ x a z, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ a ∧ a ≤ a₂) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun q => Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0) 2 2.464 0.0087 := by
    intro x a z hx ha hz
    rw [swap_fun _ _ _ _ _ _ _ _ _ _ n2]
    exact C2 H g1 g2 (.of hx x0 x8) (.of ha l2 a8) (.of hz l2 z8) d0 hdx l2 q12 q8
  have Q3 : ∀ x a z, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ a ∧ a ≤ a₂) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun q => Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0) 2 2.464 0.0127 := by
    intro x a z hx ha hz
    rw [swap_fun _ _ _ _ _ _ _ _ _ _ n3]
    exact C3 H g1 g2 (.of hx x0 x8) (.of ha l2 a8) (.of hz l2 z8) d0 hdx
      (hxx.imp_right fun h => h.trans hx.1) l2 q12 q8
  have Z2 : ∀ x q a, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ a ∧ a ≤ a₂) →
      ChordB (fun z => Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0) 2 z₂ 0.0087 := by
    intro x q a hx hq ha
    simp only [Phi_face α f₁ f₂ (10/13) (13/10) x q a 2 _ dx 0 0 0]
    exact C2 H g3 le_rfl (.of ha l2 a8) (.of hx x0 x8) (.of hq l2 q8) d0 d0 l2 z12 z8
  have A2 : ∀ x q z, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun a => Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0) 2 a₂ 0.0087 := by
    intro x q z hx hq hz
    simp only [Phi_swap α f₁ f₂ (10/13) (13/10) x q _ 2 z dx 0 0 0 n2,
      Phi_face α f₁ f₂ (10/13) (13/10) q x z 2 _ 0 dx 0 0]
    exact C2 H g3 le_rfl (.of hz l2 z8) (.of hq l2 q8) (.of hx x0 x8) d0 d0 l2 a12 a8
  have Z3 : ∀ x q a, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ a ∧ a ≤ a₂) →
      ChordB (fun z => Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0) 2 z₂ 0.0127 := by
    intro x q a hx hq ha
    simp only [Phi_face α f₁ f₂ (10/13) (13/10) x q a 2 _ dx 0 0 0]
    exact C3 H g3 le_rfl (.of ha l2 a8) (.of hx x0 x8) (.of hq l2 q8) d0 d0 (Or.inl rfl) l2 z12 z8
  have A3 : ∀ x q z, (x₁ ≤ x ∧ x ≤ x₂) → (2 ≤ q ∧ q ≤ 2.464) → (2 ≤ z ∧ z ≤ z₂) →
      ChordB (fun a => Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0) 2 a₂ 0.0127 := by
    intro x q z hx hq hz
    simp only [Phi_swap α f₁ f₂ (10/13) (13/10) x q _ 2 z dx 0 0 0 n3,
      Phi_face α f₁ f₂ (10/13) (13/10) q x z 2 _ 0 dx 0 0]
    exact C3 H g3 le_rfl (.of hz l2 z8) (.of hq l2 q8) (.of hx x0 x8) d0 d0 (Or.inl rfl) l2 a12 a8
  rcases hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact box4 (by linarith) two_pos two_pos two_pos x12 q12 a12 z12 X2 Q2 A2 Z2 hc hxm hqm ham hzm
  · have t0 : (0:ℝ) ≤ 2 := by norm_num
    have t1 : (0:ℝ) ≤ 2.464 := by norm_num
    exact box4 (by linarith) two_pos two_pos two_pos x12 q12 a12 z12
      (fun q a z h1 h2 h3 => ChordB_comb t0 t1 (X2 q a z h1 h2 h3) (X3 q a z h1 h2 h3))
      (fun q a z h1 h2 h3 => ChordB_comb t0 t1 (Q2 q a z h1 h2 h3) (Q3 q a z h1 h2 h3))
      (fun q a z h1 h2 h3 => ChordB_comb t0 t1 (A2 q a z h1 h2 h3) (A3 q a z h1 h2 h3))
      (fun q a z h1 h2 h3 => ChordB_comb t0 t1 (Z2 q a z h1 h2 h3) (Z3 q a z h1 h2 h3))
      hc hxm hqm ham hzm

/-- the costs in the general range -/
theorem general_fin {Φ Ψ X Q A Z X₁ X₂ Q₁ Q₂ A₁ A₂ Z₁ S : ℝ}
    (hX : (X - X₁) * (X₂ - X) ≤ (X₂ - X₁) ^ 2 / 4) (hQ : (Q - Q₁) * (Q₂ - Q) ≤ (Q₂ - Q₁) ^ 2 / 4)
    (hXQ : (X₂ - X₁) ^ 2 / 4 + (Q₂ - Q₁) ^ 2 / 4 ≤ 1.3096)
    (hA1 : A₁ = 4) (hA2 : A₂ ≤ 7.44) (hZ1 : Z₁ = 4) (hS : S = 8)
    (a4 : 4 ≤ A) (a8 : A ≤ 7.44) (z4 : 4 ≤ Z) (z8 : Z ≤ 8)
    (I1 : 0.015 - 0.044 * 8 + 0 * X + 0.044 * A + 0.044 * Z - 0.0087 * ((X - X₁) * (X₂ - X))
      - 0.0087 * ((Q - Q₁) * (Q₂ - Q)) - 0.0087 * ((A - A₁) * (A₂ - A))
      - 0.0087 * ((Z - Z₁) * (S - Z)) ≤ Φ)
    (I2 : 4.464 * (0.015 - 0.044 * 8) + 0 * X + 4.464 * 0.044 * A + 4.464 * 0.044 * Z
      - (2 * 0.0087 + 2.464 * 0.0127) * ((X - X₁) * (X₂ - X))
      - (2 * 0.0087 + 2.464 * 0.0127) * ((Q - Q₁) * (Q₂ - Q))
      - (2 * 0.0087 + 2.464 * 0.0127) * ((A - A₁) * (A₂ - A))
      - (2 * 0.0087 + 2.464 * 0.0127) * ((Z - Z₁) * (S - Z)) ≤ Ψ) :
    0 < Φ - 0.011 * (Z - 4) ^ 2 - 0.011 * (A - 4) ^ 2 ∧
    0 ≤ Ψ - 4.464 * (0.011 * (Z - 4) ^ 2 + 0.011 * (A - 4) ^ 2) := by
  subst hA1 hZ1 hS
  have pA : (A - 4) * (A₂ - A) ≤ (A - 4) * (8 - A) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have nA : 0 ≤ (A - 4) * (8 - A) := mul_nonneg (by linarith) (by linarith)
  have nZ : 0 ≤ (Z - 4) * (8 - Z) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

/-- general range on one piece of the range of `x`, `δ_z = δ_a = 0` -/
theorem general_low {α f₁ f₂ dx s : ℝ} (H : Cst α f₁ f₂) (hdx : 0 ≤ dx ∧ dx ≤ 0.0664)
    (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428)
    {x q a z : ℝ} (hx : 2.463 ≤ x ∧ x ≤ 2.651) (hq : 2 ≤ q ∧ q ≤ 2.464) (ha : 2 ≤ a ∧ a ≤ 2.726)
    (hz : 2 ≤ z ∧ z ≤ s) :
    0 < Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      - 0.011 * (z ^ 2 - 4) ^ 2 - 0.011 * (a ^ 2 - 4) ^ 2 ∧
    0 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0
      - 4.464 * (0.011 * (z ^ 2 - 4) ^ 2 + 0.011 * (a ^ 2 - 4) ^ 2) := by
  have hdx' : 0 ≤ dx ∧ dx ≤ 0.0664 := ⟨hdx.1, by linarith [hdx.2]⟩
  have I1 := interp (c₀ := 0.015 - 0.044 * 8) (cx := 0) (ca := 0.044) (cz := 0.044) H hdx'
    (Or.inr (by norm_num : (2.463:ℝ) ≤ 2.463)) (by norm_num) (by linarith : (2.463:ℝ) < 2.651)
    (by linarith : (2.651:ℝ) ^ 2 ≤ 8) (by norm_num : (2:ℝ) < 2.726) (by norm_num)
    (by linarith : 2 < s) hs.le (Or.inl ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (gen0000 H hdx.1 hdx.2 le_rfl le_rfl).1; linarith
      · have := (gen0001 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen0010 H hdx.1 hdx.2 le_rfl le_rfl).1; linarith
      · have := (gen0011 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen0100 H hdx.1 hdx.2 le_rfl le_rfl).1; linarith
      · have := (gen0101 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen0110 H hdx.1 hdx.2 le_rfl le_rfl).1; linarith
      · have := (gen0111 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1000 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1001 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1010 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1011 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1100 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1101 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1110 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1111 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      ) hx hq ha hz
  have I2 := interp (c₀ := 4.464 * (0.015 - 0.044 * 8)) (cx := 0) (ca := 4.464 * 0.044)
    (cz := 4.464 * 0.044) H hdx'
    (Or.inr (by norm_num : (2.463:ℝ) ≤ 2.463)) (by norm_num) (by linarith : (2.463:ℝ) < 2.651)
    (by linarith : (2.651:ℝ) ^ 2 ≤ 8) (by norm_num : (2:ℝ) < 2.726) (by norm_num)
    (by linarith : 2 < s) hs.le (Or.inr ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (gen0000 H hdx.1 hdx.2 le_rfl le_rfl).2; linarith
      · have := (gen0001 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen0010 H hdx.1 hdx.2 le_rfl le_rfl).2; linarith
      · have := (gen0011 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen0100 H hdx.1 hdx.2 le_rfl le_rfl).2; linarith
      · have := (gen0101 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen0110 H hdx.1 hdx.2 le_rfl le_rfl).2; linarith
      · have := (gen0111 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1000 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1001 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1010 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1011 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1100 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1101 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1110 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1111 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      ) hx hq ha hz
  have a4 : 4 ≤ a ^ 2 := by nlinarith [ha.1]
  have z4 : 4 ≤ z ^ 2 := by nlinarith [hz.1]
  have a8 : a ^ 2 ≤ 7.44 := by nlinarith [ha.1, ha.2]
  have z8 : z ^ 2 ≤ 8 := hs ▸ pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2
  exact general_fin (quarter _ _ _) (quarter _ _ _) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs a4 a8 z4 z8 I1 I2

theorem general_high {α f₁ f₂ dx s : ℝ} (H : Cst α f₁ f₂) (hdx : 0 ≤ dx ∧ dx ≤ 0.0385)
    (hs : s ^ 2 = 8) (s0 : 2.828427 < s) (s1 : s < 2.828428)
    {x q a z : ℝ} (hx : 2.651 ≤ x ∧ x ≤ s) (hq : 2 ≤ q ∧ q ≤ 2.464) (ha : 2 ≤ a ∧ a ≤ 2.726)
    (hz : 2 ≤ z ∧ z ≤ s) :
    0 < Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      - 0.011 * (z ^ 2 - 4) ^ 2 - 0.011 * (a ^ 2 - 4) ^ 2 ∧
    0 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0
      - 4.464 * (0.011 * (z ^ 2 - 4) ^ 2 + 0.011 * (a ^ 2 - 4) ^ 2) := by
  have hdx' : 0 ≤ dx ∧ dx ≤ 0.0664 := ⟨hdx.1, by linarith [hdx.2]⟩
  have I1 := interp (c₀ := 0.015 - 0.044 * 8) (cx := 0) (ca := 0.044) (cz := 0.044) H hdx'
    (Or.inr (by norm_num : (2.463:ℝ) ≤ 2.651)) (by norm_num) (by linarith : (2.651:ℝ) < s)
    (by linarith : (s:ℝ) ^ 2 ≤ 8) (by norm_num : (2:ℝ) < 2.726) (by norm_num)
    (by linarith : 2 < s) hs.le (Or.inl ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (gen1000 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1001 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1010 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1011 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1100 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1101 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen1110 H hdx'.1 hdx'.2 le_rfl le_rfl).1; linarith
      · have := (gen1111 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2000 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2001 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2010 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2011 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2100 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2101 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2110 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      · have := (gen2111 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).1; linarith
      ) hx hq ha hz
  have I2 := interp (c₀ := 4.464 * (0.015 - 0.044 * 8)) (cx := 0) (ca := 4.464 * 0.044)
    (cz := 4.464 * 0.044) H hdx'
    (Or.inr (by norm_num : (2.463:ℝ) ≤ 2.651)) (by norm_num) (by linarith : (2.651:ℝ) < s)
    (by linarith : (s:ℝ) ^ 2 ≤ 8) (by norm_num : (2:ℝ) < 2.726) (by norm_num)
    (by linarith : 2 < s) hs.le (Or.inr ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (gen1000 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1001 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1010 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1011 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1100 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1101 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen1110 H hdx'.1 hdx'.2 le_rfl le_rfl).2; linarith
      · have := (gen1111 H hdx'.1 hdx'.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2000 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2001 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2010 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2011 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2100 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2101 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2110 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      · have := (gen2111 H hdx.1 hdx.2 le_rfl le_rfl hs s0 s1).2; linarith
      ) hx hq ha hz
  have a4 : 4 ≤ a ^ 2 := by nlinarith [ha.1]
  have z4 : 4 ≤ z ^ 2 := by nlinarith [hz.1]
  have a8 : a ^ 2 ≤ 7.44 := by nlinarith [ha.1, ha.2]
  have z8 : z ^ 2 ≤ 8 := hs ▸ pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2
  exact general_fin (quarter _ _ _) (quarter _ _ _) (by rw [hs]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs a4 a8 z4 z8 I1 I2

theorem sqrt8 : √8 ^ 2 = (8:ℝ) ∧ 2.828427 < √8 ∧ √8 < 2.828428 :=
  ⟨Real.sq_sqrt (by norm_num), Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end Ends

open Ends

theorem endsGeneral : EndsGeneral := by
  intro α f₁ f₂ H x q a z dx da dz hx1 hx2 hq1 hq2 ha1 ha2 hz1 hz2 hdx1 hdx2 hdx3 hda1 hda2 hdz1 hdz2
  obtain ⟨hs, s0, s1⟩ := sqrt8
  have hz : 2 ≤ z ∧ z ≤ √8 := ⟨hz1, Real.le_sqrt_of_sq_le hz2⟩
  have hxs : x ≤ √8 := Real.le_sqrt_of_sq_le hx2
  have dX : Dom x := ⟨by linarith, hx2⟩
  have dQ : Dom q := ⟨hq1, by nlinarith⟩
  have dA : Dom a := ⟨ha1, by nlinarith⟩
  have dZ : Dom z := ⟨hz1, hz2⟩
  have D2 := Phi_drop (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (p := 2) (dx := dx)
    (dq := 0) le_rfl (by norm_num) dX dQ dA dZ hda1 hdz1
  have D3 := Phi_drop (α := α) (f₁ := f₁) (f₂ := f₂) (g := 10/13) (g' := 13/10) (p := 2.464)
    (dx := dx) (dq := 0) (by norm_num) le_rfl dX dQ dA dZ hda1 hdz1
  have cz := drop_cost dZ hdz2
  have ca := drop_cost dA hda2
  have main : 0 < Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      - 0.011 * (z ^ 2 - 4) ^ 2 - 0.011 * (a ^ 2 - 4) ^ 2 ∧
    0 ≤ 2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a 2 z dx 0 0 0
      + 2.464 * Phi α f₁ f₂ (10/13) (13/10) x 2.464 q a 2 z dx 0 0 0
      - 4.464 * (0.011 * (z ^ 2 - 4) ^ 2 + 0.011 * (a ^ 2 - 4) ^ 2) := by
    rcases le_or_gt x 2.651 with h | h
    · exact general_low H ⟨hdx1, hdx2⟩ hs s0 s1 ⟨hx1, h⟩ ⟨hq1, hq2⟩ ⟨ha1, ha2⟩ hz
    · exact general_high H ⟨hdx1, hdx3 h⟩ hs s0 s1 ⟨h.le, hxs⟩ ⟨hq1, hq2⟩ ⟨ha1, ha2⟩ hz
  obtain ⟨m1, m2⟩ := main
  constructor <;> linarith

theorem endsShort : EndsShort := by
  intro α f₁ f₂ H x q a z hx1 hx2 hq1 hq2 ha1 ha2 hz1 hz2
  have h2 : (2:ℝ) < 2.464 := by norm_num
  have h8 : (2.464:ℝ) ^ 2 ≤ 8 := by norm_num
  have hdx : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.0664 := by norm_num
  have I1 := interp (c₀ := 0.206) (cx := 0) (ca := 0) (cz := 0) H hdx
    (Or.inl rfl) le_rfl h2 h8 h2 h8 h2 h8 (Or.inl ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (short0000 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0001 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0010 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0011 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0100 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0101 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0110 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short0111 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1000 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1001 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1010 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1011 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1100 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1101 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1110 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      · have := (short1111 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).1; linarith
      ) ⟨hx1, hx2⟩ ⟨hq1, hq2⟩ ⟨ha1, ha2⟩ ⟨hz1, hz2⟩
  have I2 := interp (c₀ := 4.464 * (-0.0453 - 0.1362 / (2.464 ^ 2 - 4) * 4))
    (cx := 4.464 * (0.1362 / (2.464 ^ 2 - 4))) (ca := 0) (cz := 0) H hdx
    (Or.inl rfl) le_rfl h2 h8 h2 h8 h2 h8 (Or.inr ⟨rfl, rfl⟩) (by
      rintro x' q' a' z' (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · have := (short0000 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0001 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0010 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0011 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0100 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0101 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0110 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short0111 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1000 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1001 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1010 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1011 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1100 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1101 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1110 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      · have := (short1111 (dx := 0) (dq := 0) H le_rfl le_rfl le_rfl le_rfl).2; norm_num at this ⊢; linarith
      ) ⟨hx1, hx2⟩ ⟨hq1, hq2⟩ ⟨ha1, ha2⟩ ⟨hz1, hz2⟩
  have wx := quarter (x ^ 2) (2 ^ 2) (2.464 ^ 2)
  have wq := quarter (q ^ 2) (2 ^ 2) (2.464 ^ 2)
  have wa := quarter (a ^ 2) (2 ^ 2) (2.464 ^ 2)
  have wz := quarter (z ^ 2) (2 ^ 2) (2.464 ^ 2)
  have x4 : 4 ≤ x ^ 2 := by nlinarith
  generalize (x ^ 2 - 2 ^ 2) * (2.464 ^ 2 - x ^ 2) = W1 at *
  generalize (q ^ 2 - 2 ^ 2) * (2.464 ^ 2 - q ^ 2) = W2 at *
  generalize (a ^ 2 - 2 ^ 2) * (2.464 ^ 2 - a ^ 2) = W3 at *
  generalize (z ^ 2 - 2 ^ 2) * (2.464 ^ 2 - z ^ 2) = W4 at *
  norm_num at wx wq wa wz
  constructor
  · linarith
  · norm_num at I2 ⊢
    linarith

theorem endsLast : EndsLast := by
  intro α f₁ f₂ H x q dx dq hx1 hx2 hq1 hq2 hdx1 hdx2 hdq1 hdq2
  have D2 : Dom 2 := ⟨le_rfl, by norm_num⟩
  have dX : ∀ {x : ℝ}, 2.463 ≤ x → x ≤ 2.651 → Dom x := fun h h' => ⟨by linarith, by nlinarith⟩
  have dQ : ∀ {x : ℝ}, 2.463 ≤ x → x ≤ 2.726 → Dom x := fun h h' => ⟨by linarith, by nlinarith⟩
  have hdq3 : dq ≤ 0.0664 := by linarith
  have hκ2 : f₂ * (10/13) / (8 * 2 ^ 2) ≤ 0.0052 := by have := H.g1; norm_num; linarith
  have hκ3 : f₂ * (10/13) / (8 * 2.422 ^ 2) ≤ 0.0035 := by have := H.g1; norm_num; linarith
  have n2 : (2:ℝ) ≠ 0 := by norm_num
  have n3 : (2.422:ℝ) ≠ 0 := by norm_num
  have X : ∀ p κ : ℝ, 2 ≤ p → p ≤ 2.422 → f₂ * (10/13) / (8 * p ^ 2) ≤ κ → ∀ q, 2.463 ≤ q →
      q ≤ 2.726 →
      ChordB (fun x => Phi α f₁ f₂ (10/13) (13/10) x p q 2 2 2 dx dq 0 0) 2.463 2.651 κ :=
    fun p κ h1 h2 h3 q h4 h5 => ChordB_pos H h1 (by linarith) (by linarith) (dQ h4 h5) D2 D2
      hdx1 hdx2 hdq1 hdq3 (by norm_num) (by norm_num) (by norm_num) h3
  have Q : ∀ p κ : ℝ, 2 ≤ p → p ≤ 2.422 → f₂ * (10/13) / (8 * p ^ 2) ≤ κ →
      ChordB (fun q => Phi α f₁ f₂ (10/13) (13/10) x p q 2 2 2 dx dq 0 0) 2.463 2.726 κ := by
    intro p κ h1 h2 h3
    rw [swap_fun _ _ _ _ _ _ _ _ _ _ (by linarith : p ≠ 0)]
    exact ChordB_pos H h1 (by linarith) (by linarith) (dX hx1 hx2) D2 D2
      hdq1 hdq3 hdx1 hdx2 (by norm_num) (by norm_num) (by norm_num) h3
  have p1 : (2:ℝ) ≤ 2.422 := by norm_num
  have t1 : (0:ℝ) ≤ 2.422 := by norm_num
  have x0 : (0:ℝ) < 2.463 := by norm_num
  have x12 : (2.463:ℝ) < 2.651 := by norm_num
  have q12 : (2.463:ℝ) < 2.726 := by norm_num
  have c00 := last00 H hdx1 hdx2 hdq1 hdq2
  have c01 := last01 H hdx1 hdx2 hdq1 hdq2
  have c10 := last10 H hdx1 hdx2 hdq1 hdq2
  have c11 := last11 H hdx1 hdx2 hdq1 hdq2
  have wx := quarter (x ^ 2) (2.463 ^ 2) (2.651 ^ 2)
  have wq := quarter (q ^ 2) (2.463 ^ 2) (2.726 ^ 2)
  have X2 := X 2 _ le_rfl p1 hκ2
  have X3 := X 2.422 _ p1 le_rfl hκ3
  have Q2 := Q 2 _ le_rfl p1 hκ2
  have Q3 := Q 2.422 _ p1 le_rfl hκ3
  constructor
  · have r0 := step (A := 0.0046) (B := 0) (X2 2.463 le_rfl q12.le) x0 x12 ⟨hx1, hx2⟩
      (by linarith [c00.1]) (by linarith [c10.1])
    have r1 := step (A := 0.0046) (B := 0) (X2 2.726 q12.le le_rfl) x0 x12 ⟨hx1, hx2⟩
      (by linarith [c01.1]) (by linarith [c11.1])
    have r := step (A := 0.0046 - 0.0052 * ((x ^ 2 - 2.463 ^ 2) * (2.651 ^ 2 - x ^ 2))) (B := 0)
      Q2 x0 q12 ⟨hq1, hq2⟩ (by linarith) (by linarith)
    generalize (x ^ 2 - 2.463 ^ 2) * (2.651 ^ 2 - x ^ 2) = W1 at *
    generalize (q ^ 2 - 2.463 ^ 2) * (2.726 ^ 2 - q ^ 2) = W2 at *
    norm_num at wx wq
    linarith
  · have r0 := step (A := 4.422 * 0.0046) (B := 0)
      (ChordB_comb two_pos.le t1 (X2 2.463 le_rfl q12.le) (X3 2.463 le_rfl q12.le)) x0 x12
      ⟨hx1, hx2⟩ (by linarith [c00.2]) (by linarith [c10.2])
    have r1 := step (A := 4.422 * 0.0046) (B := 0)
      (ChordB_comb two_pos.le t1 (X2 2.726 q12.le le_rfl) (X3 2.726 q12.le le_rfl)) x0 x12
      ⟨hx1, hx2⟩ (by linarith [c01.2]) (by linarith [c11.2])
    have r := step (A := 4.422 * 0.0046 - (2 * 0.0052 + 2.422 * 0.0035)
        * ((x ^ 2 - 2.463 ^ 2) * (2.651 ^ 2 - x ^ 2))) (B := 0)
      (ChordB_comb two_pos.le t1 Q2 Q3) x0 q12 ⟨hq1, hq2⟩ (by linarith) (by linarith)
    generalize (x ^ 2 - 2.463 ^ 2) * (2.651 ^ 2 - x ^ 2) = W1 at *
    generalize (q ^ 2 - 2.463 ^ 2) * (2.726 ^ 2 - q ^ 2) = W2 at *
    norm_num at wx wq
    linarith

end VolSpoke
end KeplerHand
