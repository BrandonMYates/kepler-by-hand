module

public import KeplerHand.VolSpoke.Defs

/-! Piece ENDS, part 1: the interpolation inequality in one squared length at `b = 2`
(formula (interpolation) of the paper and the bound of the second derivative). -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
namespace Ends

/-- `f` lies above its chord in `y²` minus `κ (y²-y₁²)(y₂²-y²)` -/
def ChordB (f : ℝ → ℝ) (y₁ y₂ κ : ℝ) : Prop := ∀ y, y₁ ≤ y → y ≤ y₂ →
  (y₂ ^ 2 - y ^ 2) * f y₁ + (y ^ 2 - y₁ ^ 2) * f y₂
    ≤ (y₂ ^ 2 - y₁ ^ 2) * (f y + κ * ((y ^ 2 - y₁ ^ 2) * (y₂ ^ 2 - y ^ 2)))

/-- the divided difference of `1/(y+e)` in `y²` -/
noncomputable def KK (e y₁ y₂ y : ℝ) : ℝ :=
  (y + y₁ + y₂ + e) / ((y₁ + y₂) * (y + y₁) * (y + y₂) * ((y₁ + e) * (y₂ + e) * (y + e)))

theorem rec_chord {e y₁ y₂ y : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) (h : 0 < y)
    (e1 : y₁ + e ≠ 0) (e2 : y₂ + e ≠ 0) (e3 : y + e ≠ 0) :
    (y₂ ^ 2 - y ^ 2) * (1 / (y₁ + e)) + (y ^ 2 - y₁ ^ 2) * (1 / (y₂ + e))
      = (y₂ ^ 2 - y₁ ^ 2) * (1 / (y + e) + (y ^ 2 - y₁ ^ 2) * (y₂ ^ 2 - y ^ 2) * KK e y₁ y₂ y) := by
  unfold KK
  have a1 : y₁ + y₂ ≠ 0 := by positivity
  have a2 : y + y₁ ≠ 0 := by positivity
  have a3 : y + y₂ ≠ 0 := by positivity
  field_simp
  ring

theorem KK_nonneg {e y₁ y₂ y : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) (h : 0 < y)
    (e1 : 0 < y₁ + e) (e2 : 0 < y₂ + e) (e3 : 0 < y + e) : 0 ≤ KK e y₁ y₂ y := by
  unfold KK
  have : 0 < y + y₁ + y₂ + e := by linarith
  positivity

theorem KK_nonpos {s y₁ y₂ y : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) (h : 0 < y)
    (e1 : 0 < s - y₁) (e2 : 0 < s - y₂) (e3 : 0 < s - y) (hs : s ≤ y + y₁ + y₂) :
    KK (-s) y₁ y₂ y ≤ 0 := by
  have : KK (-s) y₁ y₂ y = -((y + y₁ + y₂ - s) /
      ((y₁ + y₂) * (y + y₁) * (y + y₂) * ((s - y₁) * (s - y₂) * (s - y)))) := by
    unfold KK
    rw [show (y₁ + -s) * (y₂ + -s) * (y + -s) = -((s - y₁) * (s - y₂) * (s - y)) by ring,
      mul_neg, div_neg, ← sub_eq_add_neg]
  rw [this]
  have : 0 ≤ y + y₁ + y₂ - s := by linarith
  have : 0 ≤ (y + y₁ + y₂ - s) /
      ((y₁ + y₂) * (y + y₁) * (y + y₂) * ((s - y₁) * (s - y₂) * (s - y))) := by positivity
  linarith

theorem KK_le {e y₁ y₂ y : ℝ} (h1 : 2 ≤ y₁) (h2 : 2 ≤ y₂) (h : 2 ≤ y) (he : -1 ≤ e) :
    KK e y₁ y₂ y ≤ (6 + e) / (64 * (2 + e) ^ 3) := by
  unfold KK
  have h2e : 0 < 2 + e := by linarith
  have i1 : 0 < y₁ + e := by linarith
  have i2 : 0 < y₂ + e := by linarith
  have A : (2 + e) ^ 3 ≤ (y₁ + e) * (y₂ + e) * (y + e) := by
    rw [show (2 + e) ^ 3 = (2 + e) * (2 + e) * (2 + e) by ring]
    gcongr
  have B : 64 * (y + y₁ + y₂ + e) ≤ (6 + e) * ((y₁ + y₂) * (y + y₁) * (y + y₂)) := by
    obtain ⟨a, rfl⟩ : ∃ a, y₁ = 2 + a := ⟨y₁ - 2, by ring⟩
    obtain ⟨b, rfl⟩ : ∃ a, y₂ = 2 + a := ⟨y₂ - 2, by ring⟩
    obtain ⟨c, rfl⟩ : ∃ a, y = 2 + a := ⟨y - 2, by ring⟩
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := by linarith
    have hc : 0 ≤ c := by linarith
    have : 64 + 32 * (a + b + c) ≤ (2 + a + (2 + b)) * (2 + c + (2 + a)) * (2 + c + (2 + b)) := by
      have : 0 ≤ (a + b) * (c + a) * (c + b) + 4 * ((a + b) * (c + a) + (a + b) * (c + b)
        + (c + a) * (c + b)) := by positivity
      nlinarith
    have : (6 + e) * (64 + 32 * (a + b + c)) ≤
        (6 + e) * ((2 + a + (2 + b)) * (2 + c + (2 + a)) * (2 + c + (2 + b))) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ e + 1 by linarith) (show 0 ≤ a + b + c by positivity)]
  have p1 : 0 < (y₁ + y₂) * (y + y₁) * (y + y₂) := by positivity
  have p2 : 0 < (2 + e) ^ 3 := by positivity
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  calc (y + y₁ + y₂ + e) * (64 * (2 + e) ^ 3) = 64 * (y + y₁ + y₂ + e) * (2 + e) ^ 3 := by ring
    _ ≤ (6 + e) * ((y₁ + y₂) * (y + y₁) * (y + y₂)) * ((y₁ + e) * (y₂ + e) * (y + e)) := by
      apply mul_le_mul B A p2.le
      have : 0 < 6 + e := by linarith
      positivity
    _ = _ := by ring

theorem KK_sum_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.464) :
    (6 + δ) / (64 * (2 + δ) ^ 3) + (6 + -δ) / (64 * (2 + -δ) ^ 3) ≤ 0.0307 := by
  have a : 0 < 2 + δ := by linarith
  have b : 0 < 2 + -δ := by linarith
  have b' : 1.536 ≤ 2 + -δ := by linarith
  have e : (6 + δ) / (64 * (2 + δ) ^ 3) + (6 + -δ) / (64 * (2 + -δ) ^ 3)
      = (96 + 48 * δ ^ 2 - 2 * δ ^ 4) / (64 * (4 - δ ^ 2) ^ 3) := by
    have : 4 - δ ^ 2 ≠ 0 := by nlinarith
    rw [show (4 - δ ^ 2) ^ 3 = (2 + δ) ^ 3 * (2 + -δ) ^ 3 by ring]
    field_simp
    ring
  have hd : δ ^ 2 ≤ 0.2153 := by nlinarith
  have hd0 := sq_nonneg δ
  have hc : 3.7847 ^ 3 ≤ (4 - δ ^ 2) ^ 3 := by
    gcongr; linarith
  rw [e, div_le_iff₀ (by nlinarith)]
  nlinarith [sq_nonneg (δ ^ 2)]

noncomputable def Hm (p j k w : ℝ) : ℝ := j * (j - p) + (1 - j / p) * k ^ 2 + j / p * w ^ 2 - 4
noncomputable def Hp (p j k w : ℝ) : ℝ := j * (j + p) + (1 + j / p) * k ^ 2 - j / p * w ^ 2 - 4

/-- the terms of `Φ` of the face `(p,y,j)` with poles -/
noncomputable def face (α y p j k w dy dj : ℝ) : ℝ :=
  (α * (1 - y / p) - dy) * y * (Uu p k w - (1 - Uu p y j) * (hh y p j w 2 k / rr p y j))
    + (α * (1 - j / p) - dj) * j * (1 - Uu p k w - Uu p y j * (hh y p j w 2 k / rr p y j))

/-- formula (interpolation), the reciprocals -/
theorem face_eq (α y p j k w dy dj : ℝ) (hp : p ≠ 0) (h1 : y + (j - p) ≠ 0)
    (h2 : y + -(j - p) ≠ 0) (h3 : y + (j + p) ≠ 0) (h4 : y + -(j + p) ≠ 0) :
    face α y p j k w dy dj = (α * j * p + α * k ^ 2 - 4 * α - dj * j * p) / p
      - Hm p j k w / 4 * ((α - (dy + dj)) * (1 / (y + (j - p)))
          + (α - (dy - dj)) * (1 / (y + -(j - p))))
      - Hp p j k w / 4 * ((3 * α - (dy + dj)) * (1 / (y + (j + p)))
          - (α + (dy - dj)) * (1 / (y + -(j + p)))) := by
  have hr : rr p y j =
      -((y + (j - p)) * (y + -(j - p)) * (y + (j + p)) * (y + -(j + p))) / (4 * p ^ 2) := by
    unfold rr Uu; field_simp; ring
  unfold face
  rw [hr]
  unfold hh Uu Hm Hp
  field_simp
  ring

/-- the terms of `Φ` affine in `y²` -/
noncomputable def rest (α f₁ f₂ g g' y p j k w dk dw : ℝ) : ℝ :=
  EE y p j w 2 k / 6 - α * 2 * (1 - 2 / p)
    + (α * (1 - k / p) - dk) * k * (Uu p y j - (1 - Uu p k w) * (hh y p j w 2 k / rr p k w))
    + (α * (1 - w / p) - dw) * w * (1 - Uu p y j - Uu p k w * (hh y p j w 2 k / rr p k w))
    + f₁ * hh y p j w 2 k - f₂ / 2 * (g * (y ^ 2 - (y ^ 2 * (p ^ 2 - j ^ 2) / 2
      + (p ^ 2 - j ^ 2) ^ 2 / 4) / p ^ 2) + g' * rr p k w)

theorem Phi_split (α f₁ f₂ g g' y p j k w dy dj dw dk : ℝ) (hp : p ≠ 0) :
    Phi α f₁ f₂ g g' y p j w 2 k dy dj dw dk = rest α f₁ f₂ g g' y p j k w dk dw
      + face α y p j k w dy dj + f₂ * g / (8 * p ^ 2) * y ^ 4 := by
  have : rr p y j = y ^ 2 - (y ^ 2 * (p ^ 2 - j ^ 2) / 2
      + (p ^ 2 - j ^ 2) ^ 2 / 4) / p ^ 2 - y ^ 4 / (4 * p ^ 2) := by
    unfold rr Uu; field_simp; ring
  unfold Phi rest face
  generalize hh y p j w 2 k / rr p y j = A
  rw [this]
  ring

theorem rest_chord (α f₁ f₂ g g' y y₁ y₂ p j k w dk dw : ℝ) :
    (y₂ ^ 2 - y ^ 2) * rest α f₁ f₂ g g' y₁ p j k w dk dw
      + (y ^ 2 - y₁ ^ 2) * rest α f₁ f₂ g g' y₂ p j k w dk dw
      = (y₂ ^ 2 - y₁ ^ 2) * rest α f₁ f₂ g g' y p j k w dk dw := by
  unfold rest
  generalize rr p k w = r
  unfold EE hh Uu
  ring

theorem core_algebra {Y Y₁ Y₂ N M P C κ A₁ A₂ A₃ A₄ k1 k2 k3 k4 a1 a2 a3 b1 b2 b3 c1 c2 c3
    d1 d2 d3 e1 e2 e3 : ℝ} (hD : 0 ≤ Y₂ ^ 2 - Y₁ ^ 2)
    (hW : 0 ≤ (Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2))
    (hκ : 0 ≤ κ - (C - M / 4 * (A₁ * k1 + A₂ * k2) - P / 4 * (A₃ * k3 - A₄ * k4)))
    (R0 : (Y₂ ^ 2 - Y ^ 2) * e1 + (Y ^ 2 - Y₁ ^ 2) * e2 = (Y₂ ^ 2 - Y₁ ^ 2) * e3)
    (R1 : (Y₂ ^ 2 - Y ^ 2) * a1 + (Y ^ 2 - Y₁ ^ 2) * a2
      = (Y₂ ^ 2 - Y₁ ^ 2) * (a3 + (Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2) * k1))
    (R2 : (Y₂ ^ 2 - Y ^ 2) * b1 + (Y ^ 2 - Y₁ ^ 2) * b2
      = (Y₂ ^ 2 - Y₁ ^ 2) * (b3 + (Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2) * k2))
    (R3 : (Y₂ ^ 2 - Y ^ 2) * c1 + (Y ^ 2 - Y₁ ^ 2) * c2
      = (Y₂ ^ 2 - Y₁ ^ 2) * (c3 + (Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2) * k3))
    (R4 : (Y₂ ^ 2 - Y ^ 2) * d1 + (Y ^ 2 - Y₁ ^ 2) * d2
      = (Y₂ ^ 2 - Y₁ ^ 2) * (d3 + (Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2) * k4)) :
    (Y₂ ^ 2 - Y ^ 2) * (e1 + (N - M / 4 * (A₁ * a1 + A₂ * b1) - P / 4 * (A₃ * c1 - A₄ * d1))
        + C * Y₁ ^ 4)
      + (Y ^ 2 - Y₁ ^ 2) * (e2 + (N - M / 4 * (A₁ * a2 + A₂ * b2)
        - P / 4 * (A₃ * c2 - A₄ * d2)) + C * Y₂ ^ 4)
      ≤ (Y₂ ^ 2 - Y₁ ^ 2) * (e3 + (N - M / 4 * (A₁ * a3 + A₂ * b3)
        - P / 4 * (A₃ * c3 - A₄ * d3)) + C * Y ^ 4
        + κ * ((Y ^ 2 - Y₁ ^ 2) * (Y₂ ^ 2 - Y ^ 2))) := by
  have key := mul_nonneg hD (mul_nonneg hW hκ)
  linear_combination key + R0 - M / 4 * A₁ * R1 - M / 4 * A₂ * R2
    - P / 4 * A₃ * R3 + P / 4 * A₄ * R4

theorem ChordB_core {α f₁ f₂ g g' p j k w dy dj dw dk c κ y₁ y₂ : ℝ}
    (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hj0 : 2 ≤ j) (hj1 : j ^ 2 ≤ 8)
    (hv : 0 ≤ 3 * α - (dy + dj)) (hf : 0 ≤ α + (dy - dj)) (hHp : 0 ≤ Hp p j k w)
    (hy1 : 2 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2 : y₂ ^ 2 ≤ 8)
    (hc : ∀ y, 2 ≤ y → y ^ 2 ≤ 8 → -(Hm p j k w / 4 * ((α - (dy + dj)) * KK (j - p) y₁ y₂ y
        + (α - (dy - dj)) * KK (-(j - p)) y₁ y₂ y)) ≤ c)
    (hκ : f₂ * g / (8 * p ^ 2) + c ≤ κ) :
    ChordB (fun y => Phi α f₁ f₂ g g' y p j w 2 k dy dj dw dk) y₁ y₂ κ := by
  intro y h1 h2
  have hy : 2 ≤ y := by linarith
  have hD : 0 ≤ y₂ ^ 2 - y₁ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (by linarith) hy12 2)
  have hW : 0 ≤ (y ^ 2 - y₁ ^ 2) * (y₂ ^ 2 - y ^ 2) :=
    mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) h1 2))
      (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) h2 2))
  have hyy : y ^ 2 ≤ 8 := by nlinarith
  have b1 : y₁ < 2.83 := by nlinarith
  have b2 : y₂ < 2.83 := by nlinarith
  have b3 : y < 2.83 := by nlinarith
  have b4 : j < 2.83 := by nlinarith
  have hp : p ≠ 0 := by linarith
  have aux : ∀ t : ℝ, 2 ≤ t → t < 2.83 → 0 < t + (j - p) ∧ 0 < t + -(j - p) ∧ 0 < t + (j + p) ∧
      0 < (j + p) - t := fun t h h' => ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨p1, p2, p3, p4⟩ := aux y₁ hy1 b1
  obtain ⟨q1, q2, q3, q4⟩ := aux y₂ (by linarith) b2
  obtain ⟨r1, r2, r3, r4⟩ := aux y hy b3
  have p4' : y₁ + -(j + p) ≠ 0 := by linarith
  have q4' : y₂ + -(j + p) ≠ 0 := by linarith
  have r4' : y + -(j + p) ≠ 0 := by linarith
  have z1 : 0 < y₁ := by linarith
  have z2 : 0 < y₂ := by linarith
  have z3 : 0 < y := by linarith
  have R1 := rec_chord z1 z2 z3 p1.ne' q1.ne' r1.ne'
  have R2 := rec_chord z1 z2 z3 p2.ne' q2.ne' r2.ne'
  have R3 := rec_chord z1 z2 z3 p3.ne' q3.ne' r3.ne'
  have R4 := rec_chord z1 z2 z3 p4' q4' r4'
  have K3 := KK_nonneg z1 z2 z3 p3 q3 r3
  have K4 := KK_nonpos z1 z2 z3 p4 q4 r4 (by linarith)
  have hc := hc y hy hyy
  have R0 := rest_chord α f₁ f₂ g g' y y₁ y₂ p j k w dk dw
  simp only [Phi_split α f₁ f₂ g g' _ p j k w dy dj dw dk hp]
  rw [face_eq α y₁ p j k w dy dj hp p1.ne' p2.ne' p3.ne' p4',
    face_eq α y₂ p j k w dy dj hp q1.ne' q2.ne' q3.ne' q4',
    face_eq α y p j k w dy dj hp r1.ne' r2.ne' r3.ne' r4']
  have T3 : 0 ≤ Hp p j k w / 4 * ((3 * α - (dy + dj)) * KK (j + p) y₁ y₂ y
      - (α + (dy - dj)) * KK (-(j + p)) y₁ y₂ y) := by
    have := mul_nonneg hv K3
    have := mul_nonneg hf (neg_nonneg.2 K4)
    apply mul_nonneg (by linarith)
    linarith
  generalize Hp p j k w = P at *
  generalize Hm p j k w = M at *
  generalize KK (j - p) y₁ y₂ y = k1 at *
  generalize KK (-(j - p)) y₁ y₂ y = k2 at *
  generalize KK (j + p) y₁ y₂ y = k3 at *
  generalize KK (-(j + p)) y₁ y₂ y = k4 at *
  generalize 1 / (y₁ + (j - p)) = a1 at *
  generalize 1 / (y₂ + (j - p)) = a2 at *
  generalize 1 / (y + (j - p)) = a3 at *
  generalize 1 / (y₁ + -(j - p)) = b1 at *
  generalize 1 / (y₂ + -(j - p)) = b2 at *
  generalize 1 / (y + -(j - p)) = b3 at *
  generalize 1 / (y₁ + (j + p)) = c1 at *
  generalize 1 / (y₂ + (j + p)) = c2 at *
  generalize 1 / (y + (j + p)) = c3 at *
  generalize 1 / (y₁ + -(j + p)) = d1 at *
  generalize 1 / (y₂ + -(j + p)) = d2 at *
  generalize 1 / (y + -(j + p)) = d3 at *
  generalize rest α f₁ f₂ g g' y₁ p j k w dk dw = e1 at *
  generalize rest α f₁ f₂ g g' y₂ p j k w dk dw = e2 at *
  generalize rest α f₁ f₂ g g' y p j k w dk dw = e3 at *
  generalize (α * j * p + α * k ^ 2 - 4 * α - dj * j * p) / p = N at *
  generalize f₂ * g / (8 * p ^ 2) = C at *
  refine core_algebra hD hW ?_ R0 R1 R2 R3 R4
  linarith

/-- the range of a length -/
def Dom (y : ℝ) : Prop := 2 ≤ y ∧ y ^ 2 ≤ 8

theorem Hp_nonneg {p j k w : ℝ} (hp0 : 2 ≤ p) (hj : Dom j) (hk : Dom k) (hw : Dom w) :
    0 ≤ Hp p j k w := by
  have hu : 0 ≤ j / p := div_nonneg (by linarith [hj.1]) (by linarith)
  have h1 : 4 ≤ k ^ 2 := by nlinarith [hk.1]
  have e : j / p * 4 ≤ j * (j + p) := by
    have : j / p * 4 ≤ j * 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [hj.1]
    nlinarith [hj.1]
  unfold Hp
  nlinarith [mul_nonneg hu (sub_nonneg.2 h1), mul_nonneg hu (sub_nonneg.2 hw.2)]

theorem Hm_nonneg {p j k w : ℝ} (hp0 : 2 ≤ p) (hpj : p ≤ j) (hk : Dom k) (hw : Dom w) :
    0 ≤ Hm p j k w := by
  have hu : 0 ≤ j / p - 1 := by rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  have h1 : 4 ≤ w ^ 2 := by nlinarith [hw.1]
  have e : (j / p - 1) * 4 ≤ j * (j - p) := by
    have : (j / p - 1) * 4 = (j - p) * (4 / p) := by
      have : p ≠ 0 := by linarith
      field_simp
    rw [this, mul_comm j]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold Hm
  nlinarith [mul_nonneg hu (sub_nonneg.2 h1), mul_nonneg hu (sub_nonneg.2 hk.2)]

theorem Hm_lower {p j k w : ℝ} (hp0 : 2 ≤ p) (hj : 2 ≤ j) (hpj : j ≤ p) (hk : Dom k) (hw : Dom w) :
    -(j * (p - j)) ≤ Hm p j k w := by
  have hu : 0 ≤ 1 - j / p := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hu' : 0 ≤ j / p := div_nonneg (by linarith) (by linarith)
  have h1 : 4 ≤ w ^ 2 := by nlinarith [hw.1]
  have h2 : 4 ≤ k ^ 2 := by nlinarith [hk.1]
  unfold Hm
  nlinarith [mul_nonneg hu (sub_nonneg.2 h2), mul_nonneg hu' (sub_nonneg.2 h1)]

/-- no pole term is lost if `p ≤ j` -/
theorem ChordB_pos {α f₁ f₂ g g' p j k w dy dj dw dk κ y₁ y₂ : ℝ} (H : Cst α f₁ f₂)
    (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hpj : p ≤ j) (hj : Dom j) (hk : Dom k) (hw : Dom w)
    (hdy : 0 ≤ dy) (hdy' : dy ≤ 0.0664) (hdj : 0 ≤ dj) (hdj' : dj ≤ 0.0664)
    (hy1 : 2 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2 : y₂ ^ 2 ≤ 8) (hκ : f₂ * g / (8 * p ^ 2) ≤ κ) :
    ChordB (fun y => Phi α f₁ f₂ g g' y p j w 2 k dy dj dw dk) y₁ y₂ κ := by
  have := H.a0
  have := H.a1
  apply ChordB_core (c := 0) hp0 hp1 hj.1 hj.2 (by linarith) (by linarith)
    (Hp_nonneg hp0 hj hk hw) hy1 hy12 hy2 _ (by linarith)
  intro y h h'
  have := hj.1
  have : j < 2.83 := by nlinarith [hj.2]
  have K1 : 0 ≤ KK (j - p) y₁ y₂ y := KK_nonneg (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have K2 : 0 ≤ KK (-(j - p)) y₁ y₂ y := KK_nonneg (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have M := Hm_nonneg hp0 hpj hk hw
  have a : 0 ≤ α - (dy + dj) := by linarith
  have b : 0 ≤ α - (dy - dj) := by linarith
  have : 0 ≤ Hm p j k w / 4 * ((α - (dy + dj)) * KK (j - p) y₁ y₂ y
        + (α - (dy - dj)) * KK (-(j - p)) y₁ y₂ y) := by positivity
  linarith

/-- `p = 2.464`, any `j` -/
theorem ChordB_neg {α f₁ f₂ g g' j k w dy dj dw dk κ y₁ y₂ : ℝ} (H : Cst α f₁ f₂)
    (hj : Dom j) (hk : Dom k) (hw : Dom w)
    (hdy : 0 ≤ dy) (hdy' : dy ≤ 0.0664) (hdj : 0 ≤ dj) (hdj' : dj ≤ 0.0664)
    (hjj : dj = 0 ∨ 2.463 ≤ j)
    (hy1 : 2 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2 : y₂ ^ 2 ≤ 8)
    (hκ : f₂ * g / (8 * 2.464 ^ 2) + 0.00695 ≤ κ) :
    ChordB (fun y => Phi α f₁ f₂ g g' y 2.464 j w 2 k dy dj dw dk) y₁ y₂ κ := by
  have := H.a0
  have := H.a1
  have hj0 := hj.1
  rcases le_total 2.464 j with hpj | hpj
  · exact ChordB_pos H (by norm_num) le_rfl hpj hj hk hw hdy hdy' hdj hdj' hy1 hy12 hy2
      (by linarith)
  apply ChordB_core (c := 0.00695) (by norm_num) le_rfl hj.1 hj.2 (by linarith) (by linarith)
    (Hp_nonneg (by norm_num) hj hk hw) hy1 hy12 hy2 _ hκ
  intro y h h'
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2.464 - j := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := by linarith
  have d1 : δ ≤ 0.464 := by linarith
  have K1 := KK_le (e := j - 2.464) hy1 (hy1.trans hy12) h (by linarith)
  have K2 := KK_le (e := -(j - 2.464)) hy1 (hy1.trans hy12) h (by linarith)
  have K1' : 0 ≤ KK (j - 2.464) y₁ y₂ y := KK_nonneg (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have K2' : 0 ≤ KK (-(j - 2.464)) y₁ y₂ y := KK_nonneg (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have S := KK_sum_le d0 d1
  rw [show j - 2.464 = -δ by linarith] at *
  rw [neg_neg] at *
  have M := Hm_lower (by norm_num) hj0 hpj hk hw
  generalize Hm 2.464 j k w = m at *
  generalize KK (-δ) y₁ y₂ y = a at *
  generalize KK δ y₁ y₂ y = b at *
  have ab : a + b ≤ 0.0307 := by linarith
  -- numerators
  have main : ∀ N B : ℝ, 0 ≤ N → α - (dy + dj) ≤ N → α - (dy - dj) ≤ N → j * (2.464 - j) ≤ B →
      0 ≤ B → B / 4 * (N * 0.0307) ≤ 0.00695 →
      -(m / 4 * ((α - (dy + dj)) * a + (α - (dy - dj)) * b)) ≤ 0.00695 := by
    intro N B hN n1 n2 hB hB0 hh
    have u1 : (α - (dy + dj)) * a ≤ N * a := mul_le_mul_of_nonneg_right n1 K1'
    have u2 : (α - (dy - dj)) * b ≤ N * b := mul_le_mul_of_nonneg_right n2 K2'
    have u3 : N * (a + b) ≤ N * 0.0307 := mul_le_mul_of_nonneg_left ab hN
    have u4 : 0 ≤ (α - (dy + dj)) * a + (α - (dy - dj)) * b := by
      have : 0 ≤ (α - (dy + dj)) * a := mul_nonneg (by linarith) K1'
      have : 0 ≤ (α - (dy - dj)) * b := mul_nonneg (by linarith) K2'
      linarith
    have u7 : (α - (dy + dj)) * a + (α - (dy - dj)) * b ≤ N * 0.0307 := by linarith
    generalize (α - (dy + dj)) * a + (α - (dy - dj)) * b = X at *
    have u5 : -m * X ≤ B * X := mul_le_mul_of_nonneg_right (by linarith) u4
    have u6 : B * X ≤ B * (N * 0.0307) := mul_le_mul_of_nonneg_left u7 hB0
    linarith
  rcases hjj with h0 | h0
  · refine main 0.975 0.928 (by norm_num) (by linarith) (by linarith) (by nlinarith)
      (by norm_num) (by norm_num)
  · refine main 1.05 0.003 (by norm_num) (by linarith) (by linarith) (by nlinarith)
      (by norm_num) (by norm_num)

end Ends
end VolSpoke
end KeplerHand
