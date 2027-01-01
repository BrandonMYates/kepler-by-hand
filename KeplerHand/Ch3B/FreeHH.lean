module

public import KeplerHand.Ch3B.Above
public import KeplerHand.Ch3B.Below
public import KeplerHand.Ch3B.Right
public import KeplerHand.Ch3B.Value

/-! Chapter 3: an `HH` side free. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

/-- The score with the `HH` side free, before the edge coefficient is simplified.
`w` is the weight of the free corner, `P` the prices, `σ` the signed transfer constant. -/
noncomputable def VHH (w P σ b c C X Y t : ℝ) : ℝ :=
  (w + (2.92 + 0.26 * (b + c)) / 2) * ang t X Y + (2.92 + 0.26 * (b + c) - C) * sgnAng t X Y
    + 0.13 * (b - c) * EE t X Y - (w + 2.92 + 0.26 * (b + c)) * Astar + P
    + σ * (contact (1 + b) (1 + c) - t)

theorem base4 {x : ℝ} (hx : 0 ≤ x) : 1.45 ≤ ((2.92 + 0.26 * x) / 2.66) ^ 4 := by
  have : ((2.92:ℝ) / 2.66) ^ 4 ≤ ((2.92 + 0.26 * x) / 2.66) ^ 4 := by gcongr; linarith
  refine le_trans ?_ this
  norm_num

theorem n_K {y g : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) (h : ((2.92 + 0.52 * y) / 2.66) ^ 4 ≤ g) :
    2.92 + 0.52 * y ≤ 2 * (1.006 - 0.48 * y) * g := by
  have h1 : 2 * (1.006 - 0.48 * y) * ((2.92 + 0.52 * y) / 2.66) ^ 4 ≤ 2 * (1.006 - 0.48 * y) * g := by
    gcongr; linarith
  refine le_trans ?_ h1
  have h2 : 2.66 ^ 4 ≤ 2 * (1.006 - 0.48 * y) * (2.92 + 0.52 * y) ^ 3 := by
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy), mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy)) hy0,
      mul_nonneg (mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy)) hy0) hy0]
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 2.92 + 0.52 * y)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by norm_num)]
  linarith

/-- the derivative beyond the switch is negative -/
theorem n_neg {a y v s D F w : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26) (hv0 : 0 ≤ v)
    (hv : v ≤ a + y) (hs1 : 0 < 1 + s) (hs2 : s ≤ 0.63)
    (hK : 2.92 + 0.52 * y ≤ 2 * (1.006 - 0.48 * y) * (1 + s)) (hD0 : 0 ≤ D) (hD : D ≤ 0.0044)
    (hw : 1.0867 + 0.743 * a ≤ w - F) :
    -(w + (2.92 + 0.52 * y) / 2) + (2.92 + 0.52 * y) * ((1 + s + (1 + v)) / (2 * (1 + s)))
      + D / (1 - s) + F ≤ 0 := by
  have e : (2.92 + 0.52 * y) * ((1 + s + (1 + v)) / (2 * (1 + s)))
      = (2.92 + 0.52 * y) / 2 + (2.92 + 0.52 * y) / (2 * (1 + s)) * (1 + v) := by field_simp
  have h1 : (2.92 + 0.52 * y) / (2 * (1 + s)) ≤ 1.006 - 0.48 * y := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ 1.006 - 0.48 * y := by linarith
  have h2 : (2.92 + 0.52 * y) / (2 * (1 + s)) * (1 + v) ≤ (1.006 - 0.48 * y) * (1 + (a + y)) := by
    gcongr
  have h3 : D / (1 - s) ≤ 0.012 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [e]
  nlinarith [mul_nonneg ha hy, sq_nonneg y]

theorem skew_bd (h : Two a b c X Y) :
    0 ≤ 0.13 * (b - c) * (Y - X) ∧ 0.13 * (b - c) * (Y - X) ≤ 0.0044 := by
  have hbc : |b - c| ≤ 0.26 := abs_le.2 ⟨by linarith [h.h₁, h.h₂, h.sum], by linarith [h.h₁, h.h₃, h.sum]⟩
  refine ⟨by linarith [h.dsgn], ?_⟩
  have h1 : (b - c) * (Y - X) ≤ |b - c| * |Y - X| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |b - c| * |Y - X| ≤ 0.26 * (0.26 / 2) := by
    gcongr; linarith [h.dabs]
  linarith

/-- beyond the switch the score decreases to its value at three contacts -/
theorem VHH_anti (T : TrigLib) (h : Two a b c X Y) {w P σ κ : ℝ} (hvt : X + Y - 1 ≤ t) (htκ : t ≤ κ)
    (hκ : κ ≤ 0.63) (hsw : ((2.92 + 0.26 * (b + c)) / 2.66) ^ 4 ≤ 1 + t)
    (hw : ∀ s, 0.45 ≤ s → s ≤ 0.63 → 1.0867 + 0.743 * a ≤ w + σ * √(gramD s X Y)) :
    VHH w P σ b c 0 X Y κ ≤ VHH w P σ b c 0 X Y t := by
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hv0 := h.v0
  have hseg := tri_above h hκ
  obtain ⟨sk0, sk1⟩ := skew_bd h
  have key := le_of_deriv_nonneg (f := fun s => -VHH w P σ b c 0 X Y s)
    (f' := fun s => -(((-(w + (2.92 + 0.26 * (b + c)) / 2)
        + (2.92 + 0.26 * (b + c)) * ((1 + s + X + Y) / (2 * (1 + s)))
        + 0.13 * (b - c) * (Y - X) / (1 - s)) - σ * √(gramD s X Y)) / √(gramD s X Y))) htκ
    (fun s hs => by
      have ht := hseg s ⟨hvt.trans hs.1, hs.2⟩
      have hF : 0 < √(gramD s X Y) := sqrt_pos.2 ht.pos
      have d1 := T.angDeriv₁ s X Y ht
      have d2 := B_deriv T ht
      have d3 := EE_deriv T ht
      have d4 := (hasDerivAt_id s)
      have := (((((d1.const_mul (w + (2.92 + 0.26 * (b + c)) / 2)).add
        (d2.const_mul (2.92 + 0.26 * (b + c) - 0))).add (d3.const_mul (0.13 * (b - c)))).sub_const
        ((w + 2.92 + 0.26 * (b + c)) * Astar)).add_const P).add
        ((d4.const_sub (contact (1 + b) (1 + c))).const_mul σ)
      refine this.neg.congr_deriv ?_
      have h1 : (1 - s) ≠ 0 := by linarith [ht.hi₁]
      have h2 : (1 + s) ≠ 0 := by linarith [ht.lo₁]
      field_simp; ring)
    (fun s hs => by
      have ht := hseg s ⟨hvt.trans hs.1, hs.2⟩
      have hF : 0 < √(gramD s X Y) := sqrt_pos.2 ht.pos
      have hs1 : ((2.92 + 0.52 * ((b + c) / 2)) / 2.66) ^ 4 ≤ 1 + s := by
        rw [show 2.92 + 0.52 * ((b + c) / 2) = 2.92 + 0.26 * (b + c) by ring]; linarith [hs.1]
      have hs3 : 0.45 ≤ s := by
        have := base4 (x := b + c) (by linarith [h.h₂, h.h₃])
        linarith [hs.1]
      have hs2 : s ≤ 0.63 := hs.2.trans hκ
      have := n_neg (F := -(σ * √(gramD s X Y))) (w := w) h.h₁ hy0 (by linarith [h.sum]) hv0 h.vlin (by linarith) hs2 (n_K hy0 hy1 hs1)
        sk0 sk1 (by linarith [hw s hs3 hs2])
      rw [neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg _ hF.le
      rw [show (1 + s + (1 + (X + Y - 1))) = 1 + s + X + Y by ring] at this
      rw [show 2.92 + 0.52 * ((b + c) / 2) = 2.92 + 0.26 * (b + c) by ring] at this
      linarith)
  linarith

/-- (S3): below the switch -/
theorem VHH_below (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) {w P σ C : ℝ}
    (hC : 2.92 + 0.26 * (b + c) - C = 2.66 * (1 + t) ^ (1 / 4 : ℝ)) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let F0 := √(gramD (X + Y - 1) X Y)
    (w + (2.92 + 0.26 * (b + c)) / 2) * ang (X + Y - 1) X Y - (w + 2.92 + 0.26 * (b + c)) * Astar + P
      + σ * (contact (1 + b) (1 + c) - (X + Y - 1))
      + (w + (2.92 + 0.26 * (b + c)) / 2 - 2.66 * (X + Y) ^ (1 / 4 : ℝ) + σ * F0) * L
      + 2.66 * ((1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L)
      - σ * (t - (X + Y - 1) + F0 * L) ≤ VHH w P σ b c C X Y t := by
  intro L F0
  have hE := EE_sign T ht (e := 0.13 * (b - c)) (skew_bd h).1
  unfold VHH
  rw [hC]
  have e : ang t X Y = ang (X + Y - 1) X Y + L := by simp only [L]; ring
  rw [e]
  linarith

/-! ### the final comparisons -/
theorem fin_L {a y v R σ L J q : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26) (hv : v ≤ a + y)
    (hR : 0.02229 - 0.023 * a + 0.076 * a ^ 2 + 0.121 * a ^ 3 + 0.293 * y - 0.235 * y ^ 2 ≤ R)
    (h0 : 0.0085 - 0.05 * a - 0.52 * y + 0.077 * a ^ 2 ≤ σ) (h1 : σ ≤ 0.0086 + 0.022 * y)
    (H : (0 ≤ J ∧ 0 ≤ q ∧ q ≤ 1 / 48 ∧ -0.74 ≤ L ∧ L ≤ 0) ∨
      (2.66 * |J| ≤ 0.0086 ∧ 0 ≤ q ∧ 0.295 * q ≤ 0.0098 * (1 + v) ∧ 0 ≤ L ∧ L ≤ 0.60 - 1.08 * y)) :
    0 ≤ R + σ * L + 2.66 * J - 0.295 * q := by
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have hy2 : y ^ 2 ≤ 0.13 * y := by nlinarith
  rcases H with ⟨j, q0, q1, l0, l1⟩ | ⟨j, q0, q1, l0, l1⟩
  · have : -(0.74 * (0.0086 + 0.022 * y)) ≤ σ * L := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 l1), mul_nonneg (by linarith : 0 ≤ 0.0086 + 0.022 * y) (by linarith : 0 ≤ L + 0.74)]
    nlinarith [sq_nonneg (a - 0.15)]
  · have hj := neg_abs_le J
    rcases le_total 0 σ with hσ | hσ
    · have := mul_nonneg hσ l0
      nlinarith [sq_nonneg (a - 0.21)]
    · have k1 : σ * (0.60 - 1.08 * y) ≤ σ * L := mul_le_mul_of_nonpos_left l1 hσ
      have k2 : (0.0085 - 0.05 * a - 0.52 * y + 0.077 * a ^ 2) * (0.60 - 1.08 * y) ≤ σ * (0.60 - 1.08 * y) := by
        apply mul_le_mul_of_nonneg_right h0; linarith
      have k3 : 0 ≤ a * y * (0.05 - 0.077 * a) := mul_nonneg (mul_nonneg ha hy) (by linarith)
      have k4 : 3 * 0.19 ^ 2 * a - 2 * 0.19 ^ 3 ≤ a ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (a - 0.19)) (by linarith : 0 ≤ a + 0.38)]
      nlinarith [sq_nonneg (a - 0.2034), sq_nonneg (y - 0.0581)]

theorem fin_H {a y R σ L J q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 0.26)
    (hR : 0.03994 - 0.107 * a + 0.37 * a ^ 2 ≤ R) (hy : 0 ≤ y)
    (h0 : -0.006 ≤ σ) (h1 : σ ≤ 0.0515 - 0.117 * a)
    (H : (0 ≤ J ∧ 0 ≤ q ∧ -0.74 ≤ L ∧ L ≤ 0) ∨
      (2.66 * |J| ≤ 0.0086 ∧ 0 ≤ q ∧ 0 ≤ L ∧ L ≤ 0.60 - 1.08 * y)) :
    0 ≤ R + σ * L + 2.66 * J + 0.295 * q := by
  rcases H with ⟨j, q0, l0, l1⟩ | ⟨j, q0, l0, l1⟩
  · have : -(0.74 * (0.0515 - 0.117 * a)) ≤ σ * L := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 l1), mul_nonneg (by linarith : 0 ≤ 0.0515 - 0.117 * a) (by linarith : 0 ≤ L + 0.74)]
    nlinarith [sq_nonneg (a - 0.0276)]
  · have hj := neg_abs_le J
    have : -0.0036 ≤ σ * L := by nlinarith
    nlinarith [sq_nonneg (a - 0.1446)]

theorem fin_H6 {a y v R σ L J q : ℝ} (ha : 0 ≤ a) (hv : v ≤ a + y) (hs : a + 2 * y ≤ 0.26)
    (hR : 0.02494 + 0.12 * y + 0.37 * a ^ 2 ≤ R) (hy : 0 ≤ y)
    (h0 : -0.02722 ≤ σ) (h1 : σ ≤ 0.0303 - 0.117 * a + 0.0183 * v)
    (H : (0 ≤ J ∧ 0 ≤ q ∧ -0.74 ≤ L ∧ L ≤ 0) ∨
      (2.66 * |J| ≤ 0.0086 ∧ 0 ≤ q ∧ 0 ≤ L ∧ L ≤ 0.60 - 1.08 * y)) :
    0 ≤ R + σ * L + 2.66 * J + 0.325 * q := by
  rcases H with ⟨j, q0, l0, l1⟩ | ⟨j, q0, l0, l1⟩
  · have h2 : σ ≤ 0.0303 + 0.0183 * y := by linarith
    have : -(0.74 * (0.0303 + 0.0183 * y)) ≤ σ * L := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 l1), mul_nonneg (by linarith : 0 ≤ 0.0303 + 0.0183 * y) (by linarith : 0 ≤ L + 0.74)]
    nlinarith [sq_nonneg a]
  · have hj := neg_abs_le J
    have : -(0.02722 * 0.6) ≤ σ * L := by nlinarith
    nlinarith [sq_nonneg a]

/-! ### assembly -/
theorem switch_lo {x : ℝ} (ht : 0 ≤ 1 + t) (hx : 0 ≤ x)
    (h : 2.92 + 0.26 * x ≤ 2.66 * (1 + t) ^ (1 / 4 : ℝ)) :
    ((2.92 + 0.26 * x) / 2.66) ^ 4 ≤ 1 + t := by
  have e : ((1 + t) ^ (1 / 4 : ℝ)) ^ 4 = 1 + t := by
    rw [← rpow_natCast, ← rpow_mul ht]; norm_num
  rw [← e]
  gcongr
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- everything known at `t` below the switch -/
theorem motion (T : TrigLib) (h : Two a b c X Y) (ht0 : -1 < t) (hh : HeightGe 0.63 t X Y)
    (hsw : 2.66 * (1 + t) ^ (1 / 4 : ℝ) ≤ 2.92 + 0.26 * (b + c)) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let q := t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L
    let J := (1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L
    TriDots t X Y ∧ ((0 ≤ J ∧ 0 ≤ q ∧ q ≤ 1 / 48 ∧ -0.74 ≤ L ∧ L ≤ 0) ∨
      (2.66 * |J| ≤ 0.0086 ∧ 0 ≤ q ∧ 0.295 * q ≤ 0.0098 * (1 + (X + Y - 1)) ∧ 0 ≤ L
        ∧ L ≤ 0.60 - 1.08 * ((b + c) / 2))) := by
  intro L q J
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  rcases le_total (X + Y - 1) t with hc | hc
  · have h2 := switch_hi (t := t) hy0 hy1 (by linarith) (by linarith)
    exact ⟨tri_above h (by linarith : t ≤ 0.63) t ⟨hc, le_rfl⟩, Or.inl (above_core T h hc h2)⟩
  · have := below_core T h hc ht0 hh
    refine ⟨(T.height63 t X Y (abs_le.2 ⟨by linarith, by linarith [h.v1]⟩)
      (abs_le.2 ⟨by linarith [h.X0], by linarith [h.X1]⟩)
      (abs_le.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) hh).1, Or.inr ?_⟩
    rw [show 1 + (X + Y - 1) = X + Y by ring]
    exact ⟨this.1.trans (by norm_num), this.2⟩

theorem two_y2 (h : Two a b c X Y) : ((b - c) / 2) ^ 2 ≤ ((b + c) / 2) ^ 2 ∧
    b * c = ((b + c) / 2) ^ 2 - ((b - c) / 2) ^ 2 := by
  constructor
  · nlinarith [mul_nonneg h.h₂ h.h₃]
  · ring

/-- `VHH ≥ 0` in the three rows, given the value at three contacts. -/
theorem VHH_L (T : TrigLib) (h : Two a b c X Y) (ht0 : -1 < t) (hh : HeightGe 0.63 t X Y)
    (htc : t ≤ contact (1 + b) (1 + c))
    (h3 : 0 ≤ VHH (1 + 0.72 * a) (0.943 * a + 0.798 * (b + c)) 0.295 b c 0 X Y (contact (1 + b) (1 + c))) :
    0 ≤ VHH (1 + 0.72 * a) (0.943 * a + 0.798 * (b + c)) 0.295 b c
      (max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0) X Y t := by
  obtain ⟨k1, k2, k3⟩ := contact_free_le T h.toLifts
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hs : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith [h.sum]
  rcases le_total (2.92 + 0.26 * (b + c)) (2.66 * (1 + t) ^ (1 / 4 : ℝ)) with hsw | hsw
  · rw [max_eq_right (by linarith)]
    refine h3.trans (VHH_anti T h ?_ htc k3 (switch_lo (by linarith) (by linarith [h.h₂, h.h₃]) hsw) ?_)
    · have := switch_lo (by linarith) (by linarith [h.h₂, h.h₃]) hsw
      have := base4 (x := b + c) (by linarith [h.h₂, h.h₃])
      linarith [h.v1]
    · intro s s1 s2
      have : 0.5 ≤ √(gramD s X Y) := by
        apply le_sqrt_of_sq_le; have := gram_high h s1 s2; norm_num at this ⊢; linarith
      linarith
  · rw [max_eq_left (by linarith)]
    obtain ⟨ht, H⟩ := motion T h ht0 hh hsw
    refine le_trans ?_ (VHH_below T h ht (by ring))
    obtain ⟨e1, e2⟩ := two_y2 h
    obtain ⟨p0, p1⟩ := quarter_par h.v0 h.v1
    rw [show 1 + (X + Y - 1) = X + Y by ring] at p0 p1
    obtain ⟨f0, f1⟩ := F0_par h
    obtain ⟨o0, o1, -, -⟩ := omega_bounds
    obtain ⟨d0, d1, -, -⟩ := sig_disp (a := a) o0 o1 p0 p1 f0 f1
    rw [omega_mul] at d0 d1
    obtain ⟨g0, g1⟩ := sig_poly_L h.h₁ hy0 hs o0 o1 (by linarith [h.vlo]) h.vlin h.va h.v1 d0 d1
    have R := R0_poly_L h.h₁ hy0 hs (sq_nonneg _) e1 (by linarith [h.vlo]) (by linarith [h.vhi])
      (k := contact (1 + b) (1 + c)) (by rw [← e2]; linarith) rfl (Z0_ge' h)
    have := fin_L h.h₁ hy0 hs h.vlin R g0 g1 H
    have hA := Astar_lt
    have : (3.92 + 0.72 * a + 0.52 * ((b + c) / 2)) * Astar ≤ (3.92 + 0.72 * a + 0.52 * ((b + c) / 2)) * 1.23095941735 := by
      gcongr
      · linarith [h.h₁]
      · linarith
    linarith

set_option maxHeartbeats 800000 in
theorem VHH_H (T : TrigLib) (h : Two a b c X Y) (ht0 : -1 < t) (hh : HeightGe 0.63 t X Y)
    (htc : t ≤ contact (1 + b) (1 + c))
    (h3 : 0 ≤ VHH (1.46 + 0.26 * a) (0.798 * a + 0.798 * (b + c)) (-0.295) b c 0 X Y (contact (1 + b) (1 + c))) :
    0 ≤ VHH (1.46 + 0.26 * a) (0.798 * a + 0.798 * (b + c)) (-0.295) b c
      (max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0) X Y t ∧
    0 ≤ VHH (1.46 + 0.26 * a) (0.875 * a + 0.875 * (b + c)) (-0.325) b c
      (max (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0) X Y t := by
  obtain ⟨k1, k2, k3⟩ := contact_free_le T h.toLifts
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hs : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith [h.sum]
  have ha := h.h₁
  rcases le_total (2.92 + 0.26 * (b + c)) (2.66 * (1 + t) ^ (1 / 4 : ℝ)) with hsw | hsw
  · rw [max_eq_right (by linarith)]
    have w0 := switch_lo (by linarith) (by linarith [h.h₂, h.h₃]) hsw
    have w1 : X + Y - 1 ≤ t := by
      have := base4 (x := b + c) (by linarith [h.h₂, h.h₃])
      linarith [h.v1]
    have w2 : ∀ s, 0.45 ≤ s → s ≤ 0.63 → √(gramD s X Y) ≤ 0.75 := by
      intro s _ _
      rw [sqrt_le_left (by norm_num), gramD_eq]
      have : (1 - X ^ 2) * (1 - Y ^ 2) ≤ 0.75 * 0.75 := by
        have := h.X0; have := h.X1; have := h.Y0; have := h.Y1
        gcongr <;> nlinarith
      have := sq_nonneg (s - X * Y)
      linarith
    have h3' : 0 ≤ VHH (1.46 + 0.26 * a) (0.875 * a + 0.875 * (b + c)) (-0.325) b c 0 X Y (contact (1 + b) (1 + c)) := by
      unfold VHH at h3 ⊢; linarith [h.h₂, h.h₃]
    constructor
    · refine h3.trans (VHH_anti T h w1 htc k3 w0 ?_)
      intro s s1 s2; have := w2 s s1 s2; linarith
    · refine h3'.trans (VHH_anti T h w1 htc k3 w0 ?_)
      intro s s1 s2; have := w2 s s1 s2; linarith
  · rw [max_eq_left (by linarith)]
    obtain ⟨ht, H⟩ := motion T h ht0 hh hsw
    have H' := H.imp (fun x => And.intro x.1 (And.intro x.2.1 x.2.2.2))
      (fun x => And.intro x.1 (And.intro x.2.1 x.2.2.2))
    obtain ⟨e1, e2⟩ := two_y2 h
    obtain ⟨p0, p1⟩ := quarter_par h.v0 h.v1
    rw [show 1 + (X + Y - 1) = X + Y by ring] at p0 p1
    obtain ⟨f0, f1⟩ := F0_par h
    obtain ⟨o0, o1, -, -⟩ := omega_bounds
    obtain ⟨-, -, d0, d1⟩ := sig_disp (a := a) o0 o1 p0 p1 f0 f1
    rw [omega_mul] at d0 d1
    obtain ⟨g0, g1⟩ := sig_poly_H h.h₁ hy0 hs o0 o1 (by linarith [h.vlo]) h.vlin h.v1 d0 d1
    have hl0 : 0 ≤ 1 - (X + Y - 1) / 2 - 0.625 * (X + Y - 1) ^ 2 - 0.70 * ((b + c) / 2) ^ 2 := by
      nlinarith [h.v0, h.v1]
    obtain ⟨f0', f1'⟩ := F0_dec h.v0 h.v1 rfl (sqrt_nonneg _) f0 f1 hl0
    obtain ⟨g2, g3⟩ := sig_poly_H6 h.h₁ hy0 hs (by linarith [h.vlo]) (by linarith [h.vhi])
      h.v1 p0 p1 f0' f1'
    have hbc := mul_nonneg h.h₂ h.h₃
    obtain ⟨R1, R2⟩ := R0_poly_H h.h₁ hy0 hs (sq_nonneg _) e1 (by linarith [h.vlo]) (by linarith [h.vhi])
      (k := contact (1 + b) (1 + c)) (by linarith) rfl (Z0_ge' h)
    have hA := Astar_lt
    have hAA : (4.38 + 0.26 * a + 0.52 * ((b + c) / 2)) * Astar ≤ (4.38 + 0.26 * a + 0.52 * ((b + c) / 2)) * 1.23095941735 := by
      gcongr; linarith
    constructor
    · refine le_trans ?_ (VHH_below T h ht (by ring))
      have hy2 : 0 ≤ (b + c) / 2 * (0.076 - 0.262 * ((b + c) / 2)) :=
        mul_nonneg hy0 (by linarith [h.h₁])
      have := fin_H h.h₁ (by linarith) (le_trans (by linarith) R1) hy0 g0 g1 H'
      linarith
    · refine le_trans ?_ (VHH_below T h ht (by ring))
      have := fin_H6 h.h₁ h.vlin hs R2 hy0 g2 g3 H'
      linarith

end KeplerHand.Supported
