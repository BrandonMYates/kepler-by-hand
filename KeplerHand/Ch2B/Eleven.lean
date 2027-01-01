module

public import KeplerHand.Ch2B.Twelve

/-! "Quadratic gain", section 6 of Chapter 2: (11) from (12). -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B

/-- `d₀ ≤ sin S / S`, checked by the sine series -/
def SinLow (S d0 : ℝ) : Prop := d0 * S ≤ S - S ^ 3 / 6 + S ^ 5 / 120 - S ^ 7 / 5040

theorem sin_lo7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := from_zero (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) hx
    (fun y => (hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040)))
    (fun y hy => by have := cos_lo6 hy; norm_num; linarith)
  simp at this; linarith

/-- `sin s ≥ (sin S / S) s ≥ d₀ s`, by concavity -/
theorem sin_ratio {d0 S s : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hd : SinLow S d0)
    (h0 : 0 ≤ s) (h1 : s ≤ S) : d0 * s ≤ sin s := by
  have hpi := pi_gt_three
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨le_rfl, by linarith⟩ : (0:ℝ) ∈ Set.Icc 0 π) (⟨hS.le, by linarith⟩ : S ∈ Set.Icc 0 π)
    (by rw [sub_nonneg, div_le_one hS]; exact h1 : (0:ℝ) ≤ 1 - s / S)
    (div_nonneg h0 hS.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
  rw [div_mul_cancel₀ _ hS.ne'] at hc
  have h2 : d0 * S ≤ sin S := le_trans hd (sin_lo7 hS.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg h0 hS.le)
  have e : s / S * (d0 * S) = d0 * s := by field_simp
  linarith

/-- `A ≥ .97 r (1 - cos s) ≥ .46 r s²` for `s ≤ .725` -/
theorem IA_ge {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ^ 2 ≤ 1 / 8) (hs : 0 ≤ s) (hs1 : s ≤ 0.725) :
    0.46 * r * s ^ 2 ≤ IA r s := by
  have hpi := pi_gt_three
  have hle : ∀ u ∈ Set.Icc 0 s, 0.97 * (r * sin u) ≤ kA r u := by
    intro u hu
    have h1 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
    have h2 : sin u ≤ 0.6634 := by
      have a := sin_hi5 (x := 0.725) (by norm_num)
      have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) (by linarith) (hu.2.trans hs1)
      norm_num at a ⊢; linarith
    have hy : 0 ≤ r * sin u := mul_nonneg hr h1
    have h3 : (r * sin u) ^ 2 ≤ 0.0551 := by
      rw [mul_pow]
      have : sin u ^ 2 ≤ 0.6634 ^ 2 := pow_le_pow_left₀ h1 h2 2
      nlinarith [mul_le_mul hr1 this (sq_nonneg _) (by norm_num)]
    have h4 : √(1 + (r * sin u) ^ 2) ≤ 1.0275 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    unfold kA
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hy]
  have i1 : IntervalIntegrable (kA r) MeasureTheory.volume 0 s := (kA_cont r).intervalIntegrable 0 s
  have i2 : IntervalIntegrable (fun u : ℝ => 0.97 * (r * sin u)) MeasureTheory.volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hi := intervalIntegral.integral_mono_on hs i2 i1 hle
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    cos_zero] at hi
  have hc : 0.4744 * s ^ 2 ≤ 1 - cos s := by
    have := cos_hi4 hs
    have : s ^ 2 ≤ 0.525625 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 this)]
  have := mul_le_mul_of_nonneg_left hc hr
  have h0 := mul_nonneg hr (sq_nonneg s)
  unfold IA; linarith

theorem IA_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hs1 : s ≤ 3) : 0 ≤ IA r s :=
  intervalIntegral.integral_nonneg hs fun u hu => div_nonneg
    (mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_gt_three]))) (Real.sqrt_nonneg _)

/-- `A ≤ r s²/2` -/
theorem IA_half {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hs1 : s ≤ 0.81) (hz0 : 0 ≤ r * sin s)
    (hz : r * sin s ≤ 0.26) : IA r s ≤ r * s ^ 2 / 2 := by
  have h1 := IA_le hr hs hs1 hz
  have h2 := mul_le_mul_of_nonneg_left (cos_lo2 s) hr
  have : 0 ≤ s * (r * sin s) ^ 3 / 9 := by positivity
  linarith

/-- the table of constants for `L ≤ 0`: checked at `u = 0, .354 S` by convexity -/
def TabNeg (S d0 C : ℝ) : Prop := 0 < S ∧ S ≤ 0.81 ∧ 0 ≤ d0 ∧ 0 ≤ C ∧ SinLow S d0 ∧
  C ≤ d0 * (1 / 6 - 0.045 * S ^ 2) ∧
  C * (1 + 0.354 * S / 2) ^ 2 ≤ d0 * (1 / 6 - 0.045 * S ^ 2 + 2 * d0 * (0.354 * S) / 9)
def TabPos (S d0 C : ℝ) : Prop := 0 < S ∧ S ≤ 0.725 ∧ 0 ≤ d0 ∧ 0 ≤ C ∧ SinLow S d0 ∧
  C ≤ d0 * (1 / 6 - 0.045 * S ^ 2) ∧
  C * (1 - 0.46 * (0.354 * S)) ^ 2 ≤ d0 * (1 / 6 - 0.045 * S ^ 2 - 2 * (0.354 * S) / 9)

theorem tab_81 : TabNeg 0.81 0.894 0.122 := by unfold TabNeg SinLow; norm_num
theorem tab_56 : TabNeg 0.56 0.948 0.1446 := by unfold TabNeg SinLow; norm_num
theorem tab_725 : TabPos 0.725 0.914 0.1005 := by unfold TabPos SinLow; norm_num
theorem tab_589 : TabPos 0.589 0.943 0.120 := by unfold TabPos SinLow; norm_num

/-- a convex quadratic is nonpositive between two points where it is -/
theorem quad_between {a b c u U : ℝ} (ha : 0 ≤ a) (h0 : c ≤ 0) (h1 : a * U ^ 2 + b * U + c ≤ 0)
    (hu : 0 ≤ u) (huU : u ≤ U) : a * u ^ 2 + b * u + c ≤ 0 := by
  rcases (hu.trans huU).eq_or_lt with e | e
  · have : u = 0 := by linarith
    rw [this]; linarith
  · have h2 := mul_nonneg (mul_nonneg (mul_nonneg ha hu) (sub_nonneg.2 huU)) e.le
    have h3 := mul_le_mul_of_nonneg_left h1 hu
    have h4 := mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 huU)
    have : (a * u ^ 2 + b * u + c) * U ≤ 0 := by nlinarith
    by_contra hc; push Not at hc
    exact absurd this (not_le.2 (mul_pos hc e))

namespace Setup
variable {X Y t : ℝ} (h : Setup X Y t)
include h

theorem rr_354 : rr X Y ≤ 0.354 := le_of_sq (by norm_num) (h.rr_le.trans (by norm_num))

/-- `J_{1/3} ≥ W^{1/3} r C L²` for `L ≤ 0`, that is `B ≥ 0` -/
theorem gain_L_neg {S d0 C : ℝ} (hT : TabNeg S d0 C) (hB : 0 ≤ sgnAng t X Y)
    (hS : sgnAng t X Y ≤ S) :
    (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (rr X Y * C * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤
    (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
      (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y) := by
  obtain ⟨S0, S1, hd0, hC0, hd, t1, t2⟩ := hT
  have h12 := h.twelve (Or.inr rfl) (by rw [abs_of_nonneg hB]; linarith)
  have hW : 0 < (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) := by have := h.v0; positivity
  rw [le_div_iff₀ hW, abs_of_nonneg hB] at h12
  refine le_trans ?_ h12
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hW.le
  have hr := h.rr_pos
  have hr1 := h.rr_354
  have hz := h.sin_small (B := sgnAng t X Y) (by rw [abs_of_nonneg hB]; linarith)
  rw [abs_of_nonneg hB] at hz
  have hsr := sin_ratio S0 (by linarith) hd hB hS
  rw [h.L_eq]
  have hA0 := IA_nonneg hr.le hB (by linarith)
  have hA1 := IA_half hr.le hB (by linarith) hz.1 hz.2
  set s := sgnAng t X Y
  set r := rr X Y
  have hu0 : 0 ≤ r * s := by positivity
  have huS : r * s ≤ 0.354 * S := mul_le_mul hr1 hS hB (by norm_num)
  have q := quad_between (a := C / 4) (b := C - 2 * d0 ^ 2 / 9) (c := C - d0 * (1 / 6 - 0.045 * S ^ 2))
    (u := r * s) (U := 0.354 * S) (by linarith) (by linarith) (by linarith) hu0 huS
  have e1 : (-s - IA r s) ^ 2 ≤ (s * (1 + r * s / 2)) ^ 2 := by
    rw [show (-s - IA r s) ^ 2 = (s + IA r s) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hr.le hC0)
  have hsq : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hB hS 2
  have e3 : 0 ≤ 1 / 6 - 0.045 * S ^ 2 + 2 / 9 * (r * (d0 * s)) := by
    have : S ^ 2 ≤ 0.6561 := by nlinarith
    have : 0 ≤ r * (d0 * s) := by positivity
    linarith
  have e4 : 1 / 6 - 0.045 * S ^ 2 + 2 / 9 * (r * (d0 * s)) ≤
      2 * (1 / 3) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 3)) ^ 2 * (r * sin s) := by
    have := mul_le_mul_of_nonneg_left hsr hr.le
    linarith
  have e5 : s * (r * (d0 * s)) * (1 / 6 - 0.045 * S ^ 2 + 2 / 9 * (r * (d0 * s))) ≤
      s * (r * sin s) * (2 * (1 / 3) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 3)) ^ 2 * (r * sin s)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr hr.le) hB) e4 e3
      (mul_nonneg hB hz.1)
  have e6 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ r * s ^ 2)
  refine e2.trans (le_trans ?_ e5)
  linarith

/-- the same for `L ≥ 0`, that is `B ≤ 0` -/
theorem gain_L_pos {S d0 C : ℝ} (hT : TabPos S d0 C) (hB : sgnAng t X Y ≤ 0)
    (hS : -S ≤ sgnAng t X Y) :
    (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (rr X Y * C * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤
    (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
      (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y) := by
  obtain ⟨S0, S1, hd0, hC0, hd, t1, t2⟩ := hT
  have h12 := h.twelve (Or.inr rfl) (by rw [abs_of_nonpos hB]; linarith)
  have hW : 0 < (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) := by have := h.v0; positivity
  rw [le_div_iff₀ hW, abs_of_nonpos hB] at h12
  refine le_trans ?_ h12
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hW.le
  have hr := h.rr_pos
  have hr1 := h.rr_354
  have hz := h.sin_small (B := sgnAng t X Y) (by rw [abs_of_nonpos hB]; linarith)
  rw [abs_of_nonpos hB] at hz
  rw [h.L_eq]
  obtain ⟨s, hs⟩ : ∃ s, s = -sgnAng t X Y := ⟨_, rfl⟩
  have hBs : sgnAng t X Y = -s := by linarith
  rw [hBs] at hz hB hS ⊢
  rw [neg_neg] at hz ⊢
  rw [IA_neg, sin_neg]
  have hB : 0 ≤ s := by linarith
  have hS : s ≤ S := by linarith
  have hsr := sin_ratio S0 (by linarith) hd hB hS
  have hA0 := IA_ge hr.le h.rr_le hB (by linarith)
  have hA1 := IA_half hr.le hB (by linarith) hz.1 hz.2
  set r := rr X Y
  have hu0 : 0 ≤ r * s := by positivity
  have huS : r * s ≤ 0.354 * S := mul_le_mul hr1 hS hB (by norm_num)
  have q := quad_between (a := C * 0.46 ^ 2) (b := -(0.92 * C) + 2 * d0 / 9)
    (c := C - d0 * (1 / 6 - 0.045 * S ^ 2))
    (u := r * s) (U := 0.354 * S) (by positivity) (by linarith) (by linarith) hu0 huS
  have e1 : (s - IA r s) ^ 2 ≤ (s * (1 - 0.46 * (r * s))) ^ 2 := by
    refine pow_le_pow_left₀ ?_ (by linarith) 2
    have : r * s ^ 2 / 2 ≤ s := by nlinarith
    linarith
  have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hr.le hC0)
  have hsq : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hB hS 2
  have hss : sin s ≤ s := sin_le hB
  have e3 : 0 ≤ 1 / 6 - 0.045 * S ^ 2 - 2 / 9 * (r * s) := by
    have : S ^ 2 ≤ 0.525625 := by nlinarith
    have : r * s ≤ 0.25665 := by linarith
    linarith
  have e4 : 1 / 6 - 0.045 * S ^ 2 - 2 / 9 * (r * s) ≤
      2 * (1 / 3) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 3)) ^ 2 * (r * -sin s) := by
    have := mul_le_mul_of_nonneg_left hss hr.le
    linarith
  have e5 : s * (r * (d0 * s)) * (1 / 6 - 0.045 * S ^ 2 - 2 / 9 * (r * s)) ≤
      s * (r * sin s) * (2 * (1 / 3) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 3)) ^ 2 * (r * -sin s)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr hr.le) hB) e4 e3
      (mul_nonneg hB hz.1)
  have e6 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ r * s ^ 2)
  refine e2.trans (le_trans ?_ e5)
  linarith

/-- The transfer term. `δ(α_j-α_k)+δ q L` has the slope `δ q (s-v)/((1-s)H)`; the displacement has
`|s-v| ≤ H_* |L|`. -/
theorem skew {δ q Dst Hs m : ℝ} (hq : Y - X = q * (1 - (X + Y - 1))) (hD : -Dst ≤ δ * q)
    (hD0 : 0 ≤ Dst) (hm : 0 < m)
    (hH : ∀ s ∈ Set.uIcc (X + Y - 1) t, √(gramD s X Y) ≤ Hs)
    (hms : ∀ s ∈ Set.uIcc (X + Y - 1) t, m ≤ 1 - s) :
    -(Dst * Hs / (2 * m)) * (ang t X Y - ang (X + Y - 1) X Y) ^ 2 ≤
      δ * ((ang X Y t - ang Y t X) - (ang X Y (X + Y - 1) - ang Y (X + Y - 1) X))
        + δ * q * (ang t X Y - ang (X + Y - 1) X Y) := by
  set v := X + Y - 1 with hv
  -- `(s-v) + H_* L` has the slope `1 - H_*/H ≤ 0`
  have d1 : ∀ s ∈ Set.uIcc v t, HasDerivAt (fun s => (s - v) + Hs * (ang s X Y - ang v X Y))
      (1 + Hs * (-1 / √(gramD s X Y))) s := fun s hs =>
    ((hasDerivAt_id s).sub_const v).add (((h.dZ hs).sub_const _).const_mul Hs)
  have n1 : ∀ s ∈ Set.uIcc v t, 1 + Hs * (-1 / √(gramD s X Y)) ≤ 0 := fun s hs => by
    have := (h.sqrtD hs).1
    have h1 : 1 ≤ Hs / √(gramD s X Y) := by rw [le_div_iff₀ this]; linarith [hH s hs]
    have : Hs * (-1 / √(gramD s X Y)) = -(Hs / √(gramD s X Y)) := by ring
    linarith
  have d2 : ∀ s ∈ Set.uIcc v t, HasDerivAt (fun s => δ * (ang X Y s - ang Y s X)
      + δ * q * (ang s X Y - ang v X Y) + Dst * Hs / (2 * m) * (ang s X Y - ang v X Y) ^ 2)
      (((s - v) / (1 - s) * (δ * q) - Dst * Hs / m * (ang s X Y - ang v X Y)) / √(gramD s X Y)) s := by
    intro s hs
    have h0 := (h.sqrtD hs).1
    have h1 : 0 < 1 - s := lt_of_lt_of_le hm (hms s hs)
    have := (((h.dA hs).const_mul δ).add (((h.dZ hs).sub_const (ang v X Y)).const_mul (δ * q))).add
      ((((h.dZ hs).sub_const (ang v X Y)).pow 2).const_mul (Dst * Hs / (2 * m)))
    refine this.congr_deriv ?_
    rw [hq]; norm_num; field_simp; ring
  rcases le_total v t with ht | ht
  · have hu := Set.uIcc_of_le ht
    have := mono_up' ht (fun s hs => ⟨_, d2 s (by rwa [hu]), by
      have hs' : s ∈ Set.uIcc v t := by rwa [hu]
      have hsub : ∀ x ∈ Set.Icc v s, x ∈ Set.uIcc v t := fun x hx => by
        rw [hu]; exact ⟨hx.1, hx.2.trans hs.2⟩
      have k := mono_dn' hs.1 (fun x hx => ⟨_, d1 x (hsub x hx), n1 x (hsub x hx)⟩)
      simp only [sub_self, mul_zero, add_zero] at k
      apply div_nonneg _ (Real.sqrt_nonneg _)
      have h1 := hms s hs'
      have a1 : 0 ≤ (s - v) / (1 - s) := div_nonneg (by linarith [hs.1]) (by linarith)
      have a2 : (s - v) / (1 - s) ≤ (s - v) / m :=
        div_le_div_of_nonneg_left (by linarith [hs.1]) hm h1
      have a3 := mul_le_mul_of_nonneg_left hD a1
      have a4 := mul_le_mul_of_nonneg_left a2 hD0
      have a5 : Dst * ((s - v) / m) ≤ Dst / m * (-(Hs * (ang s X Y - ang v X Y))) := by
        rw [show Dst * ((s - v) / m) = Dst / m * (s - v) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : Dst / m * (-(Hs * (ang s X Y - ang v X Y))) =
        -(Dst * Hs / m * (ang s X Y - ang v X Y)) := by ring
      linarith⟩)
    simp only [sub_self, mul_zero, add_zero] at this
    norm_num at this ⊢; linarith
  · have hu := Set.uIcc_of_ge ht
    have := mono_dn' ht (fun s hs => ⟨_, d2 s (by rwa [hu]), by
      have hs' : s ∈ Set.uIcc v t := by rwa [hu]
      have hsub : ∀ x ∈ Set.Icc s v, x ∈ Set.uIcc v t := fun x hx => by
        rw [hu]; exact ⟨hs.1.trans hx.1, hx.2⟩
      have k := mono_dn' hs.2 (fun x hx => ⟨_, d1 x (hsub x hx), n1 x (hsub x hx)⟩)
      simp only [sub_self, mul_zero, add_zero] at k
      apply div_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
      have h1 := hms s hs'
      have a1 : 0 ≤ (v - s) / (1 - s) := div_nonneg (by linarith [hs.2]) (by linarith)
      have a2 : (v - s) / (1 - s) ≤ (v - s) / m :=
        div_le_div_of_nonneg_left (by linarith [hs.2]) hm h1
      have a3 := mul_le_mul_of_nonneg_left hD a1
      have a4 := mul_le_mul_of_nonneg_left a2 hD0
      have a5 : Dst * ((v - s) / m) ≤ Dst / m * (Hs * (ang s X Y - ang v X Y)) := by
        rw [show Dst * ((v - s) / m) = Dst / m * (v - s) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : Dst / m * (Hs * (ang s X Y - ang v X Y)) =
        Dst * Hs / m * (ang s X Y - ang v X Y) := by ring
      have e' : (s - v) / (1 - s) = -((v - s) / (1 - s)) := by ring
      rw [e']; linarith⟩)
    simp only [sub_self, mul_zero, add_zero] at this
    norm_num at this ⊢; linarith

/-- `H ≤ .75` by the cosine rule -/
theorem H_le_75 (hX : 1 / 2 ≤ X) (hY : 1 / 2 ≤ Y) {s : ℝ} : √(gramD s X Y) ≤ 0.75 := by
  apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have e : gramD s X Y = (1 - X ^ 2) * (1 - Y ^ 2) - (s - X * Y) ^ 2 := gramD_eq s X Y
  have a : 1 - X ^ 2 ≤ 3 / 4 := by nlinarith
  have b : 1 - Y ^ 2 ≤ 3 / 4 := by nlinarith
  have c : 0 ≤ 1 - X ^ 2 := by nlinarith [h.X1, h.X0]
  have d : 0 ≤ 1 - Y ^ 2 := by nlinarith [h.Y1, h.Y0]
  rw [e]; nlinarith [mul_le_mul a b d (by norm_num), sq_nonneg (s - X * Y)]

/-- `H ≤ .708` for `s ≤ v`, as `v ≤ XY` and `H(v) ≤ 1/√2` -/
theorem H_le_708 {s : ℝ} (hs : s ≤ X + Y - 1) : √(gramD s X Y) ≤ 0.708 := by
  apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h1 := h.rr_le
  have hW : 0 < 1 + (X + Y - 1) := by linarith [h.v0]
  have e : gramD s X Y ≤ 2 * ((1 - X) * (1 - Y)) * (1 + (X + Y - 1)) := by
    rw [gram_at]; nlinarith [sq_nonneg (s - (X + Y - 1)), mul_nonneg h.P.le (sub_nonneg.2 hs)]
  have h2 : (1 - X) * (1 - Y) ≤ (1 - (X + Y - 1)) ^ 2 / 4 := by nlinarith [sq_nonneg (X - Y)]
  have h3 := mul_le_mul_of_nonneg_right h2 hW.le
  have h4 : (1 - (X + Y - 1)) ^ 2 * (1 + (X + Y - 1)) ≤ 1 := by
    have := h.v0; have := h.v1
    nlinarith [mul_nonneg h.v0 (mul_nonneg h.v0 (sub_nonneg.2 h.v1.le)), mul_nonneg h.v0 (sub_nonneg.2 h.v1.le)]
  norm_num; linarith

end Setup

/-- **(11)**: `Q = (λ/l²)(H(v)/2) C - D_* H_*/(2m)`, `l = W^{1/3}`, with `H(v) ≥ .544`. -/
theorem Q_bound {lam w r C D Dst Hs m Q κ : ℝ} (hC : 0 ≤ C)
    (hk : κ * 0.272 ≤ lam * w * r) (hQ : Q ≤ κ * 0.272 * C - Dst * Hs / (2 * m))
    {J T : ℝ} (hlam : 0 ≤ lam) (h1 : w * (r * C * D ^ 2) ≤ J) (h2 : -(Dst * Hs / (2 * m)) * D ^ 2 ≤ T) :
    Q * D ^ 2 ≤ lam * J + T := by
  have a := mul_le_mul_of_nonneg_left h1 hlam
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hC) (sq_nonneg D)
  have c := mul_le_mul_of_nonneg_right hQ (sq_nonneg D)
  nlinarith

end KeplerHand.Ch2B
