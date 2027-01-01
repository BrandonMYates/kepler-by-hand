module

public import KeplerHand.Contracts.LongDefs
public import KeplerHand.Ch9Long.Check

/-! Chapter 9, section 9, display (C): a function with nonpositive fourth derivative lies above the cubic
matching its values at `0, 1/2, 1` and its derivative at `1/2`. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long Set

/-- `c` bounds the four functionals `L, I, J, R` of `F` from below. -/
def Low (F : ℝ → ℝ) (c : Fin 4 → ℝ) : Prop := ∃ d, HasDerivAt F d (1 / 2) ∧ c 0 ≤ F 0 ∧
  3 * c 1 ≤ 4 * (F (1 / 2) - d / 2) - 2 * F 0 + F 1 ∧
  3 * c 2 ≤ 4 * (F (1 / 2) + d / 2) - 2 * F 1 + F 0 ∧ c 3 ≤ F 1

theorem Low.add {F G : ℝ → ℝ} {c e : Fin 4 → ℝ} (h : Low F c) (k : Low G e) :
    Low (fun x => F x + G x) (fun j => c j + e j) := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨d', k1, k2, k3, k4, k5⟩ := k
  exact ⟨d + d', h1.add k1, by linarith, by linarith, by linarith, by linarith⟩
theorem Low.smul {F : ℝ → ℝ} {c : Fin 4 → ℝ} (h : Low F c) {r : ℝ} (hr : 0 ≤ r) :
    Low (fun x => r * F x) (fun j => r * c j) := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := h
  have a2 := mul_le_mul_of_nonneg_left h2 hr
  have a3 := mul_le_mul_of_nonneg_left h3 hr
  have a4 := mul_le_mul_of_nonneg_left h4 hr
  have a5 := mul_le_mul_of_nonneg_left h5 hr
  exact ⟨r * d, h1.const_mul r, by linarith, by linarith, by linarith, by linarith⟩

/-- Taylor's formula with integral remainder at `0`: `F(z) = F(0) + F'(0) z + z² ∫ (1-t) F''(tz) dt` -/
theorem taylor_int {F F1 F2 F3 : ℝ → ℝ} (h1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F (F1 x) x)
    (h2 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F1 (F2 x) x)
    (h3 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F2 (F3 x) x) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ContinuousOn (fun t => (1 - t) * F2 (t * z)) (Icc 0 1) ∧
    F z = F 0 + F1 0 * z + z ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * F2 (t * z) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t * z ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    constructor <;> nlinarith [ht.1, ht.2, hz.1, hz.2, mul_nonneg ht.1 (sub_nonneg.2 hz.2),
      mul_nonneg ht.1 (by linarith [hz.1] : 0 ≤ z + 1)]
  have hc : ContinuousOn (fun t => (1 - t) * F2 (t * z)) (Icc 0 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul fun t ht => ?_
    exact ((h3 _ (hm t ht)).continuousAt.comp (f := fun t => t * z)
      (continuous_id.mul continuous_const).continuousAt).continuousWithinAt
  refine ⟨hc, ?_⟩
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => F (t * z) + (1 - t) * z * F1 (t * z))
      (z ^ 2 * ((1 - t) * F2 (t * z))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hl : HasDerivAt (fun t : ℝ => t * z) z t := by simpa using (hasDerivAt_id t).mul_const z
    have k1 : HasDerivAt (fun t => F (t * z)) (F1 (t * z) * z) t := (h1 _ (hm t ht)).comp t hl
    have k2 : HasDerivAt (fun t => F1 (t * z)) (F2 (t * z) * z) t := (h2 _ (hm t ht)).comp t hl
    have k3 : HasDerivAt (fun t : ℝ => (1 - t) * z) (-z) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).mul_const z
    exact (k1.add (k3.mul k2)).congr_deriv (by ring)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp; ring

/-- Display (C): `(F(z) - F(0) - F'(0) z) / z²` is concave when `F⁗ ≤ 0`; its chord on `[-1,1]`. -/
theorem chord_C {F F1 F2 F3 F4 : ℝ → ℝ} (h1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F (F1 x) x)
    (h2 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F1 (F2 x) x)
    (h3 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F2 (F3 x) x)
    (h4 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt F3 (F4 x) x) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, F4 x ≤ 0)
    {f : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    (1 - f) * F (-1) + f * F 1 + f * (1 - f) * ((1 - f) * (4 * (F 0 - F1 0 - F (-1)))
      + f * (4 * (F 0 + F1 0 - F 1))) ≤ F (2 * f - 1) := by
  have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) F2 := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun x hx => (h3 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h3 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (h4 x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hn x (interior_subset hx))
  have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have m2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have mz : 2 * f - 1 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith
  obtain ⟨c1, e1⟩ := taylor_int h1 h2 h3 m1
  obtain ⟨c2, e2⟩ := taylor_int h1 h2 h3 m2
  obtain ⟨c3, e3⟩ := taylor_int h1 h2 h3 mz
  have key : (1 - f) * (∫ t in (0 : ℝ)..1, (1 - t) * F2 (t * -1)) + f * (∫ t in (0 : ℝ)..1, (1 - t) * F2 (t * 1))
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * F2 (t * (2 * f - 1)) := by
    have i1 := c1.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
    have i2 := c2.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
    have i3 := c3.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one ((i1.const_mul _).add (i2.const_mul _)) i3 ?_
    intro t ht
    have q1 : t * -1 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have q2 : t * 1 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have := hconc.2 q1 q2 (by linarith : 0 ≤ 1 - f) f0 (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 - f) * (t * -1) + f * (t * 1) = t * (2 * f - 1) by ring] at this
    have := mul_le_mul_of_nonneg_left this (by linarith [ht.2] : 0 ≤ 1 - t)
    linarith
  have := mul_le_mul_of_nonneg_left key (sq_nonneg (2 * f - 1))
  rw [e1, e2, e3]
  nlinarith [this]

/-- the two lines of (C) agree -/
theorem C_lines (L I J R f : ℝ) : (1 - f) * L + f * R + f * (1 - f) * ((1 - f) * (3 * I - 2 * L - R)
    + f * (3 * J - L - 2 * R)) = bern ![L, I, J, R] f := by
  simp only [bern, Matrix.cons_val]; ring

/-- (C) for the parameter `f = (z+1)/2`, with entries that may be lowered independently -/
theorem above_cubic {F : ℝ → ℝ} (hF : Fourth F) {c : Fin 4 → ℝ} (hc : Low F c) {f : ℝ}
    (h0 : 0 ≤ f) (h1 : f ≤ 1) : bern c f ≤ F f := by
  obtain ⟨F1, F2, F3, F4, hh⟩ := hF
  obtain ⟨d, k1, k2, k3, k4, k5⟩ := hc
  have hd : F1 (1 / 2) = d := (hh (1 / 2) ⟨by norm_num, by norm_num⟩).1.unique k1
  have hm : ∀ x ∈ Icc (-1 : ℝ) 1, (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    constructor <;> linarith [hx.1, hx.2]
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) x := fun x =>
    ((hasDerivAt_id x).add_const 1).div_const 2
  have C := chord_C (F := fun z => F ((z + 1) / 2)) (F1 := fun z => F1 ((z + 1) / 2) * (1 / 2))
    (F2 := fun z => F2 ((z + 1) / 2) * (1 / 2) * (1 / 2))
    (F3 := fun z => F3 ((z + 1) / 2) * (1 / 2) * (1 / 2) * (1 / 2))
    (F4 := fun z => F4 ((z + 1) / 2) * (1 / 2) * (1 / 2) * (1 / 2) * (1 / 2))
    (fun x hx => (hh _ (hm x hx)).1.comp x (hl x))
    (fun x hx => ((hh _ (hm x hx)).2.1.comp x (hl x)).mul_const _)
    (fun x hx => (((hh _ (hm x hx)).2.2.1.comp x (hl x)).mul_const _).mul_const _)
    (fun x hx => ((((hh _ (hm x hx)).2.2.2.1.comp x (hl x)).mul_const _).mul_const _).mul_const _)
    (fun x hx => by have := (hh _ (hm x hx)).2.2.2.2; linarith) h0 h1
  beta_reduce at C
  rw [show (-1 + 1 : ℝ) / 2 = 0 by norm_num, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
    show (0 + 1 : ℝ) / 2 = 1 / 2 by norm_num, show (2 * f - 1 + 1) / 2 = f by ring, hd] at C
  refine le_trans ?_ C
  have h2 : 0 ≤ 1 - f := by linarith
  have a0 := mul_le_mul_of_nonneg_right k2 (pow_nonneg h2 3)
  have a1 := mul_le_mul_of_nonneg_right k3 (mul_nonneg h0 (pow_nonneg h2 2))
  have a2 := mul_le_mul_of_nonneg_right k4 (mul_nonneg (pow_nonneg h0 2) h2)
  have a3 := mul_le_mul_of_nonneg_right k5 (pow_nonneg h0 3)
  unfold bern
  nlinarith only [a0, a1, a2, a3]

end KeplerHand.Ch9.LongCheck
