module

public import KeplerHand.Ch3B.Power
public import KeplerHand.Ch3B.Printed

/-! Chapter 3, free side: (S6), and the same motion for the cube root. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

/-- what is known at a dot below the right position; `s = -b`, `z = r sin s` -/
structure BelowD (X Y t s z : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s ≤ 0.589
  z0 : 0 ≤ z
  z1 : z ≤ 0.13
  hz : z = rr X Y * sin s
  hs : sgnAng t X Y = -s
  L : ang t X Y - ang (X + Y - 1) X Y = s - Ar (rr X Y) s
  A0 : s * z / 2 ≤ Ar (rr X Y) s
  A1 : Ar (rr X Y) s ≤ rr X Y * (s ^ 2 / 2)
  w : (1 + t) / (X + Y) = 1 + 2 * z ^ 2 - 2 * z * √(1 + z ^ 2)
  tri : TriDots t X Y
  tlo : -0.2062 ≤ t

theorem below_data (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) : ∃ s z, BelowD X Y t s z := by
  have htl := below_tlo T h h1 ht0 hh
  have ht : TriDots t X Y := (T.height63 t X Y (abs_le.2 ⟨by linarith, by linarith [h.v1]⟩)
    (abs_le.2 ⟨by linarith [h.X0], by linarith [h.X1]⟩)
    (abs_le.2 ⟨by linarith [h.Y0], by linarith [h.Y1]⟩) hh).1
  have hv := tri_v h
  have hL := L_eq T h hv (by rw [Set.uIcc_of_ge h1]; exact tri_below h h1 ht)
  have hrho := rho_eq T h ht
  have hrf := (rho_facts T h ht).2.2
  obtain ⟨hr, hr2, hr8, -⟩ := h.r2
  have hs0 : sgnAng t X Y ≤ 0 := by
    rw [T.sgnArctan _ _ _ ht]
    rw [← arctan_zero]; apply arctan_mono; apply div_nonpos_of_nonpos_of_nonneg _ (sqrt_nonneg _); unfold rdot; linarith
  have s1 := (below_s T h h1 ht0 hh).le
  have hz := (below_z T h h1 ht0 hh).le
  obtain ⟨s, hs⟩ : ∃ s, sgnAng t X Y = -s := ⟨-sgnAng t X Y, by ring⟩
  rw [hs] at hL hrho hrf hs0 s1
  rw [Ar_neg] at hL
  simp only [sin_neg, mul_neg, neg_sq, neg_neg] at hL hrho hrf s1
  have s0 : 0 ≤ s := by linarith
  have hS0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith [pi_gt_three])
  have z0 : 0 ≤ rr X Y * sin s := by positivity
  have z1 : rr X Y * sin s ≤ 0.13 := by
    have e : rr X Y * sin s = ((X + Y - 1) - t) / (2 * √((X + Y) * (1 + t))) := by
      rw [← neg_inj, hrho]; ring
    rw [e]; exact hz
  have hA0 := le_Ar hr.le hr8 s0 (by linarith : s ≤ 0.73)
  have hA1 := Ar_le hr.le hr8 s0 (by linarith : s ≤ 0.73)
  refine ⟨s, rr X Y * sin s, s0, s1, z0, z1, rfl, hs, by rw [hL], hA0, ?_, ?_, ht, htl⟩
  · have := one_sub_sq_div_two_le_cos (x := s)
    have g1 : rr X Y * (1 - cos s) ≤ rr X Y * (s ^ 2 / 2) := by gcongr; linarith
    have : 0 ≤ s * (rr X Y * sin s) ^ 3 / 9 := by positivity
    linarith
  · rw [hrf]; ring

/-! ### scalar consequences -/
/-- `s/sin s ≤ 1.061` -/
theorem b_sin {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.589) : s ≤ 1.061 * sin s := by
  have := sin_ge7 s0
  have h2 : s ^ 2 ≤ 0.34693 := by nlinarith
  have h4 : 0 ≤ s ^ 5 * (0.34693 - s ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h5 : 0 ≤ s * (0.34693 - s ^ 2) ^ 2 := by positivity
  have h6 : 0 ≤ s * (0.34693 - s ^ 2) := mul_nonneg s0 (by linarith)
  linarith
/-- `(1.061)(.589)(.13)(.13/8+.045(.589)²)` -/
theorem b_J {s z : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.589) (z0 : 0 ≤ z) (z1 : z ≤ 0.13) :
    s * z * (z / 8 + 0.045 * s ^ 2) ≤ 0.589 * 0.13 * (0.13 / 8 + 0.045 * 0.589 ^ 2) := by
  gcongr
/-- `rL ≤ 1.061z - .485z² < .13` -/
theorem b_rL {s z r A : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 0.589) (z0 : 0 ≤ z) (z1 : z ≤ 0.13) (hr : 0 ≤ r)
    (hz : z = r * sin s) (A0 : 0.97 * (r * (1 - cos s)) ≤ A) :
    r * (s - A) ≤ 1.061 * z - 0.485 * z ^ 2 ∧ 1.061 * z - 0.485 * z ^ 2 < 0.13 := by
  have h1 := mul_le_mul_of_nonneg_left (b_sin s0 s1) hr
  have h2 := mul_le_mul_of_nonneg_left A0 hr
  have h3 : sin s ^ 2 / 2 ≤ 1 - cos s := by
    nlinarith [sin_sq_add_cos_sq s, sq_nonneg (1 - cos s)]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r * r)
  have h5 : z ^ 2 = r * r * sin s ^ 2 := by rw [hz]; ring
  constructor
  · linarith
  · nlinarith
theorem b_q {L r : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 0.589) (hr : 0 < r) (h : r * L ≤ 0.13) :
    0 ≤ r * (1 - cos L) + (L - sin L) ∧
    0.295 * (2 * r * (r * (1 - cos L) + (L - sin L))) ≤ 0.0098 := by
  have c0 := one_sub_sq_div_two_le_cos (x := L)
  have c1 := cos_le_one L
  have s0 := sin_ge_sub_cube hL0
  have s2 := sin_le hL0
  constructor
  · have : 0 ≤ r * (1 - cos L) := mul_nonneg hr.le (by linarith)
    linarith
  · have h1 : r * (1 - cos L) ≤ r * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h2 : r * (r * (1 - cos L) + (L - sin L)) ≤ r * (r * (L ^ 2 / 2) + L ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h0 : 0 ≤ r * L := by positivity
    have h3 : (r * L) * (r * L) ≤ 0.13 * 0.13 := by gcongr
    have h4 : (r * L) * L ^ 2 ≤ 0.13 * 0.589 ^ 2 := by gcongr
    linarith
theorem b_L {L r y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) (hr : 0 < r)
    (h : r * L ≤ 0.13) (hr2 : (0.12 + 0.5 * y) ≤ r ^ 2 * (2 * (1.26 - y))) : L ≤ 0.60 - 1.08 * y := by
  by_contra hc; push Not at hc
  have h1 : 0 < 0.60 - 1.08 * y := by linarith
  have h2 : r * (0.60 - 1.08 * y) < 0.13 := lt_of_lt_of_le (by gcongr) h
  have h3 : (r * (0.60 - 1.08 * y)) ^ 2 < 0.13 ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (0.60 - 1.08 * y))
  have h5 : (r * (0.60 - 1.08 * y)) ^ 2 * (2 * (1.26 - y)) < 0.13 ^ 2 * (2 * (1.26 - y)) := by
    gcongr; linarith
  have h6 : 0.13 ^ 2 * (2 * (1.26 - y)) ≤ (0.12 + 0.5 * y) * (0.60 - 1.08 * y) ^ 2 := by
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy), mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy)) hy0]
  nlinarith

theorem below_core (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let F0 := √(gramD (X + Y - 1) X Y)
    2.66 * |(1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L| ≤ 0.0069 ∧
    0 ≤ t - (X + Y - 1) + F0 * L ∧
    0.295 * (t - (X + Y - 1) + F0 * L) ≤ 0.0098 * (X + Y) ∧
    0 ≤ L ∧ L ≤ 0.60 - 1.08 * ((b + c) / 2) := by
  intro L F0
  obtain ⟨s, z, D⟩ := below_data T h h1 ht0 hh
  have hW := h.W0
  have hv1 := h.v1
  have s0 := D.s0; have s1 := D.s1; have z0 := D.z0; have z1 := D.z1
  obtain ⟨hr, hr2, hr8, hF0⟩ := h.r2
  have ht1 : 0 < 1 + t := by linarith
  have hr1 : rr X Y ≤ 0.3536 := by nlinarith
  have hL : L = s - Ar (rr X Y) s := D.L
  have hA : Ar (rr X Y) s ≤ s := by
    have : rr X Y * (s ^ 2 / 2) ≤ 0.3536 * (s ^ 2 / 2) := by gcongr
    have : 0 ≤ s * (0.589 - s) := mul_nonneg s0 (by linarith)
    linarith [D.A1]
  have hsz := mul_nonneg s0 z0
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have hL1 : L ≤ 0.589 := by rw [hL]; linarith [D.A0]
  have hrL : rr X Y * L ≤ 0.13 := by
    rw [hL]
    obtain ⟨k1, k2⟩ := b_rL s0 s1 z0 z1 hr.le D.hz
      (le_Ar97 hr.le s0 (by linarith) (by rw [← D.hz]; exact z0) (by rw [← D.hz]; exact z1))
    linarith
  -- (S7)
  have hF0' : F0 = 2 * (X + Y) * rr X Y := hF0
  have hF0p : 0 < F0 := by rw [hF0']; positivity
  have hS7 : (t - (X + Y - 1) + F0 * L) / F0 = rr X Y * (1 - cos L) + L - sin L := S7 T h D.tri
  have hq : t - (X + Y - 1) + F0 * L
      = (X + Y) * (2 * rr X Y * (rr X Y * (1 - cos L) + (L - sin L))) := by
    rw [div_eq_iff hF0p.ne'] at hS7
    rw [hS7, hF0']; ring
  obtain ⟨q0, q1⟩ := b_q hL0 hL1 hr hrL
  refine ⟨?_, ?_, ?_, hL0, ?_⟩
  · have hWq : 0 < (X + Y) ^ (1 / 4 : ℝ) := rpow_pos_of_pos hW _
    -- `J ≥ -W^{1/4} s z (z/8 + .045 s²)`, by (12)
    have j1 := twelve T h D.tri (Or.inl rfl : (1 / 4 : ℝ) = 1 / 4 ∨ _)
      (by rw [D.hs, abs_neg, abs_of_nonneg s0]; linarith)
    rw [D.hs, abs_neg, abs_of_nonneg s0, sin_neg, mul_neg, ← D.hz, ← D.hs] at j1
    -- `J ≤ 0`, by `φ(-z) ≥ 1 - z/2` and `A ≥ s z/2`
    have j2 : (1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L ≤ 0 := by
      obtain ⟨q, hq⟩ : ∃ q, q = ((1 + t) / (X + Y)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
      have hq0' : 0 ≤ q := by rw [hq]; positivity
      have hq4 : q ^ 4 = (1 + t) / (X + Y) := by
        rw [hq, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      have hqe : (1 + t) ^ (1 / 4 : ℝ) = (X + Y) ^ (1 / 4 : ℝ) * q := by
        rw [hq, div_rpow ht1.le hW.le]; field_simp
      have g1 := mul_le_mul_of_nonneg_left (root4_lo z0 z1 hq0' (hq4.trans D.w)) s0
      rw [D.hs, hqe, hL]
      have : 0 ≤ (X + Y) ^ (1 / 4 : ℝ) * (q * s - (s - Ar (rr X Y) s)) :=
        mul_nonneg hWq.le (by linarith [D.A0])
      linarith
    have hW4 : (X + Y) ^ (1 / 4 : ℝ) ≤ 1.061 := by
      have e : ((X + Y) ^ (1 / 4 : ℝ)) ^ 4 = X + Y := by
        rw [← rpow_natCast, ← rpow_mul hW.le]; norm_num
      by_contra hc; push Not at hc
      have : (1.061:ℝ) ^ 4 < ((X + Y) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
      rw [e] at this; norm_num at this; linarith
    rw [abs_of_nonpos j2]
    have k : (X + Y) ^ (1 / 4 : ℝ) * (s * z * (z / 8 + 0.045 * s ^ 2))
        ≤ 1.061 * (0.589 * 0.13 * (0.13 / 8 + 0.045 * 0.589 ^ 2)) := by
      have := b_J s0 s1 z0 z1
      gcongr
    have n : 2.66 * (1.061 * (0.589 * 0.13 * (0.13 / 8 + 0.045 * 0.589 ^ 2))) < (0.0069:ℝ) := by
      norm_num
    have j3 : -((1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L)
        ≤ (X + Y) ^ (1 / 4 : ℝ) * (s * z * (z / 8 + 0.045 * s ^ 2)) := by
      refine le_trans (neg_le_neg j1) (le_of_eq ?_); ring
    linarith
  · rw [hq]; positivity
  · rw [hq]; have := mul_le_mul_of_nonneg_left q1 hW.le; linarith
  · have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
    apply b_L hy0 (by linarith [h.h₁, h.sum]) hr hrL
    have hH := h.H1
    have hyv := h.yv
    have e : (1 - X) * (1 - Y) = rr X Y ^ 2 * (2 * (X + Y)) := by rw [hr2]; field_simp
    have : rr X Y ^ 2 * (2 * (X + Y)) ≤ rr X Y ^ 2 * (2 * (1.26 - (b + c) / 2)) := by
      gcongr; linarith
    linarith

/-- For the cube root the motion only gains, and `|b| ≤ 1.2 L`. -/
theorem below_cube (T : TrigLib) (h : Two a b c X Y) (h1 : t ≤ X + Y - 1) (ht0 : -1 < t)
    (hh : HeightGe 0.63 t X Y) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    0 ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 3 : ℝ) * L ∧
    0 ≤ L ∧ -(1.2 * L) ≤ sgnAng t X Y ∧ sgnAng t X Y ≤ 0 ∧ TriDots t X Y := by
  intro L
  obtain ⟨s, z, D⟩ := below_data T h h1 ht0 hh
  have hW := h.W0
  have ht1 : 0 < 1 + t := by linarith
  have hL : L = s - Ar (rr X Y) s := D.L
  have s0 := D.s0; have s1 := D.s1; have z0 := D.z0; have z1 := D.z1
  obtain ⟨hr, hr2, hr8, -⟩ := h.r2
  have hr1 : rr X Y ≤ 0.3536 := by nlinarith
  -- `A ≤ r s²/2 < .11 s`
  have hA : Ar (rr X Y) s ≤ 0.11 * s := by
    have : rr X Y * (s ^ 2 / 2) ≤ 0.3536 * (s ^ 2 / 2) := by gcongr
    have : 0 ≤ s * (0.589 - s) := mul_nonneg s0 (by linarith)
    linarith [D.A1]
  refine ⟨?_, by rw [hL]; linarith, by rw [hL, D.hs]; linarith, by rw [D.hs]; linarith, D.tri⟩
  have j1 := twelve T h D.tri (Or.inr rfl : (1 / 3 : ℝ) = 1 / 4 ∨ _)
    (by rw [D.hs, abs_neg, abs_of_nonneg s0]; linarith)
  refine le_trans ?_ j1
  rw [D.hs, abs_neg, abs_of_nonneg s0, sin_neg, mul_neg, ← D.hz]
  have h2 : s ^ 2 ≤ 0.34693 := by nlinarith
  have : 0 ≤ 2 * (1 / 3) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 3)) ^ 2 * -z := by linarith
  have := rpow_nonneg hW.le (1 / 3)
  positivity

end KeplerHand.Supported

namespace KeplerHand.Ch3B
export KeplerHand.Supported (below_cube)
end KeplerHand.Ch3B
