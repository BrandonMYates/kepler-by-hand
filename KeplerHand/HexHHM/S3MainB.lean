module

public import KeplerHand.HexHHM.S3MainA

/-! Chapter 8, Section 3, second part: "Curvature estimates" and the case `z ≤ .45`. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.HexHHM
open Supported (Rq s7a_lower s7a_upper)

theorem curvJ_bare (h x : ℝ) :
    curvJ 0 h x = h * ((1 - h ^ 2) * sin (2 * x)) / circS h x ^ 2 := by
  unfold curvJ; rw [rpow_zero]; ring

/-- `g = 2^{1/4}`, `w = h^{5/2}` -/
theorem Rq_data {h : ℝ} (h63 : 0.63 ≤ h) : ∃ g w : ℝ, 0 < g ∧ g ^ 4 = 2 ∧ 0 < w ∧ w ^ 2 = h ^ 5 ∧
    Rq h = g / (4 * w) := by
  have h0 : 0 < h := by linarith
  refine ⟨2 ^ (1 / 4 : ℝ), h ^ (5 / 2 : ℝ), by positivity, ?_, by positivity, ?_, rfl⟩ <;>
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem Rq_pos' {h : ℝ} (h63 : 0.63 ≤ h) : 0 < Rq h := by
  obtain ⟨g, w, g0, -, w0, -, e⟩ := Rq_data h63; rw [e]; positivity

/-- `R < .944` -/
theorem Rq_lt {h : ℝ} (h63 : 0.63 ≤ h) : Rq h < 0.944 := by
  obtain ⟨g, w, g0, g4, w0, w2, e⟩ := Rq_data h63
  have hg : g < 1.18921 := by
    by_contra hh; push Not at hh
    have := pow_le_pow_left₀ (by norm_num) hh 4
    rw [g4] at this; norm_num at this
  have hw : 0.31502 < w := by
    have h5 : 0.63 ^ 5 ≤ h ^ 5 := pow_le_pow_left₀ (by norm_num) h63 5
    by_contra hh; push Not at hh
    have := pow_le_pow_left₀ w0.le hh 2
    rw [w2] at this; norm_num at this h5; linarith
  rw [e, div_lt_iff₀ (by positivity)]; linarith

theorem cR5_mem (h : ℝ) : 0.965 ≤ cR5 h ∧ cR5 h ≤ 1 := by
  unfold cR5; split_ifs <;> norm_num
theorem kk_eq (h : ℝ) : kk h = cR5 h * (2.66 * Rq h) := by unfold kk Rq; ring
theorem kk_pos {h : ℝ} (h63 : 0.63 ≤ h) : 0 < kk h := by
  rw [kk_eq]; have := Rq_pos' h63; have := (cR5_mem h).1; positivity

namespace Caps
variable {h z x y : ℝ}

theorem lt_half (H : Caps h z x y) : z < π / 2 := (abs_lt.1 H.comp.1).2
theorem S_pos (H : Caps h z x y) : 0 < circS h z := circS_pos H.h0 H.h1 z

/-- `J_0 ≥ h sin 2z/.815²` -/
theorem bare_ge (H : Caps h z x y) (hz : 0 ≤ z) :
    h * ((1 - h ^ 2) * sin (2 * z)) / 0.815 ^ 2 ≤ curvJ 0 h z := by
  rw [curvJ_bare]
  have h2 : 0 ≤ sin (2 * z) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half])
  have := H.S_pos
  exact div_le_div_of_nonneg_left (mul_nonneg H.h0.le (mul_nonneg H.p_pos.le h2)) (by positivity)
    (pow_le_pow_left₀ this.le H.S_le 2)

/-- (R5), first inequality, active branch, at every `w` up to `z`: this is (S7a) -/
theorem R5_active' (H : Caps h z x y) {w : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) :
    (1 - h ^ 2) * (kk h * sin (2 * w) + 1.30 * cos (2 * w)) ≤ cmaj 2.66 (1 / 4) 0.325 h w := by
  have hs : sin w ^ 2 ≤ 0.70 := by
    refine le_trans (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hw
      (by linarith [H.lt_half, pi_pos])) (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) H.lt_half.le hwz) 2) H.sin_sq_le
  obtain ⟨a1, -, a3⟩ := s7a_lower h w H.h63 H.h1 hw (hwz.trans_lt H.lt_half) hs
  have hh : 0 < h ^ 2 := by have := H.h0; positivity
  have key : cR5 h * Rq h * ((1 - h ^ 2) * sin (2 * w)) ≤ curvJ (1 / 4) h w := by
    unfold cR5; split_ifs with hr
    · refine a3 ?_
      rw [div_le_iff₀ hh]; nlinarith [H.h63]
    · refine a1 ?_
      push Not at hr
      rw [le_div_iff₀ H.p_pos] at hr
      rw [div_le_iff₀ hh]; linarith
  rw [kk_eq]; unfold cmaj; linarith

theorem R5_active (H : Caps h z x y) (hz : 0 ≤ z) :
    (1 - h ^ 2) * (kk h * sin (2 * z) + 1.30 * cos (2 * z)) ≤ cmaj 2.66 (1 / 4) 0.325 h z :=
  H.R5_active' hz le_rfl

/-- the same on the bare branch -/
theorem R5_bare (H : Caps h z x y) (hz : 0 ≤ z) {K : ℝ} (hK : 2.92 ≤ K) :
    (1 - h ^ 2) * (kk h * sin (2 * z) + 1.30 * cos (2 * z)) ≤ cmaj K 0 0.325 h z := by
  have h2 : 0 ≤ (1 - h ^ 2) * sin (2 * z) := mul_nonneg H.p_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half]))
  have h1 := H.bare_ge hz
  have k1 : kk h ≤ 2.5111 := by
    rw [kk_eq]; nlinarith [Rq_lt H.h63, Rq_pos' H.h63, cR5_mem h]
  have k3 : 0 ≤ h * ((1 - h ^ 2) * sin (2 * z)) / 0.815 ^ 2 :=
    div_nonneg (mul_nonneg H.h0.le h2) (by norm_num)
  have k2 : 2.5111 * ((1 - h ^ 2) * sin (2 * z)) ≤ K * curvJ 0 h z := by
    refine le_trans ?_ (mul_le_mul hK h1 k3 (by linarith))
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    nlinarith [H.h63, mul_nonneg (sub_nonneg.2 H.h63) h2]
  unfold cmaj
  nlinarith [mul_le_mul_of_nonneg_right k1 h2]

/-- `k ≥ 1.30 tan φ` -/
theorem kk_ge (H : Caps h z x y) : 1.30 * cos (qq h) ≤ kk h * sin (qq h) := by
  obtain ⟨g, w, g0, g4, w0, w2, e⟩ := Rq_data H.h63
  have s0 := H.sin_qq_pos
  have c0 := H.cos_qq_pos
  have h1 : 0.965 * (2.66 * Rq h) * sin (qq h) ≤ kk h * sin (qq h) := by
    rw [kk_eq]
    have := (cR5_mem h).1; have := Rq_pos' H.h63
    gcongr
  refine le_trans ?_ h1
  rw [e, show 0.965 * (2.66 * (g / (4 * w))) * sin (qq h)
    = 0.641725 * g * sin (qq h) / w by field_simp; ring, le_div_iff₀ w0]
  refine le_of_sq_le_sq ?_ (by positivity)
  have g2 : 1.4142 ≤ g ^ 2 := by nlinarith [sq_nonneg (g ^ 2)]
  have r1 := H.sin_qq_sq
  have r2 : cos (qq h) ^ 2 = 1 - 0.185 / (1 - h ^ 2) := by
    rw [← r1]; linarith [sin_sq_add_cos_sq (qq h)]
  have poly : h ^ 5 * (0.815 - h ^ 2) ≤ 0.0625 := by
    have a : 0.63 ≤ h := H.h63
    have b : h ≤ 1 := by have := H.h_lt; linarith
    -- the maximum is at `h² = 5(.815)/7`, near `h = .763`: divide by `(h - .763)²`
    have h0 : 0 ≤ h := by linarith
    have q : 0 ≤ (h - 0.763) ^ 2 * (h ^ 5 + 1.526 * h ^ 4 + 0.931 * h ^ 3 + 0.533 * h ^ 2
        + 0.271 * h + 0.103) := by positivity
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, mul_nonneg h0 (sub_nonneg.2 b),
      pow_le_one₀ h0 b (n := 2), pow_le_one₀ h0 b (n := 3), pow_le_one₀ h0 b (n := 4)]
  have e1 : (1.30 * cos (qq h) * w) ^ 2 = 1.69 * (h ^ 5 * (0.815 - h ^ 2)) / (1 - h ^ 2) := by
    rw [mul_pow, mul_pow, w2, r2]
    have := H.p_pos.ne'
    field_simp; ring
  have e2 : (0.641725 * g * sin (qq h)) ^ 2 = 0.641725 ^ 2 * g ^ 2 * 0.185 / (1 - h ^ 2) := by
    rw [mul_pow, mul_pow, r1]; ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ H.p_pos.le
  nlinarith

/-- (R5), second inequality -/
theorem R5_second' (H : Caps h z x y) {w : ℝ} (hz : 0 ≤ w) (hwz : w ≤ z) :
    1.30 ≤ kk h * sin (2 * w) + 1.30 * cos (2 * w) := by
  have h1 := (hwz.trans (le_abs_self z)).trans H.abs_le_phi
  have c1 : sin (qq h) ≤ cos w := by
    have := cos_le_cos_of_nonneg_of_le_pi hz (by linarith [H.qq_gt, pi_pos]) h1
    rwa [cos_pi_div_two_sub] at this
  have s1 : sin w ≤ cos (qq h) := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [H.qq_gt]) h1
    rwa [sin_pi_div_two_sub] at this
  have s0 : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi hz (by linarith [H.lt_half, pi_pos])
  have k0 := kk_pos H.h63
  have := mul_nonneg s0 (by linarith [H.kk_ge, mul_le_mul_of_nonneg_left c1 k0.le] :
    0 ≤ kk h * cos w - 1.30 * sin w)
  rw [sin_two_mul, cos_two_mul]
  nlinarith [sin_sq_add_cos_sq w]

theorem R5_second (H : Caps h z x y) (hz : 0 ≤ z) :
    1.30 ≤ kk h * sin (2 * z) + 1.30 * cos (2 * z) := H.R5_second' hz le_rfl

/-- the angles `2x` for a coordinate above `q` when `h < .795` -/
theorem trig_partner (H : Caps h z x y) (hh : h < 0.795) (hz : qq h ≤ z) :
    0.922 ≤ sin (2 * z) := by
  have h1 := (le_abs_self z).trans H.abs_le_phi
  have c2 := H.cos_two_qq
  have r1 := H.r_ge
  have r2 : 0.185 / (1 - h ^ 2) ≤ 0.51 := by
    rw [div_le_iff₀ H.p_pos]; nlinarith [H.h63]
  have a1 : |cos (2 * z)| ≤ 0.3866 := by
    rw [abs_le]; constructor
    · have := cos_le_cos_of_nonneg_of_le_pi (by linarith [H.qq_gt] : 0 ≤ 2 * z)
        (by linarith [H.qq_gt] : π - 2 * qq h ≤ π) (by linarith)
      rw [cos_pi_sub] at this; linarith
    · have := cos_le_cos_of_nonneg_of_le_pi (by linarith [H.qq_gt] : 0 ≤ 2 * qq h)
        (by linarith [H.lt_half]) (by linarith : 2 * qq h ≤ 2 * z)
      linarith
  have a2 : cos (2 * z) ^ 2 ≤ 0.3866 ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.3866)])
  have a3 : 0 ≤ sin (2 * z) := sin_nonneg_of_nonneg_of_le_pi (by linarith [H.qq_gt])
    (by linarith [H.lt_half])
  nlinarith [sin_sq_add_cos_sq (2 * z)]
theorem cos_partner (H : Caps h z x y) {u v : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hv : cos (2 * u) ≤ v) :
    cos (2 * z) ≤ v :=
  (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half]) (by linarith)).trans hv

/-- the `HM` curvature on the bare branch -/
theorem V_bare (H : Caps h z x y) (hz : 0 ≤ z) {K : ℝ} (hK : 2.44 ≤ K) :
    (1 - h ^ 2) * (2.44 * 0.63 / 0.815 ^ 2 * sin (2 * z) - 2.356 * cos (2 * z))
      ≤ cmaj K 0 (-0.589) h z := by
  have h2 : 0 ≤ (1 - h ^ 2) * sin (2 * z) := mul_nonneg H.p_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.lt_half]))
  have h1 := H.bare_ge hz
  have k3 : 0 ≤ h * ((1 - h ^ 2) * sin (2 * z)) / 0.815 ^ 2 :=
    div_nonneg (mul_nonneg H.h0.le h2) (by norm_num)
  have k2 : 2.44 * 0.63 / 0.815 ^ 2 * ((1 - h ^ 2) * sin (2 * z)) ≤ K * curvJ 0 h z := by
    refine le_trans ?_ (mul_le_mul hK h1 k3 (by linarith))
    have : 2.44 * (0.63 * ((1 - h ^ 2) * sin (2 * z)) / 0.815 ^ 2) ≤
        2.44 * (h * ((1 - h ^ 2) * sin (2 * z)) / 0.815 ^ 2) := by
      gcongr; exact H.h63
    refine le_trans (le_of_eq ?_) this
    ring
  unfold cmaj; linarith

/-- the `HM` curvature on the active branch -/
theorem V_active (H : Caps h z x y) (hz : 0 ≤ z) {lam : ℝ} (hl : 2.25 ≤ lam) :
    2.25 * curvJ (1 / 3) h z - 2.356 * ((1 - h ^ 2) * cos (2 * z)) ≤
      cmaj lam (1 / 3) (-0.589) h z := by
  have := mul_le_mul_of_nonneg_right hl (curvJ_third_nonneg H.h63 H.h1 hz H.lt_half)
  unfold cmaj; linarith

/-- `J_{1/3}` from below, by monotonicity in `x` and `h` -/
theorem J_ge (H : Caps h z x y) {h' u v : ℝ} (hh : h ≤ h') (h1' : h' < 1) (u0 : 0 < u)
    (u1 : u ≤ 0.83) (hu : u ≤ z) (hv : v ≤ curvJ (1 / 3) h' u / (h' * (1 - h' ^ 2))) :
    v * (h * (1 - h ^ 2)) ≤ curvJ (1 / 3) h z := by
  have hp : 0 < h * (1 - h ^ 2) := mul_pos H.h0 H.p_pos
  have h2 := hv.trans (curvJ_third_div_anti H.h63 hh h1' u0.le (by linarith [pi_gt_three]))
  rw [le_div_iff₀ hp] at h2
  refine h2.trans ?_
  rcases hu.eq_or_lt with h3 | h3
  · rw [h3]
  · exact (cubeCurv.2.1 h u z H.h63 H.h1 u0.le h3 H.lt_half).le

end Caps

theorem J_795_586 : 0.40 ≤ curvJ (1 / 3) 0.795 0.586 / (0.795 * (1 - 0.795 ^ 2)) := by
  unfold curvJ circS circB; num_bound
theorem J_795_43 : 0.43 / 2.25 ≤ curvJ (1 / 3) 0.795 0.43 / (0.795 * (1 - 0.795 ^ 2)) := by
  unfold curvJ circS circB; num_bound

/-! ### The case `z = -s ≤ 0` -/

/-- `H_U ≥ 1.30 cos 2s - 2.511 (1.061) sin 2s` -/
theorem U_neg {h z x y : ℝ} (H : Caps h z x y) (hz : z ≤ 0) :
    (1 - h ^ 2) * (1.30 * cos (2 * -z) - 2.511 * 1.061 * sin (2 * -z)) ≤
      cmaj 2.66 (1 / 4) 0.325 h z := by
  have hs := H.sin_neg_le hz
  have hh : 0 < h ^ 2 := by have := H.h0; positivity
  have a1 : (1 - h ^ 2) / h ^ 2 ≤ 1.52 := by rw [div_le_iff₀ hh]; nlinarith [H.h63]
  have a0 : 0 < (1 - h ^ 2) / h ^ 2 := div_pos H.p_pos hh
  have he : 1 - 0.37 / (1 - h ^ 2) = 0.63 - 0.37 / ((1 - h ^ 2) / h ^ 2) := by
    have := H.p_pos.ne'; field_simp; ring
  rw [he] at hs
  obtain ⟨b1, b2, b3, b4⟩ := s7a_upper h (-z) H.h63 H.h1 (by linarith)
    (by linarith [(abs_lt.1 H.comp.1).1])
  have h2 : 0 ≤ (1 - h ^ 2) * sin (2 * -z) := mul_nonneg H.p_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_lt.1 H.comp.1).1]))
  have hR : 0 ≤ Rq h * ((1 - h ^ 2) * sin (2 * -z)) := mul_nonneg (Rq_pos' H.h63).le h2
  have hs' : ∀ v : ℝ, 0 < v → (1 - h ^ 2) / h ^ 2 ≤ v → sin (-z) ≤ 0.63 - 0.37 / v := by
    intro v hv hle
    have : 0.37 / v ≤ 0.37 / ((1 - h ^ 2) / h ^ 2) := div_le_div_of_nonneg_left (by norm_num) a0 hle
    linarith
  have key : curvJ (1 / 4) h (-z) ≤ 1.056 * Rq h * ((1 - h ^ 2) * sin (2 * -z)) := by
    rcases le_total ((1 - h ^ 2) / h ^ 2) 1 with c | c
    · exact b1 c hs
    rcases le_total ((1 - h ^ 2) / h ^ 2) 1.25 with c' | c'
    · have := b2 c c' ((hs' _ (by norm_num) c').trans (by norm_num)); nlinarith
    rcases le_total ((1 - h ^ 2) / h ^ 2) 1.40 with c'' | c''
    · have := b3 c' c'' ((hs' _ (by norm_num) c'').trans (by norm_num)); nlinarith
    · have := b4 c'' a1 ((hs' _ (by norm_num) a1).trans (by norm_num)); nlinarith
  rw [curvJ_neg] at key
  have e1 : cos (2 * z) = cos (2 * -z) := by rw [mul_neg, cos_neg]
  unfold cmaj; rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right (Rq_lt H.h63).le h2]

theorem U_neg_fun {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ s') (h2 : s' ≤ 0.398) :
    1.30 * cos (2 * s') - 2.511 * 1.061 * sin (2 * s') ≤
      1.30 * cos (2 * s) - 2.511 * 1.061 * sin (2 * s) := by
  have a := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * s) (by linarith [pi_gt_three])
    (by linarith : 2 * s ≤ 2 * s')
  have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ 2 * s)
    (by linarith [pi_gt_three]) (by linarith : 2 * s ≤ 2 * s')
  linarith

/-- on the active branch of `V` (dot at most `.37`) -/
theorem Caps.active_cos {h z x y : ℝ} (H : Caps h z x y) (hT : circT h z ≤ 0.37) :
    0.315 ≤ (1 - h ^ 2) * cos z ^ 2 := by unfold circT at hT; linarith
theorem Caps.active_p {h z x y : ℝ} (H : Caps h z x y) (hT : circT h z ≤ 0.37) :
    0.315 ≤ 1 - h ^ 2 := by
  have := H.active_cos hT
  have c : cos z ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq z, sq_nonneg (sin z)]
  nlinarith [mul_le_mul_of_nonneg_left c H.p_pos.le]
/-- `x < .765` -/
theorem Caps.active_lt {h z x y : ℝ} (H : Caps h z x y) (hT : circT h z ≤ 0.37) : z < 0.765 := by
  by_contra hh; push Not at hh
  have c := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [H.lt_half, pi_pos]) hh
  have c1 : cos z ≤ 0.7215 := c.trans (by num_bound)
  have := pow_le_pow_left₀ (cos_pos_of_abs H.comp.1).le c1 2
  nlinarith [H.active_cos hT, H.p_le, H.p_pos]

/-- negative `z`, `V` bare -/
theorem neg_bare {h z x y K : ℝ} (H : Caps h z x y) (hz : z ≤ 0) (hK : 2.44 ≤ K) :
    0 < cmaj K 0 (-0.589) h x + cmaj 2.66 (1 / 4) 0.325 h z := by
  have hx : qq h ≤ x := by linarith [H.pair_ge]
  have hx0 : 0 ≤ x := by linarith [H.qq_gt]
  have u1 := U_neg_fun (by linarith : 0 ≤ -z) H.neg_lt.le le_rfl
  have u2 : -1.01 < 1.30 * cos (2 * 0.398) - 2.511 * 1.061 * sin (2 * 0.398) := by num_bound
  have v1 := H.rot.V_bare hx0 hK
  have v2 := H.rot.trig_partner (H.h_of_nonpos hz) hx
  have v3 : cos (2 * x) ≤ 0.389 := H.rot.cos_partner (by norm_num) (by linarith [H.qq_gt] :
    0.586 ≤ x) (by num_bound)
  have := mul_pos H.p_pos (by nlinarith : 0 <
    (2.44 * 0.63 / 0.815 ^ 2 * sin (2 * x) - 2.356 * cos (2 * x))
     + (1.30 * cos (2 * -z) - 2.511 * 1.061 * sin (2 * -z)))
  linarith [U_neg H hz]

/-- negative `z`, `V` active -/
theorem neg_active {h z x y lam : ℝ} (H : Caps h z x y) (hz : z ≤ 0) (hl : 2.25 ≤ lam)
    (hT : circT h x ≤ 0.37) :
    0 < cmaj lam (1 / 3) (-0.589) h x + cmaj 2.66 (1 / 4) 0.325 h z := by
  have hx : qq h + -z ≤ x := by linarith [H.pair_ge]
  have hx0 : 0.586 ≤ x := by linarith [H.qq_gt]
  have hs : -z ≤ 0.179 := by linarith [H.rot.active_lt hT, H.qq_gt]
  have v1 := H.rot.V_active (by linarith : 0 ≤ x) hl
  have v2 := H.rot.J_ge (H.h_of_nonpos hz).le (by norm_num) (by norm_num) (by norm_num) hx0 J_795_586
  have v3 : 0.63 * (1 - h ^ 2) ≤ h * (1 - h ^ 2) := mul_le_mul_of_nonneg_right H.h63 H.p_pos.le
  have hU := U_neg H hz
  have goal : 0 < (2.25 * 0.63 * 0.40 - 2.356 * cos (2 * x))
     + (1.30 * cos (2 * -z) - 2.511 * 1.061 * sin (2 * -z)) := by
    rcases le_total (-z) 0.10 with h1 | h1
    · have u1 := U_neg_fun (by linarith : 0 ≤ -z) h1 (by norm_num)
      have u2 : 0.74 < 1.30 * cos (2 * 0.10) - 2.511 * 1.061 * sin (2 * 0.10) := by num_bound
      have c : cos (2 * x) ≤ 0.389 := H.rot.cos_partner (by norm_num) hx0 (by num_bound)
      linarith
    · have u1 := U_neg_fun (by linarith : 0 ≤ -z) hs (by norm_num)
      have u2 : 0.27 < 1.30 * cos (2 * 0.179) - 2.511 * 1.061 * sin (2 * 0.179) := by num_bound
      have c : cos (2 * x) ≤ cos 1.372 := H.rot.cos_partner (by norm_num)
        (by linarith [H.qq_gt] : 0.686 ≤ x) (by norm_num)
      have c' : cos 1.372 < 0.198 := by num_bound
      linarith
  have := mul_pos H.p_pos goal
  linarith

/-! ### `z ≥ 0`: the curvature cases -/

theorem U_pos_ge {h z x y : ℝ} (H : Caps h z x y) (hz : 0 ≤ z) :
    (1 - h ^ 2) * 1.30 ≤ (1 - h ^ 2) * (kk h * sin (2 * z) + 1.30 * cos (2 * z)) :=
  mul_le_mul_of_nonneg_left (H.R5_second hz) H.p_pos.le

/-- `V` active, `x ≥ .43` -/
theorem pos_active_high {h z x y lam : ℝ} (H : Caps h z x y) (hl : 2.25 ≤ lam)
    (hT : circT h x ≤ 0.37) (hx : 0.43 ≤ x) :
    -(1.30 * (1 - h ^ 2)) < cmaj lam (1 / 3) (-0.589) h x := by
  have c1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [H.rot.lt_half, pi_pos]) hx
  have c2 : cos x ≤ 0.909 := c1.trans (by num_bound)
  have c3 := pow_le_pow_left₀ (cos_pos_of_abs H.comp.2.1).le c2 2
  have hh : h ≤ 0.795 := by
    nlinarith [H.rot.active_cos hT, mul_le_mul_of_nonneg_left c3 H.p_pos.le, H.h63]
  have v1 := H.rot.V_active (by linarith : 0 ≤ x) hl
  have v2 := H.rot.J_ge hh (by norm_num) (by norm_num) (by norm_num) hx J_795_43
  have v3 : 0.63 * (1 - h ^ 2) ≤ h * (1 - h ^ 2) := mul_le_mul_of_nonneg_right H.h63 H.p_pos.le
  have c : cos (2 * x) ≤ 0.6525 := H.rot.cos_partner (by norm_num) hx (by num_bound)
  have := mul_pos H.p_pos (by linarith : 0 < 1.30 + 0.43 * 0.63 - 2.356 * cos (2 * x))
  linarith

/-- `V` bare, `x ≥ .20` -/
theorem pos_bare_high {h z x y K : ℝ} (H : Caps h z x y) (hK : 2.44 ≤ K) (hx : 0.20 ≤ x) :
    -(1.30 * (1 - h ^ 2)) < cmaj K 0 (-0.589) h x := by
  have v1 := H.rot.V_bare (by linarith : 0 ≤ x) hK
  have goal : 0 < 1.30 + 2.44 * 0.63 / 0.815 ^ 2 * sin (2 * x) - 2.356 * cos (2 * x) := by
    rcases le_total (2 * x) (π / 2) with h1 | h1
    · have a := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1
        (by linarith : 2 * 0.20 ≤ 2 * x)
      have b := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos])
        (by linarith : 2 * 0.20 ≤ 2 * x)
      have c : 0 < 1.30 + 2.44 * 0.63 / 0.815 ^ 2 * sin (2 * 0.20) - 2.356 * cos (2 * 0.20) := by
        num_bound
      linarith
    · have a := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * x)
        (by linarith [H.rot.lt_half])
      have b := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [H.rot.lt_half, pi_pos])
      linarith
  have := mul_pos H.p_pos goal
  linarith

/-- `V` active, `0 ≤ z ≤ .45` -/
theorem pos_active_small (hs : SmallZ) {h z x y lam : ℝ} (H : Caps h z x y) (hl : 2.25 ≤ lam)
    (hT : circT h x ≤ 0.37) (z0 : 0 ≤ z) (z1 : z ≤ 0.45) :
    0 < cmaj lam (1 / 3) (-0.589) h x
      + (1 - h ^ 2) * (kk h * sin (2 * z) + 1.30 * cos (2 * z)) := by
  have g := hs h z H.h63 H.h1 (H.rot.active_p hT) z0 z1
  have hx : qq h - z ≤ x := by linarith [H.pair_ge]
  have hx0 : 0 ≤ qq h - z := by linarith [H.qq_gt]
  have v1 := H.rot.V_active (by linarith : 0 ≤ x) hl
  have v2 := curvJ_third_nonneg H.h63 H.h1 (by linarith : 0 ≤ x) H.rot.lt_half
  have c : cos (2 * x) ≤ cos (2 * (qq h - z)) := H.rot.cos_partner hx0 hx le_rfl
  rw [show 2 * (qq h - z) = 2 * qq h - 2 * z by ring, cos_sub] at c
  have := mul_pos H.p_pos (by nlinarith : 0 < kk h * sin (2 * z) + 1.30 * cos (2 * z)
    - 2.356 * cos (2 * x))
  linarith

end KeplerHand.HexHHM
