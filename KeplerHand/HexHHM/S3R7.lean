module

public import KeplerHand.HexHHM.S3R7a
public import KeplerHand.Numerics

/-! Chapter 8, Section 3: the two tangents of the case `z ≤ .45` (`smallZ`), and (R7) (`r7`).
The five rows of the last table of Section 3 are `row1` to `row5`; `table1` to `table5` are the
printed values, each within `.001`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM

/-! ### Closed forms for the evaluator -/
theorem rpw (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) (e : ℝ) (he : e = -((n : ℝ) / k)) :
    x ^ e = ((x ^ (1 / (k:ℝ))) ^ n)⁻¹ := by
  rw [he, rpow_neg hx, ← rpow_natCast, ← rpow_mul hx]; congr 2; ring

theorem k0_val {r : ℝ} (hr : r ∈ Ir) :
    k0 r = 2.66 * 2 ^ (1 / 4 : ℝ) / 4 * (((1 - 0.185 / r) ^ (1 / 4 : ℝ)) ^ 5)⁻¹ := by
  have := rpw (wr r) (by linarith [(wr_bounds hr).2.1]) 5 4 (-(5 / 4)) (by norm_num)
  unfold k0; rw [this]; norm_num [wr]
theorem k0'_val {r : ℝ} (hr : r ∈ Ir) : k0' r = 2.66 * 2 ^ (1 / 4 : ℝ) / 4 *
    (-(5 / 4) * (((1 - 0.185 / r) ^ (1 / 4 : ℝ)) ^ 9)⁻¹ * (0.185 / r ^ 2)) := by
  have := rpw (wr r) (by linarith [(wr_bounds hr).2.1]) 9 4 (-(9 / 4)) (by norm_num)
  unfold k0'; rw [this]; norm_num [wr]
theorem Br_val {r : ℝ} (hr : r ∈ Ir) : Brad r = (2.66 * 2 ^ (1 / 4 : ℝ) * ((1 - 0.185 / r) ^ (1 / 4 : ℝ))⁻¹
    - 2.25 * 2 ^ (1 / 3 : ℝ) * ((1 - 0.185 / r) ^ (1 / 6 : ℝ))⁻¹) * (r / 0.185) := by
  have h := (wr_bounds hr).2.1
  have h1 := rpw (wr r) (by linarith) 1 4 (-(1 / 4)) (by norm_num)
  have h2 := rpw (wr r) (by linarith) 1 6 (-(1 / 6)) (by norm_num)
  unfold Brad; rw [h1, h2]; norm_num [wr]

/-! ### `z ≤ .45` -/
/-- the left side at `z = .45`, with the constant `c` -/
noncomputable def E45 (c r : ℝ) : ℝ :=
  c * k0 r * sin 0.9 - 2.356 * (sr r * sin 0.9 + (1 - 2 * r) * cos 0.9) + 1.30 * cos 0.9
noncomputable def E45' (c r : ℝ) : ℝ :=
  c * k0' r * sin 0.9 - 2.356 * (-(2 * (2 * r - 1)) / sr r * sin 0.9 - 2 * cos 0.9)

theorem s9 : 0 ≤ sin (0.9:ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])

theorem E45_convex {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ Ir (E45 c) := by
  have h := ((smul_cv k0_convex (mul_nonneg hc s9)).add
    (smul_cc sr_concave (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.356) s9)).neg).add
    (linear_convex (2 * 2.356 * cos 0.9) ((1.30 - 2.356) * cos 0.9))
  refine h.congr fun r _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, E45]; ring

theorem deriv_E45 (c : ℝ) {r : ℝ} (hr : r ∈ Ir) : HasDerivAt (E45 c) (E45' c r) r := by
  have hl : HasDerivAt (fun r : ℝ => 1 - 2 * r) (-2) r := by
    refine (((hasDerivAt_id r).const_mul 2).const_sub 1).congr_deriv (by norm_num)
  refine (((((deriv_k0 hr).const_mul c).mul_const (sin 0.9)).sub
    ((((deriv_sr hr).mul_const (sin 0.9)).add (hl.mul_const (cos 0.9))).const_mul 2.356)).add_const
      (1.30 * cos 0.9)).congr_deriv ?_
  unfold E45'; ring

theorem mem_333 : (0.333:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_44 : (0.44:ℝ) ∈ Ir := by constructor <;> norm_num

/-- "the tangent at `.333` has value `> .22` and negative slope" -/
theorem tangent_333 : 0.22 < E45 0.965 0.333 ∧ E45' 0.965 0.333 < 0 := by
  unfold E45 E45' sr
  rw [k0_val mem_333, k0'_val mem_333]
  constructor <;> num_bound
/-- "the tangent at `.44` has value `> .025` and slope between `-.043` and `-.041`" -/
theorem tangent_44 : 0.025 < E45 1 0.44 ∧ -0.043 < E45' 1 0.44 ∧ E45' 1 0.44 < -0.041 := by
  unfold E45 E45' sr
  rw [k0_val mem_44, k0'_val mem_44]
  refine ⟨?_, ?_, ?_⟩ <;> num_bound

theorem E45_low {r : ℝ} (hr : r ∈ Ir) (h : r ≤ 0.333) : 0 < E45 0.965 r := by
  have := tangent_le (E45_convex (by norm_num : (0:ℝ) ≤ 0.965)) mem_333 hr (deriv_E45 _ mem_333)
  obtain ⟨h1, h2⟩ := tangent_333
  nlinarith
theorem E45_high {r : ℝ} (hr : r ∈ Ir) (h : 0.333 ≤ r) : 0 < E45 1 r := by
  have := tangent_le (E45_convex (by norm_num : (0:ℝ) ≤ 1)) mem_44 hr (deriv_E45 _ mem_44)
  obtain ⟨h1, h2, h3⟩ := tangent_44
  have := hr.2
  rcases le_total r 0.44 with h' | h' <;> nlinarith

/-! ### From `h` to `r` -/
theorem r_mem {h : ℝ} (h1 : 0.63 ≤ h) (h2 : h < 1) (h3 : 0.315 ≤ 1 - h ^ 2) :
    0.185 / (1 - h ^ 2) ∈ Ir := by
  have hp : 0 < 1 - h ^ 2 := by linarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

theorem wr_eq {h : ℝ} (h2 : h < 1) (h1 : 0 < h) : wr (0.185 / (1 - h ^ 2)) = h ^ 2 := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  unfold wr; field_simp; ring

theorem sq_rpow {h : ℝ} (h1 : 0 < h) (α β : ℝ) (e : β = 2 * α) : (h ^ 2) ^ α = h ^ β := by
  rw [← rpow_natCast, ← rpow_mul h1.le, e]; norm_num

theorem kk_eq_r {h : ℝ} (h1 : 0 < h) (h2 : h < 1) : kk h = cR5 h * k0 (0.185 / (1 - h ^ 2)) := by
  unfold kk k0
  rw [wr_eq h2 h1, sq_rpow h1 _ (-(5 / 2)) (by norm_num), rpow_neg h1.le]
  have : 0 < h ^ (5 / 2 : ℝ) := by positivity
  field_simp

theorem BB_eq_r {h : ℝ} (h1 : 0 < h) (h2 : h < 1) : BB h = Brad (0.185 / (1 - h ^ 2)) := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  unfold BB Brad
  rw [wr_eq h2 h1, sq_rpow h1 _ (-(1 / 2)) (by norm_num), sq_rpow h1 _ (-(1 / 3)) (by norm_num)]
  field_simp

theorem trig_qq {h : ℝ} (hr : 0.185 / (1 - h ^ 2) ∈ Ir) :
    sin (2 * qq h) = sr (0.185 / (1 - h ^ 2)) ∧
    cos (2 * qq h) = 1 - 2 * (0.185 / (1 - h ^ 2)) := by
  obtain ⟨h1, h2⟩ := hr
  have hs : sin (qq h) = √(0.185 / (1 - h ^ 2)) := by
    unfold qq
    exact sin_arcsin (by linarith [sqrt_nonneg (0.185 / (1 - h ^ 2))])
      (sqrt_le_one.2 (by linarith))
  have hc : cos (qq h) = √(1 - 0.185 / (1 - h ^ 2)) := by
    unfold qq; rw [cos_arcsin, sq_sqrt (by linarith)]
  constructor
  · rw [sin_two_mul, hs, hc, sr, sqrt_mul (by linarith)]; ring
  · rw [cos_two_mul', hs, hc, sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring

/-- "If `z ≤ .45`" -/
theorem smallZ : SmallZ := by
  intro h z h1 h2 h3 z0 z1
  have h0 : 0 < h := by linarith
  have hr := r_mem h1 h2 h3
  obtain ⟨e1, e2⟩ := trig_qq hr
  rw [e1, e2, kk_eq_r h0 h2]
  have hE : 0 < E45 (cR5 h) (0.185 / (1 - h ^ 2)) := by
    unfold cR5; split_ifs with hc
    · exact E45_low hr hc.le
    · exact E45_high hr (not_lt.1 hc)
  generalize 0.185 / (1 - h ^ 2) = r at *
  have hB : 0 < 1.30 - 2.356 * (1 - 2 * r) := by linarith [hr.1]
  have s2 : 0 ≤ sin (2 * z) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
  have s3 : 0 ≤ sin (0.9 - 2 * z) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
  have s9' : 0 < sin (0.9:ℝ) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have key : ((cR5 h * k0 r - 2.356 * sr r) * sin (2 * z)
      + (1.30 - 2.356 * (1 - 2 * r)) * cos (2 * z)) * sin 0.9
      = sin (2 * z) * E45 (cR5 h) r + (1.30 - 2.356 * (1 - 2 * r)) * sin (0.9 - 2 * z) := by
    rw [sin_sub]; unfold E45; ring
  refine pos_of_mul_pos_left ?_ s9'.le
  rw [key]
  rcases s2.eq_or_lt with h' | h'
  · have : 0 < sin (0.9 - 2 * z) := by
      refine sin_pos_of_pos_of_lt_pi ?_ (by linarith [pi_gt_three])
      by_contra hh
      have : z = 0.45 := by linarith
      rw [this] at h'; norm_num at h' s9'; linarith
    rw [← h']; nlinarith
  · have := mul_pos h' hE
    have := mul_nonneg hB.le s3
    linarith

/-! ### The table for (R7) -/
theorem mem_54 : (0.54:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_40 : (0.40:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_43 : (0.43:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_47 : (0.47:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_305 : (0.305:ℝ) ∈ Ir := by constructor <;> norm_num
theorem mem_588 : (0.588:ℝ) ∈ Ir := by constructor <;> norm_num

/-- `V_*(φ-.03)` at the five nodes -/
theorem Vend_305 : |Vend 0.305 - -1.404| < 0.001 := by
  unfold Vend sr; rw [Br_val mem_305, abs_lt]; constructor <;> num_bound
theorem Vend_333 : |Vend 0.333 - -1.242| < 0.001 := by
  unfold Vend sr; rw [Br_val mem_333, abs_lt]; constructor <;> num_bound
theorem Vend_40 : |Vend 0.40 - -0.947| < 0.001 := by
  unfold Vend sr; rw [Br_val mem_40, abs_lt]; constructor <;> num_bound
theorem Vend_47 : |Vend 0.47 - -0.700| < 0.001 := by
  unfold Vend sr; rw [Br_val mem_47, abs_lt]; constructor <;> num_bound
theorem Vend_588 : |Vend 0.588 - -0.359| < 0.001 := by
  unfold Vend sr; rw [Br_val mem_588, abs_lt]; constructor <;> num_bound

/-- `U_*(m)`, `U_*'(m)` with the constant `c`, at `z = φ - .03` -/
theorem table1 : |0.965 * (k0 0.54 * sin 0.45 ^ 2) - 0.244| < 0.001 ∧
    |0.965 * (k0' 0.54 * sin 0.45 ^ 2) - -0.294| < 0.001 ∧
    |V45 0.305 - -0.303| < 0.001 ∧ |V45 0.588 - -0.221| < 0.001 := by
  unfold V45 sr
  rw [k0_val mem_54, k0'_val mem_54, Br_val mem_305, Br_val mem_588]
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> num_bound
theorem table2 : |0.965 * (k0 0.333 * sg 0.333) - 1.343| < 0.001 ∧
    |0.965 * (k0' 0.333 * sg 0.333 + k0 0.333 * sg' 0.333) - -8.444| < 0.001 := by
  unfold sg sg' sr; rw [k0_val mem_333, k0'_val mem_333]
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> num_bound
theorem table3 : |1 * (k0 0.40 * sg 0.40) - 0.980| < 0.001 ∧
    |1 * (k0' 0.40 * sg 0.40 + k0 0.40 * sg' 0.40) - -4.372| < 0.001 := by
  unfold sg sg' sr; rw [k0_val mem_40, k0'_val mem_40]
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> num_bound
theorem table4 : |1 * (k0 0.43 * sg 0.43) - 0.863| < 0.001 ∧
    |1 * (k0' 0.43 * sg 0.43 + k0 0.43 * sg' 0.43) - -3.503| < 0.001 := by
  unfold sg sg' sr; rw [k0_val mem_43, k0'_val mem_43]
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> num_bound
theorem table5 : |1 * (k0 0.47 * sg 0.47) - 0.739| < 0.001 ∧
    |1 * (k0' 0.47 * sg 0.47 + k0 0.47 * sg' 0.47) - -2.756| < 0.001 := by
  unfold sg sg' sr; rw [k0_val mem_47, k0'_val mem_47]
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> num_bound

/-- the chord of a concave function -/
theorem chord_le {f : ℝ → ℝ} {a b r : ℝ} (hf : ConcaveOn ℝ Ir f) (ha : a ∈ Ir) (hb : b ∈ Ir)
    (h1 : a ≤ r) (h2 : r ≤ b) (hab : a < b) :
    (b - r) * f a + (r - a) * f b ≤ (b - a) * f r := by
  have hd : 0 < b - a := by linarith
  have := hf.2 ha hb (div_nonneg (sub_nonneg.2 h2) hd.le) (div_nonneg (sub_nonneg.2 h1) hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at this
  rw [show (b - r) / (b - a) * a + (r - a) / (b - a) * b = r by field_simp; ring] at this
  have := mul_le_mul_of_nonneg_left this hd.le
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- tangent of `U_*` at `m`, chord of `V_*`, and the subtraction `13 (b-a)²/8` -/
theorem row_end {c a b m r u u' va vb : ℝ} (hc : 0 ≤ c) (hm : m ∈ Ir) (ha : a ∈ Ir) (hb : b ∈ Ir)
    (hr : r ∈ Ir) (h1 : a ≤ r) (h2 : r ≤ b) (hab : a < b)
    (hu : |c * (k0 m * sg m) - u| < 0.001)
    (hu' : |c * (k0' m * sg m + k0 m * sg' m) - u'| < 0.001)
    (hva : |Vend a - va| < 0.001) (hvb : |Vend b - vb| < 0.001)
    (pa : 0 < u - 0.001 + u' * (a - m) - 0.001 * |a - m| + (va - 0.001) - 13 * (b - a) ^ 2 / 8)
    (pb : 0 < u - 0.001 + u' * (b - m) - 0.001 * |b - m| + (vb - 0.001) - 13 * (b - a) ^ 2 / 8) :
    0 < c * k0 r * sg r + Vend r := by
  have hU := tangent_le (smul_cv Uend_convex hc) hm hr
    (((deriv_k0 hm).mul (deriv_sg hm)).const_mul c)
  have hV := chord_le Vend_concave ha hb h1 h2 hab
  have lin : ∀ x, u - 0.001 + u' * (x - m) - 0.001 * |x - m| ≤
      c * (k0 m * sg m) + c * (k0' m * sg m + k0 m * sg' m) * (x - m) := by
    intro x
    have k1 := (abs_lt.1 hu).1
    have k2 : |(c * (k0' m * sg m + k0 m * sg' m) - u') * (x - m)| ≤ 0.001 * |x - m| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu'.le (abs_nonneg _)
    have k3 := neg_abs_le ((c * (k0' m * sg m + k0 m * sg' m) - u') * (x - m))
    linarith
  have la := lin a
  have lb := lin b
  have k1 := (abs_lt.1 hva).1
  have k2 := (abs_lt.1 hvb).1
  generalize c * (k0' m * sg m + k0 m * sg' m) = s at *
  generalize c * (k0 m * sg m) = s0 at *
  have q1 : 0 < s0 + s * (a - m) + Vend a - 13 * (b - a) ^ 2 / 8 := by linarith
  have q2 : 0 < s0 + s * (b - m) + Vend b - 13 * (b - a) ^ 2 / 8 := by linarith
  have q3 : 0 < (b - r) * (s0 + s * (a - m) + Vend a - 13 * (b - a) ^ 2 / 8)
      + (r - a) * (s0 + s * (b - m) + Vend b - 13 * (b - a) ^ 2 / 8) := by
    rcases h1.eq_or_lt with h | h
    · have := mul_pos (by linarith : 0 < b - r) q1
      rw [← h]; rw [← h] at this; linarith
    · have := mul_nonneg (sub_nonneg.2 h2) q1.le
      have := mul_pos (sub_pos.2 h) q2
      linarith
  have q4 : 0 ≤ (b - a) * (2 * r - a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have q5 : 0 < (b - a) * (c * k0 r * sg r + Vend r) := by
    have := mul_le_mul_of_nonneg_left hU (by linarith : 0 ≤ b - a)
    linarith
  exact pos_of_mul_pos_right q5 (by linarith)

theorem row1 {r : ℝ} (hr : r ∈ Ir) : 0 < 0.965 * k0 r * sin 0.45 ^ 2 + V45 r := by
  obtain ⟨t1, t2, t3, t4⟩ := table1
  rw [abs_lt] at t1 t2 t3 t4
  have hU := tangent_le k0_convex mem_54 hr (deriv_k0 mem_54)
  have hU := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 0.965 * sin (0.45:ℝ) ^ 2)
  have hV := chord_le V45_concave mem_305 mem_588 hr.1 hr.2 (by norm_num)
  obtain ⟨h1, h2⟩ := hr
  have k : 0.965 * sin (0.45:ℝ) ^ 2 * (k0 0.54 + k0' 0.54 * (r - 0.54)) =
    0.965 * (k0 0.54 * sin 0.45 ^ 2) + 0.965 * (k0' 0.54 * sin 0.45 ^ 2) * (r - 0.54) := by ring
  rw [k] at hU
  generalize 0.965 * (k0 0.54 * sin 0.45 ^ 2) = s0 at *
  generalize 0.965 * (k0' 0.54 * sin 0.45 ^ 2) = s at *
  nlinarith
theorem row2 {r : ℝ} (h1 : 0.305 ≤ r) (h2 : r ≤ 0.333) : 0 < 0.965 * k0 r * sg r + Vend r :=
  row_end (by norm_num) mem_333 mem_305 mem_333 ⟨h1, by linarith⟩ h1 h2 (by norm_num)
    table2.1 table2.2 Vend_305 Vend_333 (by norm_num [abs_of_neg]) (by norm_num)
theorem row3 {r : ℝ} (h1 : 0.333 ≤ r) (h2 : r ≤ 0.40) : 0 < 1 * k0 r * sg r + Vend r :=
  row_end (by norm_num) mem_40 mem_333 mem_40 ⟨by linarith, by linarith⟩ h1 h2 (by norm_num)
    table3.1 table3.2 Vend_333 Vend_40 (by norm_num [abs_of_neg]) (by norm_num)
theorem row4 {r : ℝ} (h1 : 0.40 ≤ r) (h2 : r ≤ 0.47) : 0 < 1 * k0 r * sg r + Vend r :=
  row_end (by norm_num) mem_43 mem_40 mem_47 ⟨by linarith, by linarith⟩ h1 h2 (by norm_num)
    table4.1 table4.2 Vend_40 Vend_47 (by norm_num [abs_of_neg]) (by norm_num [abs_of_pos])
theorem row5 {r : ℝ} (h1 : 0.47 ≤ r) (h2 : r ≤ 0.588) : 0 < 1 * k0 r * sg r + Vend r :=
  row_end (by norm_num) mem_47 mem_47 mem_588 ⟨by linarith, h2⟩ h1 h2 (by norm_num)
    table5.1 table5.2 Vend_47 Vend_588 (by norm_num) (by norm_num [abs_of_pos])

/-! ### Concavity in `C = cos 2z` -/
theorem root_concave : ConcaveOn ℝ (Icc (-1) 1) (fun C : ℝ => √(1 - C ^ 2)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have x1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have y1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have e1 := sq_sqrt x1
  have e2 := sq_sqrt y1
  have := sqrt_nonneg (1 - x ^ 2)
  have := sqrt_nonneg (1 - y ^ 2)
  refine le_sqrt_of_sq_le ?_
  have hab2 : a * b * (√(1 - x ^ 2) * √(1 - y ^ 2)) ≤ a * b * (1 - x * y) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hb)
    nlinarith [sq_nonneg (√(1 - x ^ 2) - √(1 - y ^ 2)), sq_nonneg (x - y)]
  have ht : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
    rw [show (1:ℝ) = (a + b) ^ 2 by rw [hab]; norm_num]; ring
  nlinarith

/-- (R7) as a function of `C = cos 2z` at fixed `r` -/
noncomputable def GC (k r C : ℝ) : ℝ :=
  k * ((1 - C) / 2) + 0.65 * √(1 - C ^ 2) + 1.178 * (sr r * C - (1 - 2 * r) * √(1 - C ^ 2))
    - 5.56 * ((1 - ((1 - 2 * r) * C + sr r * √(1 - C ^ 2))) / 2) ^ 2 - Brad r

theorem GC_concave (k : ℝ) {r : ℝ} (hr : r ∈ Ir) : ConcaveOn ℝ (Icc (-1) 1) (GC k r) := by
  have hs := sr_gt hr
  have e := sr_sq hr
  have li : ∀ a b : ℝ, ConcaveOn ℝ (Icc (-1:ℝ) 1) (fun C => a * C + b) := fun a b =>
    ⟨convex_Icc _ _, fun x _ y _ s t _ _ hst => by
      simp only [smul_eq_mul]; refine le_of_eq ?_; linear_combination b * hst⟩
  have li' : ∀ a b : ℝ, ConvexOn ℝ (Icc (-1:ℝ) 1) (fun C => a * C + b) := fun a b =>
    ⟨convex_Icc _ _, fun x _ y _ s t _ _ hst => by
      simp only [smul_eq_mul]; refine le_of_eq ?_; linear_combination -b * hst⟩
  have hW : ConvexOn ℝ (Icc (-1:ℝ) 1)
      (fun C => (1 - ((1 - 2 * r) * C + sr r * √(1 - C ^ 2))) / 2) := by
    have h := (li' (-((1 - 2 * r) / 2)) (1 / 2)).add
      (root_concave.smul (by linarith : 0 ≤ sr r / 2)).neg
    refine h.congr fun C _ => ?_
    simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hW0 : ∀ ⦃C⦄, C ∈ Icc (-1:ℝ) 1 →
      0 ≤ (1 - ((1 - 2 * r) * C + sr r * √(1 - C ^ 2))) / 2 := by
    intro C hC
    have c1 : 0 ≤ 1 - C ^ 2 := by nlinarith [hC.1, hC.2]
    have e2 := sq_sqrt c1
    nlinarith [sq_nonneg ((1 - 2 * r) - C), sq_nonneg (sr r - √(1 - C ^ 2))]
  have h := ((li (-(k / 2) + 1.178 * sr r) (k / 2 - Brad r)).add
    (root_concave.smul (by linarith [hr.1] : 0 ≤ 0.65 - 1.178 * (1 - 2 * r)))).add
    ((hW.pow hW0 2).smul (by norm_num : (0:ℝ) ≤ 5.56)).neg
  refine h.congr fun C _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, smul_eq_mul, GC]; ring

/-- the left side of (R7) as `GC` -/
theorem G_eq (k : ℝ) {r q z : ℝ} (hs : sin (2 * q) = sr r) (hc : cos (2 * q) = 1 - 2 * r)
    (z0 : 0 ≤ z) (z1 : z ≤ π / 2) :
    k * sin z ^ 2 + 0.65 * sin (2 * z) + Lw (q - z) - Brad r = GC k r (cos (2 * z)) := by
  have h1 : sin (2 * z) = √(1 - cos (2 * z) ^ 2) := by
    rw [← sin_sq, sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  have h2 : ∀ w, sin w ^ 2 = (1 - cos (2 * w)) / 2 := fun w => by rw [cos_two_mul']
                                                                  nlinarith [sin_sq_add_cos_sq w]
  have h3 : sin (q - z) ^ 4 = (sin (q - z) ^ 2) ^ 2 := by ring
  have h4 : 2 * (q - z) = 2 * q - 2 * z := by ring
  unfold Lw GC
  rw [h3, h2 z, h2 (q - z), h4, sin_sub, cos_sub, hs, hc, ← h1]
  ring

/-- (R7) -/
theorem r7 : R7 := by
  intro h z h1 h2 h3 z0 z1
  have h0 : 0 < h := by linarith
  have hr := r_mem h1 h2 h3
  obtain ⟨e1, e2⟩ := trig_qq hr
  have q0 : 0 ≤ qq h := arcsin_nonneg.2 (sqrt_nonneg _)
  rw [BB_eq_r h0 h2, G_eq _ e1 e2 (by linarith) (by linarith), kk_eq_r h0 h2]
  have hcz : cR5 h = 0.965 ∧ 0.185 / (1 - h ^ 2) ≤ 0.333 ∨ cR5 h = 1 ∧ 0.333 ≤ 0.185 / (1 - h ^ 2) := by
    unfold cR5; split_ifs with hc
    · exact Or.inl ⟨rfl, hc.le⟩
    · exact Or.inr ⟨rfl, not_lt.1 hc⟩
  have a1 : 0 < GC (cR5 h * k0 (0.185 / (1 - h ^ 2))) (0.185 / (1 - h ^ 2)) (cos (2 * 0.45)) := by
    rw [← G_eq _ e1 e2 (by norm_num) (by linarith [pi_gt_three])]
    have k1 := row1 hr
    have k2 := k0_pos hr
    have hc : 0.965 ≤ cR5 h := by rcases hcz with h | h <;> linarith [h.1]
    have k3 : 0.965 * k0 (0.185 / (1 - h ^ 2)) * sin 0.45 ^ 2 ≤
        cR5 h * k0 (0.185 / (1 - h ^ 2)) * sin 0.45 ^ 2 := by gcongr
    have e : cR5 h * k0 (0.185 / (1 - h ^ 2)) * sin 0.45 ^ 2 + 0.65 * sin (2 * 0.45)
        + Lw (qq h - 0.45) - Brad (0.185 / (1 - h ^ 2)) =
        cR5 h * k0 (0.185 / (1 - h ^ 2)) * sin 0.45 ^ 2 + V45 (0.185 / (1 - h ^ 2)) := by
      have h2' : sin (qq h - 0.45) ^ 4 = ((1 - cos (2 * (qq h - 0.45))) / 2) ^ 2 := by
        rw [cos_two_mul']
        have := sin_sq_add_cos_sq (qq h - 0.45)
        rw [show cos (qq h - 0.45) ^ 2 = 1 - sin (qq h - 0.45) ^ 2 by linarith]; ring
      unfold Lw V45
      rw [h2', show 2 * (qq h - 0.45) = 2 * qq h - 0.9 by ring, sin_sub, cos_sub, e1, e2,
        show (2:ℝ) * 0.45 = 0.9 by norm_num]
      ring
    rw [e]; linarith
  have a2 : 0 < GC (cR5 h * k0 (0.185 / (1 - h ^ 2))) (0.185 / (1 - h ^ 2))
      (cos (2 * (π / 2 - qq h - 0.03))) := by
    rw [← G_eq _ e1 e2 (by linarith) (by linarith)]
    have hrow : 0 < cR5 h * k0 (0.185 / (1 - h ^ 2)) * sg (0.185 / (1 - h ^ 2))
        + Vend (0.185 / (1 - h ^ 2)) := by
      rcases hcz with ⟨hc, hh⟩ | ⟨hc, hh⟩ <;> rw [hc]
      · exact row2 hr.1 hh
      · rcases le_total (0.185 / (1 - h ^ 2)) 0.40 with h' | h'
        · exact row3 hh h'
        rcases le_total (0.185 / (1 - h ^ 2)) 0.47 with h'' | h''
        · exact row4 h' h''
        · exact row5 h'' hr.2
    have hz : 2 * (π / 2 - qq h - 0.03) = π - (2 * qq h + 0.06) := by ring
    have hw : 2 * (qq h - (π / 2 - qq h - 0.03)) = 2 * (2 * qq h) + 0.06 - π := by ring
    have f1 : sin (π / 2 - qq h - 0.03) ^ 2 = sg (0.185 / (1 - h ^ 2)) := by
      have := cos_two_mul' (π / 2 - qq h - 0.03)
      rw [hz, cos_pi_sub, cos_add, e1, e2] at this
      have := sin_sq_add_cos_sq (π / 2 - qq h - 0.03)
      unfold sg; linarith
    have f2 : sin (2 * (π / 2 - qq h - 0.03)) = sr (0.185 / (1 - h ^ 2)) * cos 0.06
        - (2 * (0.185 / (1 - h ^ 2)) - 1) * sin 0.06 := by
      rw [hz, sin_pi_sub, sin_add, e1, e2]; ring
    have es := sr_sq hr
    have c4 : cos (2 * (2 * qq h)) = 2 * (1 - 2 * (0.185 / (1 - h ^ 2))) ^ 2 - 1 := by
      rw [cos_two_mul, e2]
    have s4 : sin (2 * (2 * qq h)) = 2 * sr (0.185 / (1 - h ^ 2)) * (1 - 2 * (0.185 / (1 - h ^ 2))) := by
      rw [sin_two_mul, e1, e2]
    have f3 : sin (2 * (qq h - (π / 2 - qq h - 0.03))) =
        2 * (2 * (0.185 / (1 - h ^ 2)) - 1) * sr (0.185 / (1 - h ^ 2)) * cos 0.06
          + (1 - 2 * (2 * (0.185 / (1 - h ^ 2)) - 1) ^ 2) * sin 0.06 := by
      rw [hw, sin_sub_pi, sin_add, c4, s4]; ring
    have f4 : cos (2 * (qq h - (π / 2 - qq h - 0.03))) =
        (1 - 2 * (2 * (0.185 / (1 - h ^ 2)) - 1) ^ 2) * cos 0.06
          - 2 * (2 * (0.185 / (1 - h ^ 2)) - 1) * sr (0.185 / (1 - h ^ 2)) * sin 0.06 := by
      rw [hw, cos_sub_pi, cos_add, c4, s4]; ring
    have f5 : sin (qq h - (π / 2 - qq h - 0.03)) ^ 4
        = ((1 - cos (2 * (qq h - (π / 2 - qq h - 0.03)))) / 2) ^ 2 := by
      rw [cos_two_mul']
      have := sin_sq_add_cos_sq (qq h - (π / 2 - qq h - 0.03))
      rw [show cos (qq h - (π / 2 - qq h - 0.03)) ^ 2
        = 1 - sin (qq h - (π / 2 - qq h - 0.03)) ^ 2 by linarith]; ring
    unfold Lw
    rw [f5, f1, f2, f3, f4]
    unfold Vend at hrow
    linarith
  have m1 : cos (2 * z) ≤ cos (2 * 0.45) :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have m2 : cos (2 * (π / 2 - qq h - 0.03)) ≤ cos (2 * z) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have := (GC_concave (cR5 h * k0 (0.185 / (1 - h ^ 2))) hr).min_le_of_mem_Icc
    ⟨neg_one_le_cos _, cos_le_one _⟩ ⟨neg_one_le_cos _, cos_le_one _⟩ ⟨m2, m1⟩
  exact (lt_min a2 a1).trans_le this

end KeplerHand.HexHHM
