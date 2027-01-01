module

public import KeplerHand.HexHHM.S3Defs

/-! Chapter 8, Section 3: the convexity facts behind the two tables, as functions of
`r = sin² q = .185/p`. Here `h² = w(r) = 1 - .185/r`, `d = 2r - 1 = -cos 2q`, `s = √(1-d²) = sin 2q`.
* `k0_convex`, `k0_anti`: `k` is positive, decreasing and convex.
* `B_convex`: `B` is convex, as `r/.185` times a difference of powers of `1 - .185/r`.
* `sg_convex`, `sg_anti`: `sin² z` at `z = φ - .03`.  `Uend_convex`: their product.
* `V45_concave`: `V_*` at `z = .45`.  `Vend_concave`: `V_*'' < 13` at `z = φ - .03`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM

/-- the range of `r` -/
def Ir : Set ℝ := Icc 0.305 0.588

noncomputable def wr (r : ℝ) : ℝ := 1 - 0.185 / r
noncomputable def sr (r : ℝ) : ℝ := 2 * √(r * (1 - r))
/-- `k` without the constant `c` -/
noncomputable def k0 (r : ℝ) : ℝ := 2.66 * 2 ^ (1 / 4 : ℝ) / 4 * wr r ^ (-(5 / 4) : ℝ)
noncomputable def k0' (r : ℝ) : ℝ :=
  2.66 * 2 ^ (1 / 4 : ℝ) / 4 * (-(5 / 4) * wr r ^ (-(9 / 4) : ℝ) * (0.185 / r ^ 2))
noncomputable def Brad (r : ℝ) : ℝ :=
  (2.66 * 2 ^ (1 / 4 : ℝ) * wr r ^ (-(1 / 4) : ℝ) - 2.25 * 2 ^ (1 / 3 : ℝ) * wr r ^ (-(1 / 6) : ℝ))
    * (r / 0.185)
/-- `sin² z` at `z = φ - .03` -/
noncomputable def sg (r : ℝ) : ℝ := (1 - ((2 * r - 1) * cos 0.06 + sr r * sin 0.06)) / 2
noncomputable def sg' (r : ℝ) : ℝ := (-(2 * cos 0.06 + (-(2 * (2 * r - 1)) / sr r) * sin 0.06)) / 2
/-- `V_*` at `z = .45` -/
noncomputable def V45 (r : ℝ) : ℝ :=
  0.65 * sin 0.9 + 1.178 * (sr r * cos 0.9 + (2 * r - 1) * sin 0.9)
    - 5.56 * ((1 - (-(2 * r - 1) * cos 0.9 + sr r * sin 0.9)) / 2) ^ 2 - Brad r
/-- `V_*` at `z = φ - .03` -/
noncomputable def Vend (r : ℝ) : ℝ :=
  0.65 * (sr r * cos 0.06 - (2 * r - 1) * sin 0.06)
    + 1.178 * (2 * (2 * r - 1) * sr r * cos 0.06 + (1 - 2 * (2 * r - 1) ^ 2) * sin 0.06)
    - 5.56 * ((1 - ((1 - 2 * (2 * r - 1) ^ 2) * cos 0.06 - 2 * (2 * r - 1) * sr r * sin 0.06)) / 2) ^ 2
    - Brad r

theorem Ir_convex : Convex ℝ Ir := convex_Icc _ _

theorem wr_bounds {r : ℝ} (hr : r ∈ Ir) : 0 < r ∧ 0.39 < wr r ∧ wr r < 1 := by
  obtain ⟨h1, h2⟩ := hr
  have h0 : 0 < r := by linarith
  refine ⟨h0, ?_, ?_⟩
  · have : 0.185 / r < 0.61 := by rw [div_lt_iff₀ h0]; linarith
    unfold wr; linarith
  · have : 0 < 0.185 / r := by positivity
    unfold wr; linarith

theorem deriv_wr {r : ℝ} (hr : r ∈ Ir) : HasDerivAt wr (0.185 / r ^ 2) r := by
  have h0 := (wr_bounds hr).1
  refine ((((hasDerivAt_id r).inv h0.ne').const_mul 0.185).const_sub 1).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp; ring
  · exact Filter.Eventually.of_forall fun x => by simp [wr, div_eq_mul_inv]

theorem deriv_wpow {r : ℝ} (hr : r ∈ Ir) (α β : ℝ) (hβ : β = α - 1) :
    HasDerivAt (fun r => wr r ^ α) (α * wr r ^ β * (0.185 / r ^ 2)) r := by
  subst hβ
  have := (deriv_wr hr).rpow_const (p := α) (Or.inl (by linarith [(wr_bounds hr).2.1] : wr r ≠ 0) )
  refine this.congr_deriv (by ring)

/-- second derivative test on the range -/
theorem convex_of {f f' f'' : ℝ → ℝ} (h1 : ∀ r ∈ Ir, HasDerivAt f (f' r) r)
    (h2 : ∀ r ∈ Ir, HasDerivAt f' (f'' r) r) (h : ∀ r ∈ Ir, 0 ≤ f'' r) : ConvexOn ℝ Ir f :=
  convexOn_of_hasDerivWithinAt2_nonneg Ir_convex
    (fun r hr => (h1 r hr).continuousAt.continuousWithinAt)
    (fun r hr => (h1 r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => (h2 r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => h r (interior_subset hr))

theorem deriv_inv2 {r : ℝ} (h0 : 0 < r) :
    HasDerivAt (fun r : ℝ => 0.185 / r ^ 2) (-(0.37 / r ^ 3)) r := by
  have := ((hasDerivAt_pow 2 r).inv (by positivity)).const_mul 0.185
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp; norm_num; ring
  · exact Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv]

theorem deriv_k0 {r : ℝ} (hr : r ∈ Ir) : HasDerivAt k0 (k0' r) r :=
  (deriv_wpow hr (-(5 / 4)) (-(9 / 4)) (by norm_num)).const_mul _

/-- `k` is convex. -/
theorem k0_convex : ConvexOn ℝ Ir k0 := by
  refine convex_of (f'' := fun r => 2.66 * 2 ^ (1 / 4 : ℝ) / 4 *
    (-(5 / 4) * (-(9 / 4) * wr r ^ (-(13 / 4) : ℝ) * (0.185 / r ^ 2)) * (0.185 / r ^ 2)
      + -(5 / 4) * wr r ^ (-(9 / 4) : ℝ) * (-(0.37 / r ^ 3)))) (fun r hr => deriv_k0 hr) ?_ ?_
  · intro r hr
    exact (((deriv_wpow hr (-(9 / 4)) (-(13 / 4)) (by norm_num)).const_mul _).mul
      (deriv_inv2 (wr_bounds hr).1)).const_mul _
  · intro r hr
    obtain ⟨h0, h1, -⟩ := wr_bounds hr
    have a : 0 < wr r ^ (-(13 / 4) : ℝ) := rpow_pos_of_pos (by linarith) _
    have b : 0 < wr r ^ (-(9 / 4) : ℝ) := rpow_pos_of_pos (by linarith) _
    have : (0:ℝ) ≤ 5 / 4 * (9 / 4 * wr r ^ (-(13 / 4) : ℝ) * (0.185 / r ^ 2)) * (0.185 / r ^ 2)
      + 5 / 4 * wr r ^ (-(9 / 4) : ℝ) * (0.37 / r ^ 3) := by positivity
    refine mul_nonneg (by positivity) (by linarith)

theorem k0_pos {r : ℝ} (hr : r ∈ Ir) : 0 < k0 r := by
  have : 0 < wr r ^ (-(5 / 4) : ℝ) := rpow_pos_of_pos (by linarith [(wr_bounds hr).2.1]) _
  unfold k0; positivity

/-- a convex function with nonpositive slope at the right end decreases -/
theorem anti_of {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ConvexOn ℝ Ir f)
    (h1 : ∀ r ∈ Ir, HasDerivAt f (f' r) r) (h : ∀ r ∈ Ir, f' r ≤ 0) : AntitoneOn f Ir := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have := (hf.slope_le_of_hasDerivAt ha hb hab (h1 b hb)).trans (h b hb)
  rw [slope_def_field, div_le_iff₀ (by linarith)] at this
  linarith

theorem k0_anti : AntitoneOn k0 Ir := anti_of k0_convex (fun r hr => deriv_k0 hr) fun r hr => by
  have a : 0 < wr r ^ (-(9 / 4) : ℝ) := rpow_pos_of_pos (by linarith [(wr_bounds hr).2.1]) _
  have h0 := (wr_bounds hr).1
  have : (0:ℝ) ≤ 2.66 * 2 ^ (1 / 4 : ℝ) / 4 * (5 / 4 * wr r ^ (-(9 / 4) : ℝ) * (0.185 / r ^ 2)) := by
    positivity
  unfold k0'; linarith

theorem deriv_rw {r : ℝ} (hr : r ∈ Ir) (α β : ℝ) (hβ : β = α - 1) :
    HasDerivAt (fun r => r * wr r ^ α) (wr r ^ α + α * (0.185 / r) * wr r ^ β) r := by
  refine ((hasDerivAt_id r).mul (deriv_wpow hr α β hβ)).congr_deriv ?_
  have h0 := (wr_bounds hr).1
  simp only [id]; field_simp

theorem deriv_rw2 {r : ℝ} (hr : r ∈ Ir) (α β γ : ℝ) (hβ : β = α - 1) (hγ : γ = β - 1) :
    HasDerivAt (fun r => wr r ^ α + α * (0.185 / r) * wr r ^ β)
      (α * β * (0.185 ^ 2 / r ^ 3) * wr r ^ γ) r := by
  have h0 := (wr_bounds hr).1
  have hi : HasDerivAt (fun r : ℝ => α * (0.185 / r)) (α * (-(0.185 / r ^ 2))) r := by
    have := (((hasDerivAt_id r).inv h0.ne').const_mul 0.185).const_mul α
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp; ring
    · exact Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv]
  refine ((deriv_wpow hr α β hβ).add (hi.mul (deriv_wpow hr β γ hγ))).congr_deriv ?_
  field_simp; ring

/-- `B` is convex: the larger positive coefficient is on the larger power. -/
theorem B_convex : ConvexOn ℝ Ir Brad := by
  have e : Brad = fun r => 2.66 * 2 ^ (1 / 4 : ℝ) / 0.185 * (r * wr r ^ (-(1 / 4) : ℝ))
      - 2.25 * 2 ^ (1 / 3 : ℝ) / 0.185 * (r * wr r ^ (-(1 / 6) : ℝ)) := by
    funext r; unfold Brad; ring
  rw [e]
  refine convex_of (fun r hr => ((deriv_rw hr _ (-(5 / 4)) (by norm_num)).const_mul _).sub
      ((deriv_rw hr _ (-(7 / 6)) (by norm_num)).const_mul _))
    (fun r hr => ((deriv_rw2 hr _ (-(5 / 4)) (-(9 / 4)) (by norm_num) (by norm_num)).const_mul _).sub
      ((deriv_rw2 hr _ (-(7 / 6)) (-(13 / 6)) (by norm_num) (by norm_num)).const_mul _)) ?_
  intro r hr
  obtain ⟨h0, h1, h2⟩ := wr_bounds hr
  have a : 0 < wr r ^ (-(13 / 6) : ℝ) := rpow_pos_of_pos (by linarith) _
  have b : wr r ^ (-(13 / 6) : ℝ) ≤ wr r ^ (-(9 / 4) : ℝ) :=
    rpow_le_rpow_of_exponent_ge (by linarith) h2.le (by norm_num)
  have c1 : (1:ℝ) ≤ 2 ^ (1 / 4 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
  have c2 : (2:ℝ) ^ (1 / 3 : ℝ) ≤ 1.26 := by
    have h := rpow_le_rpow (by norm_num) (by norm_num : (2:ℝ) ≤ 1.26 ^ 3) (by norm_num : (0:ℝ) ≤ 1 / 3)
    rwa [← rpow_natCast, ← rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      rpow_one] at h
  have hq : 0 < 0.185 ^ 2 / r ^ 3 := by positivity
  have k1 : 2.25 * 2 ^ (1 / 3 : ℝ) * (7 / 36) * wr r ^ (-(13 / 6) : ℝ)
      ≤ 2.66 * 2 ^ (1 / 4 : ℝ) * (5 / 16) * wr r ^ (-(9 / 4) : ℝ) :=
    mul_le_mul (by linarith) b a.le (by positivity)
  have := mul_nonneg hq.le (sub_nonneg.2 k1)
  refine le_of_le_of_eq (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 0.185) this) ?_
  ring

theorem sr_sq {r : ℝ} (hr : r ∈ Ir) : sr r ^ 2 = 1 - (2 * r - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := hr
  unfold sr; rw [mul_pow, sq_sqrt (by nlinarith)]; ring

theorem sr_gt {r : ℝ} (hr : r ∈ Ir) : 0.92 < sr r := by
  have e := sr_sq hr
  obtain ⟨h1, h2⟩ := hr
  have : 0 ≤ sr r := by unfold sr; positivity
  nlinarith

theorem deriv_sr {r : ℝ} (hr : r ∈ Ir) : HasDerivAt sr (-(2 * (2 * r - 1)) / sr r) r := by
  have hp : 0 < r * (1 - r) := by obtain ⟨h1, h2⟩ := hr; nlinarith
  have := (((hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub 1)).sqrt hp.ne').const_mul 2
  refine this.congr_deriv ?_
  have : 0 < √(r * (1 - r)) := sqrt_pos.2 hp
  unfold sr; simp only [id, Pi.mul_apply]; field_simp; ring

theorem deriv_sr' {r : ℝ} (hr : r ∈ Ir) :
    HasDerivAt (fun r => -(2 * (2 * r - 1)) / sr r) (-4 / sr r ^ 3) r := by
  have h0 : 0 < sr r := by linarith [sr_gt hr]
  have hl : HasDerivAt (fun r : ℝ => -(2 * (2 * r - 1))) (-4) r := by
    refine (((((hasDerivAt_id r).const_mul 2).sub_const 1).const_mul 2).neg).congr_deriv (by norm_num)
  refine (hl.div (deriv_sr hr) h0.ne').congr_deriv ?_
  have e := sr_sq hr
  field_simp
  rw [e]; ring

/-- `s = sin 2q` is concave. -/
theorem sr_concave : ConcaveOn ℝ Ir sr := by
  rw [← neg_convexOn_iff]
  refine convex_of (fun r hr => (deriv_sr hr).neg) (fun r hr => (deriv_sr' hr).neg) fun r hr => ?_
  have h0 : 0 < sr r := by linarith [sr_gt hr]
  have : 0 < 4 / sr r ^ 3 := by positivity
  rw [neg_div, neg_neg]; exact this.le

/-- `2ds` and its two derivatives in `r` -/
theorem deriv_ds {r : ℝ} (hr : r ∈ Ir) : HasDerivAt (fun r => 2 * (2 * r - 1) * sr r)
    (4 * sr r + 2 * (2 * r - 1) * (-(2 * (2 * r - 1)) / sr r)) r := by
  have hl : HasDerivAt (fun r : ℝ => 2 * (2 * r - 1)) 4 r := by
    refine ((((hasDerivAt_id r).const_mul 2).sub_const 1).const_mul 2).congr_deriv (by norm_num)
  exact hl.mul (deriv_sr hr)
theorem deriv_ds' {r : ℝ} (hr : r ∈ Ir) :
    HasDerivAt (fun r => 4 * sr r + 2 * (2 * r - 1) * (-(2 * (2 * r - 1)) / sr r))
      (-4 * (4 * (2 * r - 1) / sr r + 2 * (2 * r - 1) / sr r ^ 3)) r := by
  have hl : HasDerivAt (fun r : ℝ => 2 * (2 * r - 1)) 4 r := by
    refine ((((hasDerivAt_id r).const_mul 2).sub_const 1).const_mul 2).congr_deriv (by norm_num)
  refine (((deriv_sr hr).const_mul 4).add (hl.mul (deriv_sr' hr))).congr_deriv ?_
  have h0 : 0 < sr r := by linarith [sr_gt hr]
  field_simp; ring

/-- `|(2ds)''| = |4d/s + 2d/s³| < 2.71` in `d` -/
theorem ds_bound {r : ℝ} (hr : r ∈ Ir) :
    |4 * (2 * r - 1) / sr r + 2 * (2 * r - 1) / sr r ^ 3| < 2.71 := by
  have h0 := sr_gt hr
  have h0' : 0 < sr r := by linarith
  have hd : |2 * r - 1| ≤ 0.39 := by
    obtain ⟨h1, h2⟩ := hr; rw [abs_le]; constructor <;> linarith
  have i0 : (sr r)⁻¹ < 1.087 := by
    rw [inv_lt_comm₀ h0' (by norm_num)]; refine lt_of_le_of_lt ?_ h0; norm_num
  have i1 : 0 < (sr r)⁻¹ := inv_pos.2 h0'
  have e : 4 * (2 * r - 1) / sr r + 2 * (2 * r - 1) / sr r ^ 3
      = (2 * r - 1) * (4 * (sr r)⁻¹ + 2 * (sr r)⁻¹ ^ 3) := by field_simp
  have i3 : (sr r)⁻¹ ^ 3 ≤ 1.087 ^ 3 := pow_le_pow_left₀ i1.le i0.le 3
  have i4 : 0 < (sr r)⁻¹ ^ 3 := by positivity
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 * (sr r)⁻¹ + 2 * (sr r)⁻¹ ^ 3)]
  calc _ ≤ 0.39 * (4 * 1.087 + 2 * 1.087 ^ 3) :=
        mul_le_mul hd (by linarith) (by positivity) (by norm_num)
    _ < 2.71 := by norm_num

theorem trig06 : 0 < sin (0.06:ℝ) ∧ sin (0.06:ℝ) < 0.06 ∧ 0.99 < cos (0.06:ℝ) ∧ cos (0.06:ℝ) ≤ 1 := by
  refine ⟨sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three]), sin_lt (by norm_num),
    ?_, cos_le_one _⟩
  have := one_sub_sq_div_two_le_cos (x := (0.06:ℝ))
  norm_num at this ⊢; linarith

theorem linear_concave (a b : ℝ) : ConcaveOn ℝ Ir (fun r => a * r + b) :=
  ⟨Ir_convex, fun x _ y _ s t _ _ hst => by
    simp only [smul_eq_mul]
    refine le_of_eq ?_
    linear_combination b * hst⟩
theorem linear_convex (a b : ℝ) : ConvexOn ℝ Ir (fun r => a * r + b) :=
  ⟨Ir_convex, fun x _ y _ s t _ _ hst => by
    simp only [smul_eq_mul]
    refine le_of_eq ?_
    linear_combination -b * hst⟩

theorem smul_cc {f : ℝ → ℝ} (hf : ConcaveOn ℝ Ir f) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ Ir (fun r => c * f r) := hf.smul hc
theorem smul_cv {f : ℝ → ℝ} (hf : ConvexOn ℝ Ir f) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Ir (fun r => c * f r) := hf.smul hc

/-- `sin² z` at `z = φ - .03` is convex -/
theorem sg_convex : ConvexOn ℝ Ir sg := by
  have h := (linear_convex (-cos 0.06) (1 / 2 + cos 0.06 / 2)).add
    (smul_cc sr_concave (by linarith [trig06.1] : 0 ≤ sin 0.06 / 2)).neg
  refine h.congr fun r _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, sg]; ring

theorem deriv_sg {r : ℝ} (hr : r ∈ Ir) : HasDerivAt sg (sg' r) r := by
  have hl : HasDerivAt (fun r : ℝ => 2 * r - 1) 2 r := by
    refine (((hasDerivAt_id r).const_mul 2).sub_const 1).congr_deriv (by norm_num)
  exact ((((hl.mul_const _).add ((deriv_sr hr).mul_const _)).const_sub 1)).div_const 2

theorem sg_anti : AntitoneOn sg Ir := anti_of sg_convex (fun r hr => deriv_sg hr) fun r hr => by
  obtain ⟨t1, t2, t3, -⟩ := trig06
  have h0 := sr_gt hr
  have h0' : 0 < sr r := by linarith
  have : (2 * (2 * r - 1)) / sr r ≤ 1 := by
    rw [div_le_one h0']; linarith [hr.2]
  have h2 := mul_le_mul_of_nonneg_right this t1.le
  have e : sg' r = (2 * (2 * r - 1) / sr r * sin 0.06 - 2 * cos 0.06) / 2 := by unfold sg'; ring
  rw [e]; linarith

theorem sg_nonneg {r : ℝ} (hr : r ∈ Ir) : 0 ≤ sg r := by
  have e := sr_sq hr
  have t := sin_sq_add_cos_sq (0.06:ℝ)
  unfold sg
  nlinarith [sq_nonneg ((2 * r - 1) - cos 0.06), sq_nonneg (sr r - sin 0.06)]

/-- `U_* = k sin² z` at `z = φ - .03`, up to the constant `c`, is convex. -/
theorem Uend_convex : ConvexOn ℝ Ir (fun r => k0 r * sg r) :=
  k0_convex.mul sg_convex (fun _ hr => (k0_pos hr).le) (fun _ hr => sg_nonneg hr)
    (k0_anti.monovaryOn sg_anti)

/-- the tangent of a convex function lies below it -/
theorem tangent_le {f : ℝ → ℝ} {f' m r : ℝ} (hf : ConvexOn ℝ Ir f) (hm : m ∈ Ir) (hr : r ∈ Ir)
    (h : HasDerivAt f f' m) : f m + f' * (r - m) ≤ f r := by
  rcases lt_trichotomy m r with h1 | rfl | h1
  · have := hf.le_slope_of_hasDerivAt hm hr h1 h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith
  · simp
  · have := hf.slope_le_of_hasDerivAt hr hm h1 h
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith

/-- `V_*` at `z = .45` is concave. -/
theorem V45_concave : ConcaveOn ℝ Ir V45 := by
  have c0 : 0 ≤ cos (0.9:ℝ) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have s0 : 0 ≤ sin (0.9:ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three])
  have hW : ConvexOn ℝ Ir (fun r => (1 - (-(2 * r - 1) * cos 0.9 + sr r * sin 0.9)) / 2) := by
    have h := (linear_convex (cos 0.9) (1 / 2 - cos 0.9 / 2)).add
      (smul_cc sr_concave (by linarith : 0 ≤ sin 0.9 / 2)).neg
    refine h.congr fun r _ => ?_
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hW0 : ∀ ⦃r⦄, r ∈ Ir → 0 ≤ (1 - (-(2 * r - 1) * cos 0.9 + sr r * sin 0.9)) / 2 := by
    intro r hr
    have e := sr_sq hr
    have t := sin_sq_add_cos_sq (0.9:ℝ)
    nlinarith [sq_nonneg ((2 * r - 1) + cos 0.9), sq_nonneg (sr r - sin 0.9)]
  have h := (((linear_concave (2 * 1.178 * sin 0.9) (0.65 * sin 0.9 - 1.178 * sin 0.9)).add
    (smul_cc sr_concave (by positivity : 0 ≤ 1.178 * cos 0.9))).add
    (smul_cv (hW.pow hW0 2) (by norm_num : (0:ℝ) ≤ 5.56)).neg).add B_convex.neg
  refine h.congr fun r _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, V45]; ring

theorem deriv_quad (r : ℝ) :
    HasDerivAt (fun r : ℝ => (1 - 2 * (2 * r - 1) ^ 2)) (-(8 * (2 * r - 1))) r := by
  have hl : HasDerivAt (fun r : ℝ => 2 * r - 1) 2 r := by
    refine (((hasDerivAt_id r).const_mul 2).sub_const 1).congr_deriv (by norm_num)
  refine (((hl.pow 2).const_mul 2).const_sub 1).congr_deriv ?_
  norm_num; ring
theorem deriv_quad' (r : ℝ) : HasDerivAt (fun r : ℝ => -(8 * (2 * r - 1))) (-16) r := by
  refine ((((hasDerivAt_id r).const_mul 2).sub_const 1).const_mul 8).neg.congr_deriv (by norm_num)

/-- `V_*'' ≤ 13` at `z = φ - .03`, stated as concavity of `V_* - 13 r²/2`. -/
theorem Vend_concave : ConcaveOn ℝ Ir (fun r => Vend r - 13 / 2 * r ^ 2) := by
  obtain ⟨t1, t2, t3, t4⟩ := trig06
  have h1 : ConcaveOn ℝ Ir (fun r => 1.178 * (2 * (2 * r - 1) * sr r * cos 0.06
      + (1 - 2 * (2 * r - 1) ^ 2) * sin 0.06) - 13 / 2 * r ^ 2) := by
    rw [← neg_convexOn_iff]
    have hs : ∀ r : ℝ, HasDerivAt (fun r : ℝ => 13 / 2 * r ^ 2) (13 * r) r := fun r => by
      refine ((hasDerivAt_pow 2 r).const_mul (13 / 2)).congr_deriv ?_
      norm_num; ring
    have hs' : ∀ r : ℝ, HasDerivAt (fun r : ℝ => 13 * r) 13 r := fun r => by
      simpa using (hasDerivAt_id r).const_mul 13
    refine convex_of
      (fun r hr => ((((deriv_ds hr).mul_const _).add ((deriv_quad r).mul_const _)).const_mul 1.178
        |>.sub (hs r)).neg)
      (fun r hr => ((((deriv_ds' hr).mul_const _).add ((deriv_quad' r).mul_const _)).const_mul 1.178
        |>.sub (hs' r)).neg) fun r hr => ?_
    have b := (abs_lt.1 (ds_bound hr)).1
    generalize 4 * (2 * r - 1) / sr r + 2 * (2 * r - 1) / sr r ^ 3 = P at b ⊢
    nlinarith
  have hW : ConvexOn ℝ Ir (fun r => (1 - ((1 - 2 * (2 * r - 1) ^ 2) * cos 0.06
      - 2 * (2 * r - 1) * sr r * sin 0.06)) / 2) := by
    refine convex_of
      (fun r hr => (((((deriv_quad r).mul_const _).sub ((deriv_ds hr).mul_const _)).const_sub 1)).div_const 2)
      (fun r hr => ((((deriv_quad' r).mul_const _).sub ((deriv_ds' hr).mul_const _)).neg).div_const 2)
      fun r hr => ?_
    have b := (abs_lt.1 (ds_bound hr)).2
    generalize 4 * (2 * r - 1) / sr r + 2 * (2 * r - 1) / sr r ^ 3 = P at b ⊢
    nlinarith
  have hW0 : ∀ ⦃r⦄, r ∈ Ir → 0 ≤ (1 - ((1 - 2 * (2 * r - 1) ^ 2) * cos 0.06
      - 2 * (2 * r - 1) * sr r * sin 0.06)) / 2 := by
    intro r hr
    have e := sr_sq hr
    have t := sin_sq_add_cos_sq (0.06:ℝ)
    have e2 : (1 - 2 * (2 * r - 1) ^ 2) ^ 2 + (2 * (2 * r - 1) * sr r) ^ 2 = 1 := by
      rw [mul_pow, e]; ring
    nlinarith [sq_nonneg ((1 - 2 * (2 * r - 1) ^ 2) - cos 0.06),
      sq_nonneg (2 * (2 * r - 1) * sr r + sin 0.06)]
  have h := ((((linear_concave (-(2 * 0.65 * sin 0.06)) (0.65 * sin 0.06)).add
    (smul_cc sr_concave (by positivity : 0 ≤ 0.65 * cos 0.06))).add h1).add
    (smul_cv (hW.pow hW0 2) (by norm_num : (0:ℝ) ≤ 5.56)).neg).add B_convex.neg
  refine h.congr fun r _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, Vend]; ring

end KeplerHand.HexHHM
