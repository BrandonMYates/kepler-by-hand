module

public import KeplerHand.Ch7B.Table
public import KeplerHand.Ch7B.Reduce
public import KeplerHand.Ch2B.Gain

/-! Chapter 7, Section 3, "The remaining branch".

* `ranges`: `h < .834`, `-.4 ≤ θ ≤ .78`; `insQ_le`: `π/2 - φ ≤ q < 1.135`.
* `lam_lt`: `0 < λ < 2.22`; `lam_b`, `lam_a`: its derivatives are below `.04`, `.25`.
* `Yh_lt`: `|Y_h| < 2`; `Y1_le_zero`: `Y_h'(r) ≤ (2/h)^{1/3}`.
* `move`: the cost of moving `X` to `.5`, from (I3).
* `remaining`: the lifts can be dropped, and the rest is `V(h, θ)`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-! ### Ranges -/

theorem ang_lt {x y k : ℝ} (hx : |x| ≤ π / 2) (y0 : 0 ≤ y) (h : cos y ^ 2 < k) (k1 : k ≤ cos x ^ 2) :
    |x| < y := by
  by_contra hn
  push Not at hn
  have c := cos_le_cos_of_nonneg_of_le_pi y0 (by linarith [pi_pos]) hn
  rw [cos_abs] at c
  have c0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hx).1], (abs_le.1 hx).2⟩
  nlinarith

theorem ranges {h θ φ r : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (C : IsComp θ φ r)
    (t1 : circT h θ < 0.39) (X1 : circT h φ ≤ 0.63) (Y1 : circT h r ≤ 0.63) :
    h ^ 2 < 0.695 ∧ h ≤ 0.834 ∧ -0.4 ≤ θ ∧ θ ≤ 0.78 := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have p1 : 1 - h ^ 2 ≤ 0.6031 := by nlinarith
  have hs : h ^ 2 < 0.695 := by
    have : 0 ≤ (1 - h ^ 2) * sin θ ^ 2 := by positivity
    rw [circT_eq, circS] at t1; linarith
  have low {x c : ℝ} (hx : circT h x ≤ c) : (1 - c) / 1.2062 ≤ cos x ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]
    unfold circT at hx
    nlinarith [mul_nonneg (sub_nonneg.2 p1) (sq_nonneg (cos x))]
  have a1 := ang_lt (y := 0.78) (k := (1 - 0.39) / 1.2062) C.1.le (by norm_num) (by num_bound) (low t1.le)
  have a2 := ang_lt (y := 0.985) (k := (1 - 0.63) / 1.2062) C.2.1.le (by norm_num) (by num_bound) (low X1)
  have a3 := ang_lt (y := 0.985) (k := (1 - 0.63) / 1.2062) C.2.2.1.le (by norm_num) (by num_bound) (low Y1)
  refine ⟨hs, by nlinarith, ?_, (le_abs_self _).trans a1.le⟩
  have := C.2.2.2
  have := (le_abs_self _).trans a2.le
  have := (le_abs_self _).trans a3.le
  have : 3.14 < π := pi_gt_d2
  norm_num at *; linarith

theorem insQ_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < insQ h := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  exact arcsin_pos.2 (by positivity)

theorem insQ_le {h : ℝ} (hs : h ^ 2 < 0.695) : insQ h ≤ 1.135 := by
  refine (arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_gt_d2]⟩).2 ?_
  have a : √0.305 ≤ √(1 - h ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have b : 0.5 / √(1 - h ^ 2) ≤ 0.5 / √0.305 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) a
  exact b.trans (by num_bound)

theorem sin_insQ {h : ℝ} (hs : h ^ 2 < 0.695) : sin (insQ h) = 0.5 / √(1 - h ^ 2) := by
  have p : 0.5 ≤ √(1 - h ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have p0 : 0 < √(1 - h ^ 2) := by linarith
  refine sin_arcsin (le_trans (by norm_num) (div_nonneg (by norm_num) p0.le)) ?_
  rwa [div_le_one p0]

/-- the planar complement of the dot `.5` -/
theorem circT_half {h : ℝ} (hs : h ^ 2 < 0.695) : circT h (π / 2 - insQ h) = 0.5 := by
  unfold circT
  have : 0 < 1 - h ^ 2 := by linarith
  rw [cos_pi_div_two_sub, sin_insQ hs, div_pow, Real.sq_sqrt this.le]
  field_simp; norm_num

theorem circB_half {h : ℝ} (hs : h ^ 2 < 0.695) :
    circB h (π / 2 - insQ h) = arctan (√(3 - 4 * h ^ 2) / h) := by
  have p : 0 < 1 - h ^ 2 := by linarith
  have p' := Real.sqrt_pos.2 p
  unfold circB
  congr 2
  rw [tan_pi_div_two_sub, insQ, tan_arcsin, inv_div, div_pow, Real.sq_sqrt p.le,
    show 1 - 0.5 ^ 2 / (1 - h ^ 2) = (3 - 4 * h ^ 2) / 4 / (1 - h ^ 2) by field_simp; ring,
    Real.sqrt_div (by linarith), Real.sqrt_div (by linarith),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  field_simp; ring

/-! ### `λ` -/

theorem le_cbrt3 {x r : ℝ} (hr : 0 ≤ r) (h : r ^ 3 ≤ x) : r ≤ x ^ (1/3 : ℝ) := by
  calc r = (r ^ 3) ^ (1/3 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hr]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) h (by norm_num)

theorem lam_lt {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s : a + b ≤ 0.26) :
    0 < lamFL a b ∧ lamFL a b < 2.22 := by
  have q : 0 < (1 + (a + b) / 2) ^ (1 / 3 : ℝ) := by positivity
  refine ⟨div_pos (by linarith) q, ?_⟩
  have c : 1 + 0.3196 * ((a + b) / 2) ≤ (1 + (a + b) / 2) ^ (1 / 3 : ℝ) := by
    refine le_cbrt3 (by linarith) ?_
    set u := (a + b) / 2 with hu
    have u0 : 0 ≤ u := by positivity
    have u1 : u ≤ 0.13 := by rw [hu]; linarith
    nlinarith [mul_nonneg u0 (sub_nonneg.2 u1), mul_nonneg (mul_nonneg u0 u0) (sub_nonneg.2 u1)]
  unfold lamFL
  rw [div_lt_iff₀ q]
  linarith

/-- the derivative of `λ` along either lift -/
theorem lam_deriv {f g : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g (1 / 2) x)
    (g0 : 0 < 1 + g x) :
    HasDerivAt (fun x => f x / (1 + g x) ^ (1 / 3 : ℝ))
      ((f' - f x / (6 * (1 + g x))) / (1 + g x) ^ (1 / 3 : ℝ)) x := by
  have a := (hg.const_add 1).rpow_const (p := 1 / 3) (Or.inl g0.ne')
  have q : 0 < (1 + g x) ^ (1 / 3 : ℝ) := by positivity
  refine (hf.div a q.ne').congr_deriv ?_
  rw [rpow_sub_one g0.ne']
  field_simp
  ring

theorem slope {D k y : ℝ} (y1 : 1 ≤ y) (h : |D| ≤ k) : |D / y| ≤ k := by
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < y)]
  exact (div_le_self (abs_nonneg _) y1).trans h

theorem lam_b {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s : a + b ≤ 0.26) :
    |lamFL a b - lamFL a 0| ≤ 0.04 * b := by
  have := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun b => lamFL a b)
    (C := 0.04) (x := 0) (y := b)
    (f' := fun x => (0.36 - (2.218 + 0.14 * a + 0.36 * x) / (6 * (1 + (a + x) / 2))) /
      (1 + (a + x) / 2) ^ (1 / 3 : ℝ))
    (fun x hx => (lam_deriv (f := fun x => 2.218 + 0.14 * a + 0.36 * x) (g := fun x => (a + x) / 2)
      (((hasDerivAt_id x).const_mul 0.36).const_add (2.218 + 0.14 * a) |>.congr_deriv (by ring))
      (((hasDerivAt_id x).const_add a).div_const 2)
      (by have := hx.1; positivity)).hasDerivWithinAt)
    (fun x hx => by
      have x0 := hx.1
      have x1 := hx.2
      have d : 0 < 6 * (1 + (a + x) / 2) := by positivity
      refine slope (one_le_rpow (by linarith) (by norm_num)) (abs_le.2 ⟨?_, ?_⟩)
      · have : (2.218 + 0.14 * a + 0.36 * x) / (6 * (1 + (a + x) / 2)) ≤ 0.4 := by
          rw [div_le_iff₀ d]; linarith
        linarith
      · have : 0.32 ≤ (2.218 + 0.14 * a + 0.36 * x) / (6 * (1 + (a + x) / 2)) := by
          rw [le_div_iff₀ d]; linarith
        linarith) ⟨le_rfl, b0⟩ ⟨b0, le_rfl⟩
  simpa [abs_of_nonneg b0] using this

theorem lam_a {a : ℝ} (a0 : 0 ≤ a) (_ : a ≤ 0.26) : |lamFL a 0 - 2.218| ≤ 0.25 * a := by
  have := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun a => lamFL a 0)
    (C := 0.25) (x := 0) (y := a)
    (f' := fun x => (0.14 - (2.218 + 0.14 * x + 0.36 * 0) / (6 * (1 + (x + 0) / 2))) /
      (1 + (x + 0) / 2) ^ (1 / 3 : ℝ))
    (fun x hx => (lam_deriv (f := fun x => 2.218 + 0.14 * x + 0.36 * 0) (g := fun x => (x + 0) / 2)
      ((((hasDerivAt_id x).const_mul 0.14).const_add 2.218).add_const (0.36 * 0) |>.congr_deriv (by ring))
      (((hasDerivAt_id x).add_const 0).div_const 2)
      (by have := hx.1; positivity)).hasDerivWithinAt)
    (fun x hx => by
      have x0 := hx.1
      have x1 := hx.2
      have d : 0 < 6 * (1 + (x + 0) / 2) := by positivity
      refine slope (one_le_rpow (by linarith) (by norm_num)) (abs_le.2 ⟨?_, ?_⟩)
      · have : (2.218 + 0.14 * x + 0.36 * 0) / (6 * (1 + (x + 0) / 2)) ≤ 0.39 := by
          rw [div_le_iff₀ d]; linarith
        linarith
      · have : 0 ≤ (2.218 + 0.14 * x + 0.36 * 0) / (6 * (1 + (x + 0) / 2)) := by positivity
        linarith) ⟨le_rfl, a0⟩ ⟨a0, le_rfl⟩
  have e : lamFL 0 0 = 2.218 := by unfold lamFL; norm_num
  simp only [e] at this
  simpa [abs_of_nonneg a0] using this

/-! ### `Y_h` -/

theorem Yh_lt {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) : |Yh h x| < 2 := by
  have S := circS_pos h0 h1 x
  have S1 : (2 * circS h x) ^ (1 / 3 : ℝ) ≤ 1.26 :=
    (rpow_le_rpow (by positivity) (by linarith [circS_le_one h0 h1 x]) (by norm_num)).trans
      (by num_bound : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.26)
  have b : |circB h x| ≤ 1.58 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> unfold circB
    · linarith [neg_pi_div_two_lt_arctan (tan x / h), pi_lt_d2]
    · linarith [arctan_lt_pi_div_two (tan x / h), pi_lt_d2]
  unfold Yh
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 1.26 * 1.58 := mul_le_mul S1 b (abs_nonneg _) (by norm_num)
    _ < 2 := by norm_num

/-- "By concavity on positive angles and odd symmetry" -/
theorem Y1_le_zero {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2) :
    Y1 (1 / 3) h x ≤ (2 / h) ^ (1 / 3 : ℝ) := by
  have h0 : 0 < h := by linarith
  have even : Y1 (1 / 3) h x = Y1 (1 / 3) h |x| := by
    rcases abs_choice x with e | e <;> rw [e]
    unfold Y1; rw [circS_neg, circB_neg, show 2 * -x = -(2 * x) by ring, sin_neg]; ring
  have z : Y1 (1 / 3) h 0 = (2 / h) ^ (1 / 3 : ℝ) := by
    have e : circS h 0 = h ^ 2 := by unfold circS; simp
    unfold Y1; rw [e, mul_zero, sin_zero, mul_zero, mul_zero, zero_mul, zero_add]
    rw [show 2 * h ^ 2 = 2 / h * h ^ 3 by field_simp, mul_rpow (by positivity) (by positivity),
      ← rpow_natCast h 3, ← rpow_mul h0.le]
    norm_num; field_simp
  rw [even, ← z]
  refine Ch2B.mono_dn' (f := Y1 (1 / 3) h) (abs_nonneg x) (fun s hs => ?_)
  have s1 : s < π / 2 := hs.2.trans_lt hx
  exact ⟨_, hasDerivAt_Y1 h0 h1 (cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], s1⟩) _,
    neg_nonpos.2 (curvJ_third_nonneg hh h1 hs.1 s1)⟩

/-! ### Moving `X` to `.5` -/

theorem circT_mono {h x y : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ π / 2) :
    circT h x ≤ circT h y := by
  have p : 0 < 1 - h ^ 2 := by nlinarith
  have a := cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_pos]) xy
  have b := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], y1⟩
  have : cos y ^ 2 ≤ cos x ^ 2 := by gcongr
  unfold circT; nlinarith

theorem hasDerivAt_circT (h x : ℝ) :
    HasDerivAt (circT h) (2 * ((1 - h ^ 2) * sin (2 * x))) x := by
  have e : circT h = fun x => 2 * circS h x - 1 := funext (circT_eq h)
  rw [e]; exact ((hasDerivAt_circS h x).const_mul 2).sub_const 1

/-- the derivative of the angular terms along the side, with (I3): here `m` is
`.925 - .46 (𝒜 - β(φ))` at the starting angle, and `X` costs at most `2 m (X - .5)` -/
theorem move {h θ φ : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hs : h ^ 2 < 0.695) (hu : h ≤ 0.834)
    (t0 : -0.4 ≤ θ) (φ0 : 0 < φ) (φ1 : φ < π / 2) (r1 : -(π / 2) < π / 2 - φ - θ)
    (X0 : 0.5 ≤ circT h φ) (X1 : circT h φ ≤ 0.63) :
    2.46 * circB h (π / 2 - insQ h) + 2.218 * Yh h (insQ h - θ) ≤
      2.46 * circB h φ + 2.218 * Yh h (π / 2 - φ - θ)
        + 2 * (0.925 - 0.46 * (Astar - circB h φ)) * (circT h φ - 0.5) := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have q0 := insQ_pos h0 h1
  have q1 := insQ_le hs
  have pi1 : 3.14 < π := pi_gt_d2
  norm_num at q1 pi1
  set m := 0.925 - 0.46 * (Astar - circB h φ) with hm
  have s0 : 0 < π / 2 - insQ h := by linarith
  have le : π / 2 - insQ h ≤ φ := by
    by_contra hn
    push Not at hn
    have p : 0 < 1 - h ^ 2 := p0
    have a := cos_lt_cos_of_nonneg_of_le_pi_div_two φ0.le (by linarith) hn
    have b : 0 ≤ cos (π / 2 - insQ h) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have e := circT_half hs
    have : cos (π / 2 - insQ h) ^ 2 < cos φ ^ 2 := by gcongr
    unfold circT at e X0; nlinarith
  have := Ch2B.mono_up' (f := fun s => 2.46 * circB h s + 2.218 * Yh h (π / 2 - s - θ)
      + 2 * m * circT h s) le (fun s hs' => by
    have sp : 0 < s := s0.trans_le hs'.1
    have s1 : s < π / 2 := hs'.2.trans_lt φ1
    have c : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith, s1⟩
    have ρ : |π / 2 - s - θ| < π / 2 := abs_lt.2 ⟨by linarith [hs'.2], by norm_num at t0; linarith [hs'.1]⟩
    have dY := (hasDerivAt_Y h0 h1 (cos_pos_of_abs ρ) (1/3)).comp s
      (((hasDerivAt_id s).const_sub (π / 2)).sub_const θ)
    refine ⟨_, (((hasDerivAt_circB h0 h1 c).const_mul 2.46).add (dY.const_mul 2.218)).add
      ((hasDerivAt_circT h s).const_mul (2 * m)), ?_⟩
    -- the dot on the way
    have x0 : 0.5 ≤ circT h s := by
      rw [← circT_half hs]; exact circT_mono h0 h1 s0.le hs'.1 s1.le
    have x1 : circT h s ≤ 0.63 := (circT_mono h0 h1 sp.le hs'.2 φ1.le).trans X1
    have I := I3 hh hu x0 x1
    have mono : circB h s ≤ circB h φ := by
      refine arctan_strictMono.monotone (div_le_div_of_nonneg_right ?_ h0.le)
      rcases hs'.2.eq_or_lt with e | e
      · rw [e]
      · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) φ1 e).le
    unfold cost at I
    rw [← circB_eq_bang h0 h1 sp.le s1] at I
    have S := circS_pos h0 h1 s
    have s2 : 0 < sin (2 * s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have rt : √((1 - circT h s) * (1 + circT h s - 2 * h ^ 2)) = (1 - h ^ 2) * sin (2 * s) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), sin_two_mul]
      have := sin_sq_add_cos_sq s
      rw [show 1 + circT h s - 2 * h ^ 2 = 2 * (1 - h ^ 2) * sin s ^ 2 by
        rw [circT_eq, circS]; ring, circT]
      ring
    rw [rt, show 1 + circT h s = 2 * circS h s by rw [circT_eq]; ring] at I
    have I' : (2.22 * (2 / h) ^ (1 / 3 : ℝ) - 4.92 * h / (2 * circS h s)) /
        (4 * ((1 - h ^ 2) * sin (2 * s))) ≤ m := by rw [hm]; linarith
    rw [div_le_iff₀ (by positivity)] at I'
    have y := Y1_le_zero hh h1 ρ
    have e : 4.92 * h / (2 * circS h s) = 2.46 * (h / circS h s) := by field_simp; ring
    have : 0 < (2 / h) ^ (1 / 3 : ℝ) := by positivity
    rw [e] at I'
    linarith)
  rw [circT_half hs, show π / 2 - (π / 2 - insQ h) - θ = insQ h - θ by ring] at this
  linarith

/-! ### The branch -/

/-- "Hence decreasing the lifts to zero can only decrease the expression, as claimed." -/
theorem remaining (V : ScalarPos) {a b c h θ φ r : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (s : a + b + c ≤ 0.26) (hh : 0.63 ≤ h) (h1 : h < 1) (C : IsComp θ φ r)
    (t1 : circT h θ < 0.39) (φ0 : 0 < φ) (X0 : 0.5 ≤ circT h φ) (X1 : circT h φ ≤ 0.63)
    (X2 : circT h φ - 0.5 ≤ (a + c) / 2) (Y1 : circT h r ≤ 0.63) :
    0 < (2.46 + 0.46 * c) * circB h φ + lamFL a b * Yh h r + 1.79 * Yh h θ
      - 0.78 * (0.5 - circT h θ) - (3.46 + 0.46 * (b + c)) * Astar + 2.50 * a + 0.925 * (b + c) := by
  have h0 : 0 < h := by linarith
  obtain ⟨hs, hu, t0, t2⟩ := ranges hh h1 C t1 X1 Y1
  have er : r = π / 2 - φ - θ := by linarith [C.2.2.2]
  have v := V h θ hh hu t0 t2
  have mv := move hh h1 hs hu t0 φ0 (abs_lt.1 C.2.1).2 (by rw [← er]; exact (abs_lt.1 C.2.2.1).1) X0 X1
  rw [← er] at mv
  unfold insV at v
  rw [← circB_half hs] at v
  have et : circT h θ = 2 * h ^ 2 + 2 * (1 - h ^ 2) * sin θ ^ 2 - 1 := by
    rw [circT_eq, circS]; ring
  have y := (Yh_lt h0 h1 r).le
  have l1 := lam_b a0 b0 (by linarith)
  have l2 := lam_a a0 (by linarith)
  have L : -(2 * (0.04 * b + 0.25 * a)) ≤ (lamFL a b - 2.218) * Yh h r := by
    have : |(lamFL a b - 2.218) * Yh h r| ≤ (0.04 * b + 0.25 * a) * 2 := by
      rw [abs_mul]
      refine mul_le_mul ?_ y (abs_nonneg _) (by positivity)
      calc _ = |(lamFL a b - lamFL a 0) + (lamFL a 0 - 2.218)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add l1 l2)
    linarith [(abs_le.1 this).1]
  have A1 := Astar_lt
  have A2 := Astar_gt
  have β1 : circB h φ ≤ 1.58 := by
    have := (arctan_lt_pi_div_two (tan φ / h)).le
    unfold circB; linarith [pi_lt_d2]
  have β0 : 0 ≤ circB h φ := arctan_nonneg.2
    (div_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two φ0.le (abs_lt.1 C.2.1).2.le) h0.le)
  set m := 0.925 - 0.46 * (Astar - circB h φ) with hm
  have m0 : 0 ≤ m := by rw [hm]; norm_num at *; linarith
  have m1 : m ≤ 1.2 := by rw [hm]; norm_num at *; linarith
  have k := mul_le_mul_of_nonneg_left X2 (show 0 ≤ 2 * m by linarith)
  have k1 := mul_le_mul_of_nonneg_right m1 a0
  have k2 := mul_le_mul_of_nonneg_left (show Astar ≤ 1.24 by norm_num at *; linarith) b0
  have e : c * m = 0.925 * c - 0.46 * c * Astar + 0.46 * c * circB h φ := by rw [hm]; ring
  norm_num at *
  linarith

end KeplerHand.Ch7B
