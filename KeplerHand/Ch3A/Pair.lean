module

public import KeplerHand.Ch3A.S7a
public import KeplerHand.Ch3A.Points
public import KeplerHand.CircleCurv
public import KeplerHand.Circle

/-! Chapter 3, "Why we can impose two contacts": concavity of the edge terms at fixed height,
two at a time. -/

@[expose] public section

open Real Filter Topology
namespace KeplerHand.Supported

/-! ### The angles -/

/-- `C = 1 - .37/p`, the cosine cap: every angle has `cos 2x ≥ -C`. -/
noncomputable def capC (h : ℝ) : ℝ := 1 - 0.37 / (1 - h ^ 2)

lemma pp {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) : 0 < 1 - h ^ 2 ∧ 1 - h ^ 2 ≤ 0.6031 := by
  constructor <;> nlinarith

lemma capC_le {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) : capC h ≤ 0.3866 := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  unfold capC
  have : 0.6134 ≤ 0.37 / (1 - h ^ 2) := by rw [le_div_iff₀ p0]; linarith
  linarith

lemma capC_mul {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) :
    (1 - h ^ 2) * (1 - capC h) = 0.37 := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  unfold capC; field_simp; ring

lemma cap {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (ht : circT h x ≤ 0.63) :
    -capC h ≤ cos (2 * x) := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  have e := capC_mul h63 h1
  unfold circT at ht
  rw [cos_two_mul]
  by_contra H
  push Not at H
  nlinarith [mul_lt_mul_of_pos_left H p0]

lemma sin_sq_le {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (ht : circT h x ≤ 0.63) :
    sin x ^ 2 ≤ 0.70 := by
  have := cap h63 h1 ht
  have := capC_le h63 h1
  rw [cos_two_mul] at *
  nlinarith [sin_sq_add_cos_sq x]

/-- A nonpositive angle `-s` and its partner `y`. -/
lemma neg_partner {h s y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) :
    0 ≤ capC h ∧ sin s ≤ capC h ∧ s < 0.398 ∧ 0.586 + s < y ∧ 0.586 + s < w ∧
      0 < sin (2 * y) ∧ 1 - capC h ^ 2 ≤ sin (2 * y) ^ 2 ∧ 0 ≤ sin s := by
  obtain ⟨a1, a2, a3, a4⟩ := hc
  rw [abs_lt] at a1 a2 a3
  have cy := cap h63 h1 ty
  have cw := cap h63 h1 tw
  have Cl := capC_le h63 h1
  have y0 : 0 < y := by linarith
  have w0 : 0 < w := by linarith
  have C1 : -1 ≤ -capC h := by linarith
  have ss : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith)
  set P := arccos (-capC h) with hP
  have Pp : P ≤ π := arccos_le_pi _
  have yP : 2 * y ≤ P := by
    rw [← arccos_cos (x := 2 * y) (by linarith) (by linarith)]; exact arccos_le_arccos cy
  have wP : 2 * w ≤ P := by
    rw [← arccos_cos (x := 2 * w) (by linarith) (by linarith)]; exact arccos_le_arccos cw
  have C1' : -capC h ≤ 1 := cy.trans (cos_le_one _)
  have cP : cos P = -capC h := cos_arccos C1 C1'
  have sC : sin s ≤ capC h := by
    have : sin s ≤ sin (P - π / 2) := sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by linarith) (by linarith)
    rwa [sin_sub_pi_div_two, cP, neg_neg] at this
  have P2 : P < 1.968 := by
    rw [← arccos_cos (x := 1.968) (by norm_num) (by linarith [pi_gt_three])]
    apply arccos_lt_arccos (neg_one_le_cos _) _ C1'
    have : cos 1.968 < -0.3866 := by num_bound
    linarith
  have pg : (3.1415 : ℝ) < π := pi_gt_d4
  have cyu : cos (2 * y) ≤ capC h := by
    have : cos (2 * y) ≤ cos (π - P) := cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith) (by linarith)
    rwa [cos_pi_sub, cP, neg_neg] at this
  refine ⟨ss.trans sC, sC, ?_, by linarith, by linarith,
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_, ss⟩
  · by_contra H
    push Not at H
    have : sin 0.398 ≤ sin s := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) H
    have : (0.3866 : ℝ) < sin 0.398 := by num_bound
    linarith
  · nlinarith [sin_sq_add_cos_sq (2 * y), ss.trans sC]

lemma sin2s_le {C s : ℝ} (ss : 0 ≤ sin s) (sC : sin s ≤ C) (C1 : C ≤ 0.3866) :
    sin (2 * s) ^ 2 ≤ 4 * C ^ 2 * (1 - C ^ 2) := by
  have e : sin (2 * s) ^ 2 = 4 * sin s ^ 2 * (1 - sin s ^ 2) := by
    rw [sin_two_mul, ← cos_sq']; ring
  rw [e]
  have a : sin s ^ 2 ≤ C ^ 2 := by nlinarith
  have b : C ^ 2 ≤ 0.15 := by nlinarith
  nlinarith

/-- A nonpositive angle has a small dot. -/
lemma neg_dot {h x y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hc : IsComp x y w) (x0 : x ≤ 0)
    (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) : circT h x ≤ 0.26 := by
  have e := circT_id (h := h) hc
  have cy := cos_pos_of_abs hc.2.1
  have cw := cos_pos_of_abs hc.2.2.1
  have sx : sin x ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le x0
    (by have := (abs_lt.1 hc.1).1; linarith [pi_pos])
  obtain ⟨p0, _⟩ := pp h63 h1
  have : 4 * (1 - h ^ 2) * sin x * cos y * cos w ≤ 0 := by
    have : 0 ≤ (1 - h ^ 2) * cos y * cos w * (-sin x) := by
      have : 0 ≤ -sin x := by linarith
      positivity
    linarith
  linarith

/-! ### Curvature of one term on either branch -/

/-- `K - [K₀ - λ(1+t)^m]₊` -/
noncomputable def Fb (K K₀ lam m t : ℝ) : ℝ := K - max (K₀ - lam * (1 + t) ^ m) 0

lemma continuous_Fb {K K₀ lam m : ℝ} (hm : 0 ≤ m) : Continuous (Fb K K₀ lam m) := by
  unfold Fb
  have : Continuous fun t : ℝ => (1 + t) ^ m :=
    (Real.continuous_rpow_const hm).comp (by fun_prop)
  fun_prop

lemma curvJ0 (h x : ℝ) : curvJ 0 h x = h * ((1 - h ^ 2) * sin (2 * x)) / circS h x ^ 2 := by
  unfold curvJ; simp; ring

lemma term_pos {K K₀ lam m e c h x g : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x)
    (x1 : x < π / 2) (g1 : g ≤ lam * curvJ m h x + (K - K₀) * curvJ 0 h x)
    (g2 : g ≤ K * curvJ 0 h x) :
    ∃ κ, CurvGe (edgeTerm (Fb K K₀ lam m) (fun t => e * (c - t)) h) x κ ∧
      g + 4 * e * (1 - h ^ 2) * cos (2 * x) ≤ κ := by
  have h0 : 0 < h := by linarith
  have ax : |x| < π / 2 := by rw [abs_lt]; constructor <;> linarith
  have ev : ∀ᶠ y in 𝓝 x, 0 ≤ circB h y := by
    filter_upwards [Ioo_mem_nhds x0 x1] with y hy
    unfold circB
    exact arctan_nonneg.2 (div_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two hy.1.le hy.2.le) h0.le)
  by_cases H : lam * (1 + circT h x) ^ m ≤ K₀
  · refine ⟨_, branchCurv _ _ h x lam (K - K₀) m e (e * c) h0 h1 ax ?_ ?_, by linarith⟩
    · unfold edgeTerm Fb; rw [max_eq_left (by linarith)]; ring
    · filter_upwards [ev] with y hy
      unfold edgeTerm Fb
      have := le_max_left (K₀ - lam * (1 + circT h y) ^ m) 0
      nlinarith
  · push Not at H
    refine ⟨_, branchCurv _ _ h x 0 K 0 e (e * c) h0 h1 ax ?_ ?_, by linarith⟩
    · unfold edgeTerm Fb; rw [max_eq_right (by linarith)]; ring
    · filter_upwards [ev] with y hy
      unfold edgeTerm Fb
      have := le_max_right (K₀ - lam * (1 + circT h y) ^ m) 0
      nlinarith

lemma term_neg {K K₀ lam m e c h x : ℝ} (hm : 0 ≤ m) (h63 : 0.63 ≤ h) (h1 : h < 1)
    (ax : |x| < π / 2) (H : lam * (1 + circT h x) ^ m < K₀) :
    ∃ κ, CurvGe (edgeTerm (Fb K K₀ lam m) (fun t => e * (c - t)) h) x κ ∧
      lam * curvJ m h x + (K - K₀) * curvJ 0 h x + 4 * e * (1 - h ^ 2) * cos (2 * x) ≤ κ := by
  have h0 : 0 < h := by linarith
  refine ⟨_, branchCurv _ _ h x lam (K - K₀) m e (e * c) h0 h1 ax ?_ ?_, le_rfl⟩
  · unfold edgeTerm Fb; rw [max_eq_left (by linarith)]; ring
  · have ct : Continuous fun y => lam * (1 + circT h y) ^ m := by
      have : Continuous fun t : ℝ => (1 + t) ^ m :=
        (Real.continuous_rpow_const hm).comp (by fun_prop)
      exact continuous_const.mul (this.comp (continuous_circT h))
    filter_upwards [ct.continuousAt.eventually_lt continuousAt_const H] with y hy
    unfold edgeTerm Fb
    rw [max_eq_left (by linarith)]
    apply le_of_eq; ring

/-! ### The rows of (S7a) -/

lemma Rq_pos {h : ℝ} (h0 : 0 < h) : 0 < Rq h := by unfold Rq; positivity

lemma Rq_sq {h : ℝ} (h0 : 0 < h) : Rq h ^ 2 = √2 / (16 * h ^ 5) := by
  unfold Rq
  rw [div_pow, mul_pow, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast (h ^ _),
    ← rpow_mul h0.le, sqrt_eq_rpow]
  norm_num

lemma Rq_ge {h r H : ℝ} (h0 : 0 < h) (hH : h ≤ H) (r0 : 0 ≤ r)
    (e : r ^ 2 ≤ √2 / (16 * H ^ 5)) : r ≤ Rq h := by
  refine abs_le_of_sq_le_sq' ?_ (Rq_pos h0).le |>.2
  rw [Rq_sq h0]
  refine e.trans ?_
  gcongr

lemma Rq_le {h : ℝ} (h63 : 0.63 ≤ h) : Rq h ≤ 0.944 := by
  have h0 : 0 < h := by linarith
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [Rq_sq h0]
  have : √2 / (16 * h ^ 5) ≤ √2 / (16 * 0.63 ^ 5) := by gcongr
  refine this.trans ?_
  num_bound

/-- The third line of (S7a): with `a = p/h²`, `(1.30 tan φ/(2.66 R))² = (4(1.30)/2.66)² g(a)/(.37√2)`. -/
noncomputable def gk (a : ℝ) : ℝ := (1.63 * a - 0.37) / (1 + a) ^ (7 / 2 : ℝ)

lemma gk_deriv {a : ℝ} (a0 : 0 ≤ a) :
    HasDerivAt gk ((2.925 - 4.075 * a) / (1 + a) ^ (9 / 2 : ℝ)) a := by
  have p : 0 < 1 + a := by linarith
  have e1 : HasDerivAt (fun a : ℝ => 1.63 * a - 0.37) 1.63 a := by
    simpa using ((hasDerivAt_id a).const_mul (1.63 : ℝ)).sub_const 0.37
  have e2 : HasDerivAt (fun a : ℝ => (1 + a) ^ (7 / 2 : ℝ)) (7 / 2 * (1 + a) ^ (5 / 2 : ℝ)) a := by
    have := ((hasDerivAt_id a).const_add 1).rpow_const (p := (7 / 2 : ℝ)) (Or.inl p.ne')
    convert this using 1
    simp only [id]; norm_num
  have e3 := e1.div e2 (by positivity)
  refine HasDerivAt.congr_deriv (f := gk) e3 ?_
  have h7 : (1 + a) ^ (7 / 2 : ℝ) = (1 + a) ^ (5 / 2 : ℝ) * (1 + a) := by
    rw [← rpow_add_one p.ne']; norm_num
  have h9 : (1 + a) ^ (9 / 2 : ℝ) = (1 + a) ^ (5 / 2 : ℝ) * (1 + a) ^ 2 := by
    rw [← rpow_natCast, ← rpow_add p]; norm_num
  have q : 0 < (1 + a) ^ (5 / 2 : ℝ) := by positivity
  rw [h7, h9]
  field_simp
  ring

/-- increasing up to `2.925/4.075`, decreasing after -/
lemma gk_max {a a₀ : ℝ} (a0 : 0 ≤ a)
    (h : a ≤ a₀ ∧ a₀ ≤ 2.925 / 4.075 ∨ a₀ ≤ a ∧ 2.925 / 4.075 ≤ a₀) : gk a ≤ gk a₀ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a₀)
      (fun x hx => (gk_deriv hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (gk_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_) ⟨a0, h1⟩ ⟨a0.trans h1, le_rfl⟩ h1
    have hx := interior_subset hx
    rw [(gk_deriv hx.1).deriv]
    have := hx.1
    have := hx.2.trans h2
    rw [le_div_iff₀ (by norm_num)] at this
    exact div_nonneg (by linarith) (by positivity)
  · have p0 : 0 ≤ a₀ := le_trans (by norm_num) h2
    refine antitoneOn_of_deriv_nonpos (convex_Ici a₀)
      (fun x hx => (gk_deriv (p0.trans hx)).continuousAt.continuousWithinAt)
      (fun x hx => (gk_deriv (p0.trans (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h1) h1
    have hx : a₀ ≤ x := interior_subset hx
    have x0 := p0.trans hx
    rw [(gk_deriv x0).deriv]
    have := h2.trans hx
    rw [div_le_iff₀ (by norm_num)] at this
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma pow72 {a : ℝ} (h : 0 < 1 + a) : (1 + a) ^ (7 / 2 : ℝ) = (1 + a) ^ 3 * √(1 + a) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add h]; norm_num

/-- the third line of (S7a) in the form used below -/
lemma k_line {h k a₀ : ℝ} (h0 : 0 < h)
    (H : gk ((1 - h ^ 2) / h ^ 2) ≤ gk a₀)
    (e : (4 * 1.30 / 2.66) ^ 2 * gk a₀ ≤ k ^ 2 * (0.37 * √2)) :
    1.30 ^ 2 * (2 * (1 - h ^ 2) / 0.37 - 1) ≤ (k * 2.66 * Rq h) ^ 2 := by
  have h2 : 0 < h ^ 2 := by positivity
  have hp : 1 + (1 - h ^ 2) / h ^ 2 = (h ^ 2)⁻¹ := by field_simp; ring
  have e72 : (1 + (1 - h ^ 2) / h ^ 2) ^ (7 / 2 : ℝ) = (h ^ 7)⁻¹ := by
    rw [hp, inv_rpow h2.le, ← rpow_natCast h 2, ← rpow_mul h0.le, ← rpow_natCast h 7]; norm_num
  have g : gk ((1 - h ^ 2) / h ^ 2) = 0.37 * (2 * (1 - h ^ 2) / 0.37 - 1) * h ^ 5 := by
    unfold gk; rw [e72]; field_simp; ring
  have s2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  rw [mul_pow, Rq_sq h0]
  have m := (mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ (4 * 1.30 / 2.66) ^ 2)).trans e
  rw [g] at m
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have : 1.30 ^ 2 * (2 * (1 - h ^ 2) / 0.37 - 1) * (16 * h ^ 5) =
      2.66 ^ 2 / 0.37 * ((4 * 1.30 / 2.66) ^ 2 *
        (0.37 * (2 * (1 - h ^ 2) / 0.37 - 1) * h ^ 5)) := by ring
  rw [this]
  calc _ ≤ 2.66 ^ 2 / 0.37 * (k ^ 2 * (0.37 * √2)) := by gcongr
    _ = _ := by ring

/-- One row of (S7a), with the constants the comparison needs. -/
lemma rows {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) : ∃ c b k S : ℝ,
    0 < k ∧ k < c ∧ k < b ∧ 0.965 ≤ c ∧ c ≤ 1 ∧ b ≤ 1.056 ∧ 2 * S * (b - k) < c - k ∧ capC h ≤ S ∧
    (∀ x, 0 ≤ x → x < π / 2 → sin x ^ 2 ≤ 0.70 →
      c * Rq h * ((1 - h ^ 2) * sin (2 * x)) ≤ curvJ (1/4) h x) ∧
    (∀ s, 0 ≤ s → s < π / 2 → sin s ≤ capC h →
      curvJ (1/4) h s ≤ b * Rq h * ((1 - h ^ 2) * sin (2 * s))) ∧
    1.30 ^ 2 * (2 * (1 - h ^ 2) / 0.37 - 1) ≤ (k * 2.66 * Rq h) ^ 2 := by
  have h0 : 0 < h := by linarith
  obtain ⟨p0, p1⟩ := pp h63 h1
  set a := (1 - h ^ 2) / h ^ 2 with ha
  have h2 : 0 < h ^ 2 := by positivity
  have a0 : 0 < a := by positivity
  have eC : capC h = 0.63 - 0.37 / a := by
    unfold capC; rw [ha]; field_simp; ring
  have mC : ∀ A, 0 < A → a ≤ A → capC h ≤ 0.63 - 0.37 / A := by
    intro A A0 hA; rw [eC]; have : 0.37 / A ≤ 0.37 / a := by gcongr
    linarith
  have a2 : a ≤ 1.52 := by rw [ha, div_le_iff₀ h2]; nlinarith
  have low := fun x x0 x1 hz => s7a_lower h x h63 h1 x0 x1 hz
  have upp := fun x x0 x1 => s7a_upper h x h63 h1 x0 x1
  rcases le_or_gt a 1 with A1 | A1
  · refine ⟨1, 1.056, 0.938, 0.26, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ?_, fun x x0 x1 hz => (low x x0 x1 hz).1 (by linarith),
      fun s s0 s1 hs => (upp s s0 s1).1 A1 (by rw [← eC]; exact hs), ?_⟩
    · have := mC 1 one_pos A1; linarith
    · rcases le_total a (2.925 / 4.075) with q | q
      · refine k_line h0 (a₀ := 2.925 / 4.075) (gk_max a0.le (Or.inl ⟨q, le_rfl⟩)) ?_
        unfold gk; rw [pow72 (by norm_num)]; num_bound
      · refine k_line h0 (a₀ := 2.925 / 4.075) (gk_max a0.le (Or.inr ⟨q, le_rfl⟩)) ?_
        unfold gk; rw [pow72 (by norm_num)]; num_bound
  rcases le_or_gt a 1.25 with A2 | A2
  · have hC : capC h ≤ 0.334 := by have := mC 1.25 (by norm_num) A2; norm_num at this ⊢; linarith
    refine ⟨1, 1.046, 0.902, 0.334, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hC, fun x x0 x1 hz => (low x x0 x1 hz).1 A2,
      fun s s0 s1 hs => (upp s s0 s1).2.1 A1.le A2 (hs.trans hC), ?_⟩
    refine k_line h0 (a₀ := 1) (gk_max a0.le (Or.inr ⟨A1.le, by norm_num⟩)) ?_
    unfold gk; rw [pow72 (by norm_num)]; num_bound
  rcases le_or_gt a 1.40 with A3 | A3
  · have hC : capC h ≤ 0.366 := by have := mC 1.40 (by norm_num) A3; norm_num at this ⊢; linarith
    refine ⟨0.985, 1.027, 0.845, 0.366, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hC, fun x x0 x1 hz => (low x x0 x1 hz).2.1 A3,
      fun s s0 s1 hs => (upp s s0 s1).2.2.1 A2.le A3 (hs.trans hC), ?_⟩
    refine k_line h0 (a₀ := 1.25) (gk_max a0.le (Or.inr ⟨A2.le, by norm_num⟩)) ?_
    unfold gk; rw [pow72 (by norm_num)]; num_bound
  · have hC : capC h ≤ 0.387 := by have := capC_le h63 h1; linarith
    refine ⟨0.965, 1.009, 0.808, 0.387, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hC, fun x x0 x1 hz => (low x x0 x1 hz).2.2 a2,
      fun s s0 s1 hs => (upp s s0 s1).2.2.2 A3.le a2 (hs.trans hC), ?_⟩
    refine k_line h0 (a₀ := 1.40) (gk_max a0.le (Or.inr ⟨A3.le, by norm_num⟩)) ?_
    unfold gk; rw [pow72 (by norm_num)]; num_bound

/-! ### The `HH` term -/

/-- the `HH` coefficient `min(K, 2.66 (1+t)^{1/4})` -/
noncomputable def FHH (K : ℝ) : ℝ → ℝ := Fb K K 2.66 (1 / 4)

lemma circS_le {h x : ℝ} (ht : circT h x ≤ 0.63) : circS h x ≤ 0.815 := by
  rw [circT_eq] at ht; linarith

lemma curvJ0_ge {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ sin (2 * x))
    (ht : circT h x ≤ 0.63) : 0.948 * ((1 - h ^ 2) * sin (2 * x)) ≤ curvJ 0 h x := by
  have S1 := circS_le ht
  have S0 := circS_pos (by linarith : 0 < h) h1 x
  obtain ⟨p0, _⟩ := pp h63 h1
  rw [curvJ0, le_div_iff₀ (by positivity)]
  have : 0 ≤ (1 - h ^ 2) * sin (2 * x) := by positivity
  have e : circS h x ^ 2 ≤ 0.6643 := by nlinarith
  nlinarith

lemma HH_pos {K e c h x cc : ℝ} (hK : 2.92 ≤ K) (h63 : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x)
    (x1 : x < π / 2) (ht : circT h x ≤ 0.63) (c1 : cc ≤ 1) (c0 : 0 ≤ cc)
    (H : cc * Rq h * ((1 - h ^ 2) * sin (2 * x)) ≤ curvJ (1/4) h x) :
    ∃ κ, CurvGe (edgeTerm (FHH K) (fun t => e * (c - t)) h) x κ ∧
      2.66 * (cc * Rq h * ((1 - h ^ 2) * sin (2 * x))) + 4 * e * (1 - h ^ 2) * cos (2 * x) ≤ κ := by
  obtain ⟨p0, _⟩ := pp h63 h1
  have s0 : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have j := curvJ0_ge h63 h1 s0.le ht
  have ps : 0 < (1 - h ^ 2) * sin (2 * x) := by positivity
  refine term_pos h63 h1 x0 x1 (by linarith) ?_
  have r := Rq_le h63
  have r0 := Rq_pos (by linarith : 0 < h)
  have : cc * Rq h ≤ 0.944 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this ps.le, ps.le.trans (le_of_eq rfl)]

lemma quarter {t : ℝ} (h : -1 < t) (ht : t ≤ 0.26) : 2.66 * (1 + t) ^ (1 / 4 : ℝ) < 2.92 := by
  have : (1 + t) ^ (1 / 4 : ℝ) ≤ (1.26 : ℝ) ^ (1 / 4 : ℝ) :=
    rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have : (1.26 : ℝ) ^ (1 / 4 : ℝ) < 1.09 := by num_bound
  linarith

lemma HH_neg {K e c h s b : ℝ} (hK : 2.92 ≤ K) (h63 : 0.63 ≤ h) (h1 : h < 1)
    (ax : |(-s)| < π / 2) (ht : circT h (-s) ≤ 0.26)
    (H : curvJ (1/4) h s ≤ b * Rq h * ((1 - h ^ 2) * sin (2 * s))) :
    ∃ κ, CurvGe (edgeTerm (FHH K) (fun t => e * (c - t)) h) (-s) κ ∧
      -(2.66 * (b * Rq h * ((1 - h ^ 2) * sin (2 * s)))) + 4 * e * (1 - h ^ 2) * cos (2 * s)
        ≤ κ := by
  have q := quarter (circT_gt (by linarith : 0 < h) h1 (-s)) ht
  obtain ⟨κ, k1, k2⟩ := term_neg (K := K) (K₀ := K) (lam := 2.66) (m := 1/4) (e := e) (c := c)
    (by norm_num) h63 h1 ax (by linarith)
  refine ⟨κ, k1, le_trans ?_ k2⟩
  rw [curvJ_neg, show 2 * -s = -(2 * s) by ring, cos_neg]
  linarith

end KeplerHand.Supported
