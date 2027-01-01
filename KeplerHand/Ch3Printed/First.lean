module

public import KeplerHand.Ch3A.Two
public import KeplerHand.Ch3A.Easy
public import KeplerHand.Ch3A.NewS
public import KeplerHand.Ch3A.Three
public import KeplerHand.Ch2Printed.Switch

/-! Section 3, first half (from the prices to the end of the verification of (S7a)): the printed
numbers and displayed formulas that the proof in `Ch3A` uses inside an argument or with other
constants. The proof itself is `Ch3A.newS`, `easyCases`, `threeContacts`, `twoContactsSuffice`,
`s7a_lower`, `s7a_upper`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch3Printed
open KeplerHand.Supported KeplerHand.Supported.S7a

/-! ### The numbers of Lemma `newS` -/

theorem Astar_bounds : 1.230958 < Astar ∧ Astar < 1.2309595 := by
  refine ⟨Astar_gt_aux, ?_⟩
  unfold Astar; num_bound

/-- both price expressions increase with degree -/
theorem price_increasing {d e : ℕ} (h : d < e) :
    (d * 0.943 - 0.72 * Y d : ℝ) < e * 0.943 - 0.72 * Y e ∧
      (d * 0.798 - 0.26 * Y d : ℝ) < e * 0.798 - 0.26 * Y e := by
  have hA := Astar_bounds
  have : (d : ℝ) < e := by exact_mod_cast h
  unfold Y; constructor <;> nlinarith

/-- first alternative: the prices at degree seven are below `4.98`, the left side over `.26` above -/
theorem newS_first : (7 * 0.943 - 0.72 * Y 7 : ℝ) < 4.98 ∧ (7 * 0.798 - 0.26 * Y 7 : ℝ) < 4.98 ∧
    4.98 < (B 13 + 0.46 * (4 * Y 6 + 5 * Y 5)) / 0.26 := by
  have hA := Astar_bounds
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  unfold Y B; push_cast
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- second alternative: `H` at degree six, `L` at degree four, against `4.752` -/
theorem newS_second : (4 * 0.943 - 0.72 * Y 4 : ℝ) < 4.752 ∧ (6 * 0.798 - 0.26 * Y 6 : ℝ) < 4.752 ∧
    4.752 < (B 13 + 0.46 * (4 * Y 6 + 6 * Y 5)) / 0.26 := by
  have hA := Astar_bounds
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  unfold Y B; push_cast
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- the two transfers at a supported edge have a nonpositive sum: one opposite vertex is `H` -/
theorem transfer_pair {l l' : Lab} (h : l = .H ∨ l' = .H) {b c t t' : ℝ}
    (ht : t ≤ contact (1 + b) (1 + c)) (e : t' = t) :
    Tf 0.295 l .H .H b c t + Tf 0.295 l' .H .H b c t' ≤ 0 := by
  subst e
  cases l <;> cases l' <;> simp_all [Tf] <;> linarith

/-! ### The easy cases -/

/-- each price increase exceeds `.69` times its slope increase; `α_i - A > -.69` for `α_i > .55` -/
theorem price_slope : (0.943 : ℝ) - Ch2.price .L .L .L > 0.69 * (0.72 - Ch2.sl .L) ∧
    (0.798 : ℝ) - Ch2.price .F .L .L > 0.69 * (0.26 - Ch2.sl .F) ∧
    (0.943 : ℝ) - Ch2.price .L .F .L > 0.69 * (0.72 - Ch2.sl .L) ∧ -0.69 < 0.55 - Astar := by
  have := Astar_le_suppl
  refine ⟨?_, ?_, ?_, by linarith⟩ <;> norm_num [Ch2.price, Ch2.sl]

/-- `sin² α_i = D/((1-x²)(1-y²)) ≥ 1.316(1-t_i)/((1+x)(1+y)) ≥ 1.316(.37)/1.315² > sin² .55`
for `x + y ≤ .63` -/
theorem sine_chain {t x y : ℝ} (h : TriDots t x y) (ht : t ≤ 0.63) (hs : x + y ≤ 0.63)
    (hD : 1.316 * ((1 - t) * (1 - x) * (1 - y)) ≤ gramD t x y) :
    sin (ang t x y) ^ 2 = gramD t x y / ((1 - x ^ 2) * (1 - y ^ 2)) ∧
    1.316 * (1 - t) / ((1 + x) * (1 + y)) ≤ gramD t x y / ((1 - x ^ 2) * (1 - y ^ 2)) ∧
    1.316 * 0.37 / 1.315 ^ 2 ≤ 1.316 * (1 - t) / ((1 + x) * (1 + y)) ∧
    sin 0.55 ^ 2 < 1.316 * 0.37 / 1.315 ^ 2 := by
  have hP := h.sq₂
  have hQ := h.sq₃
  have a1 : 0 < 1 + x := by linarith [h.lo₂]
  have a2 : 0 < 1 + y := by linarith [h.lo₃]
  have a3 := sub_pos.2 h.hi₂
  have a4 := sub_pos.2 h.hi₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sinAng t x y h, div_pow, mul_pow, sq_sqrt h.pos.le, sq_sqrt hP.le, sq_sqrt hQ.le]
  · have e : 1.316 * (1 - t) / ((1 + x) * (1 + y)) =
        1.316 * ((1 - t) * (1 - x) * (1 - y)) / ((1 - x ^ 2) * (1 - y ^ 2)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e]; gcongr
  · have : (1 + x) * (1 + y) ≤ 1.315 ^ 2 := by nlinarith [sq_nonneg (x - y)]
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith) (by linarith) (by positivity) this) (by norm_num)
  · have h1 : sin 0.55 < 0.5228 := by num_bound
    have h0 : 0 < sin 0.55 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
    calc sin 0.55 ^ 2 ≤ 0.5228 ^ 2 := by gcongr
      _ < _ := by norm_num

/-- the other case, `s = x + y ≥ .63`: the bound decreases with `m = xy`, and at the end
`x = .63`, `y = s - .63` it is at most `.63/√(1-.63²) < cos .55` -/
theorem cosine_bound {s : ℝ} (h0 : 0.63 ≤ s) (h1 : s ≤ 1.26) :
    AntitoneOn (fun m => (0.63 - m) / √((1 + m) ^ 2 - s ^ 2)) (Set.Icc (0.63 * (s - 0.63)) 0.63) ∧
    (0.63 - 0.63 * (s - 0.63)) / √((1 + 0.63 * (s - 0.63)) ^ 2 - s ^ 2) ≤ 0.63 / √(1 - 0.63 ^ 2) ∧
    0.63 / √(1 - 0.63 ^ 2) < cos 0.55 := by
  have pos : ∀ m, 0.63 * (s - 0.63) ≤ m → 0 < (1 + m) ^ 2 - s ^ 2 := by
    intro m hm
    have : 0 < 1 + m - s := by linarith
    have : 0 < 1 + m + s := by nlinarith
    have := mul_pos ‹0 < 1 + m - s› this
    linarith
  refine ⟨?_, ?_, by num_bound⟩
  · intro m hm m' hm' hmm
    simp only
    have p := pos m hm.1
    have p' := pos m' hm'.1
    have : √((1 + m) ^ 2 - s ^ 2) ≤ √((1 + m') ^ 2 - s ^ 2) := by
      apply sqrt_le_sqrt
      nlinarith [hm.1]
    exact div_le_div₀ (by linarith [hm.2]) (by linarith) (sqrt_pos.2 p) this
  · have e : (1 + 0.63 * (s - 0.63)) ^ 2 - s ^ 2 = (1 - 0.63 ^ 2) * (1 - (s - 0.63) ^ 2) := by ring
    have q : 0 < 1 - (s - 0.63) ^ 2 := by nlinarith
    rw [e, sqrt_mul (by norm_num), show 0.63 - 0.63 * (s - 0.63) = 0.63 * (1 - (s - 0.63)) by ring,
      mul_div_mul_comm]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (sqrt_pos.2 q)]
    refine le_sqrt_of_sq_le ?_
    nlinarith

/-! ### Three contacts -/

/-- the components `A_j`, `A_k` lie in `(0, x_i/2]`, and
`(1-A_j²)(1-A_k²) ≤ (1-A_jA_k)²` gives the display for `cos α_i` -/
theorem components {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hy' : y ≤ 1.26) :
    0 < (1 + x ^ 2 - y ^ 2) / (2 * x) ∧ (1 + x ^ 2 - y ^ 2) / (2 * x) ≤ x / 2 := by
  refine ⟨div_pos (by nlinarith) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]; nlinarith
theorem component_cos {A A' x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 1.26) (h0 : 0 < A) (h1 : A ≤ x / 2)
    (h0' : 0 < A') (h1' : A' ≤ x / 2) :
    (1 - A ^ 2) * (1 - A' ^ 2) ≤ (1 - A * A') ^ 2 ∧
    (0.5 - x ^ 2 / 4) / (1 - x ^ 2 / 4) ≤ (0.5 - A * A') / (√(1 - A ^ 2) * √(1 - A' ^ 2)) := by
  have k : (1 - A ^ 2) * (1 - A' ^ 2) ≤ (1 - A * A') ^ 2 := by nlinarith [sq_nonneg (A - A')]
  have m1 : A * A' ≤ x ^ 2 / 4 := by nlinarith
  have m2 : x ^ 2 / 4 ≤ 0.397 := by nlinarith
  have p1 : 0 < 1 - A ^ 2 := by nlinarith
  have p2 : 0 < 1 - A' ^ 2 := by nlinarith
  refine ⟨k, ?_⟩
  have s1 : √(1 - A ^ 2) * √(1 - A' ^ 2) ≤ 1 - A * A' := by
    rw [← sqrt_mul p1.le]
    exact sqrt_le_iff.2 ⟨by linarith, k⟩
  have s0 : 0 < √(1 - A ^ 2) * √(1 - A' ^ 2) := mul_pos (sqrt_pos.2 p1) (sqrt_pos.2 p2)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by linarith) s0 s1)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `cos α_i ≤ (.63-.25)/.75 < cos 1` -/
theorem box_number : (0.63 - 0.25) / 0.75 < cos 1 := by num_bound

/-! ### The angles on the circle -/

/-- `φ = arccos √(.37/(2p))` -/
noncomputable def phi (h : ℝ) : ℝ := arccos √(0.37 / (2 * (1 - h ^ 2)))

theorem p_bound {h : ℝ} (h63 : 0.63 ≤ h) : 1 - h ^ 2 ≤ 0.6031 := by nlinarith

theorem phi_bounds {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) : 0 ≤ phi h ∧ phi h < 0.984 := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  refine ⟨arccos_nonneg _, ?_⟩
  rw [phi, ← arccos_cos (x := 0.984) (by norm_num) (by linarith [pi_gt_three])]
  have l : √(0.37 / (2 * 0.6031)) ≤ √(0.37 / (2 * (1 - h ^ 2))) := by
    apply sqrt_le_sqrt; gcongr
  have a : cos 0.984 < √(0.37 / (2 * 0.6031)) := by num_bound
  rcases le_total √(0.37 / (2 * (1 - h ^ 2))) 1 with q | q
  · exact arccos_lt_arccos (neg_one_le_cos _) (a.trans_le l) q
  · rw [arccos_of_one_le q, arccos_cos (by norm_num) (by linarith [pi_gt_three])]; norm_num

theorem abs_theta_le {h x : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2)
    (ht : circT h x ≤ 0.63) : |x| ≤ phi h := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  have c0 := cos_pos_of_abs hx
  have : √(0.37 / (2 * (1 - h ^ 2))) ≤ cos |x| := by
    rw [cos_abs]
    refine sqrt_le_iff.2 ⟨c0.le, ?_⟩
    unfold circT at ht
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [phi, ← arccos_cos (abs_nonneg x) (by linarith [pi_pos])]
  exact arccos_le_arccos this

/-- a nonpositive angle: `t_i ≤ t_j + t_k - 1 ≤ .26`; `h ≤ √.63 < .795`; `s ≤ 2φ - π/2 < .398`;
the partner satisfies `y ≥ π/2 - φ + s > .586 + s` -/
theorem nonpositive_angle {h s y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) :
    circT h (-s) ≤ circT h y + circT h w - 1 ∧ circT h y + circT h w - 1 ≤ 0.26 ∧
    h ≤ √0.63 ∧ √0.63 < (0.795 : ℝ) ∧ s ≤ 2 * phi h - π / 2 ∧ 2 * phi h - π / 2 < 0.398 ∧
    π / 2 - phi h + s ≤ y ∧ 0.586 + s < π / 2 - phi h + s := by
  obtain ⟨p0, p1⟩ := pp h63 h1
  have e := circT_id (h := h) hc
  have cy := cos_pos_of_abs hc.2.1
  have cw := cos_pos_of_abs hc.2.2.1
  have ax := (abs_lt.1 hc.1).1
  have sx : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith [pi_pos])
  have t1 : 4 * (1 - h ^ 2) * sin (-s) * cos y * cos w ≤ 0 := by
    rw [sin_neg]
    have : 0 ≤ 4 * (1 - h ^ 2) * sin s * cos y * cos w := by positivity
    linarith
  obtain ⟨n0, n1, -, -, -, -, -, -⟩ := neg_partner h63 h1 s0 hc ty tw
  have m := capC_mul h63 h1
  obtain ⟨-, P⟩ := phi_bounds h63 h1
  have by' := (le_abs_self y).trans (abs_theta_le h63 h1 hc.2.1 ty)
  have bw := (le_abs_self w).trans (abs_theta_le h63 h1 hc.2.2.1 tw)
  have hp := pi_gt_d4
  have := hc.2.2.2
  refine ⟨by linarith, by linarith, le_sqrt_of_sq_le ?_, by num_bound, by linarith, by linarith,
    by linarith, by linarith⟩
  nlinarith

/-- `sin 2y > .922`, `sin 2s < .714`, `cos 2s > .70`; `sin s ≤ 1 - .37/p < .387`; `h < .70` for
`s ≥ .28` -/
theorem angle_numbers {h s y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) :
    0.922 < sin (2 * y) ∧ sin (2 * s) < 0.714 ∧ 0.70 < cos (2 * s) ∧
    sin s ≤ 1 - 0.37 / (1 - h ^ 2) ∧ 1 - 0.37 / (1 - h ^ 2) < 0.387 ∧ (0.28 ≤ s → h < 0.70) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := neg_partner h63 h1 s0 hc ty tw
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 s0 hc ty tw
  have C1 := capC_le h63 h1
  refine ⟨?_, f7, f8, n1, by unfold capC at C1; linarith, fun H => ?_⟩
  · refine abs_lt_of_sq_lt_sq' ?_ n5.le |>.2
    nlinarith
  · have : sin 0.28 ≤ sin s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) H
    have : (0.276 : ℝ) < sin 0.28 := by num_bound
    have m := capC_mul h63 h1
    by_contra H
    push Not at H
    have a : 1 - h ^ 2 ≤ 0.51 := by nlinarith
    have b : 1 - capC h ≤ 0.724 := by linarith
    have := mul_le_mul a b (by linarith) (by norm_num)
    linarith

/-- on `HL`: the switch at `C = 0`, `K - C = λ(1+t)^{1/3} + r` with `r = .26u_L + .26u_H ≤ .086` -/
theorem HL_branch {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 0.26) (t : ℝ) :
    Wt .H b + Wt .L c - CHL b c t =
      min (Wt .H b + Wt .L c) (lamHL b c * (1 + t) ^ (1 / 3 : ℝ) + (0.26 * c + 0.26 * b)) ∧
    0 ≤ 0.26 * c + 0.26 * b ∧ 0.26 * c + 0.26 * b ≤ 0.086 ∧ 2.12 < lamHL b c ∧
    lamHL b c < 2.312 := by
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · unfold CHL Wt
    rcases le_total (2.46 + 0.46 * c - lamHL b c * (1 + t) ^ (1 / 3 : ℝ)) 0 with q | q
    · rw [max_eq_right q, min_eq_left (by linarith)]; ring
    · rw [max_eq_left q, min_eq_right (by linarith)]; ring
  · have r2 : (1 + (b + c) / 2) ^ (1 / 3 : ℝ) ≤ (1.13 : ℝ) ^ (1 / 3 : ℝ) :=
      rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have r3 : (1.13 : ℝ) ^ (1 / 3 : ℝ) < 1.0417 := by num_bound
    unfold lamHL; rw [lt_div_iff₀ (by positivity)]; linarith
  · have r1 : 1 ≤ (1 + (b + c) / 2) ^ (1 / 3 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    have : lamHL b c ≤ 2.218 + 0.14 * b + 0.36 * c := by
      unfold lamHL; exact div_le_self (by linarith) r1
    rcases hc.eq_or_lt with rfl | hc
    · linarith
    · linarith

/-- on `HH` the angular term is the smaller branch of `Kβ` and `2.66 (1+t)^{1/4} β` -/
theorem HH_branch (b c t : ℝ) : Wt .H b + Wt .H c - Cf .H .H b c t =
    min (2.92 + 0.26 * (b + c)) (2.66 * (1 + t) ^ (1 / 4 : ℝ)) := by
  simp only [Cf, Wt]
  rcases le_total (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) 0 with q | q
  · rw [max_eq_right q, min_eq_left (by linarith)]; ring
  · rw [max_eq_left q, min_eq_right (by linarith)]; ring

/-- the transfer `ετ(c - t)` has curvature `4ετ cos 2θ`: `1.18` for `τ = .295`, `1.30` for `.325` -/
theorem transfer_curvature (e τ c h x : ℝ) :
    HasDerivAt (fun x => e * (τ * (c - circT h x)))
      (-(e * τ * (2 * (1 - h ^ 2) * sin (2 * x)))) x ∧
    HasDerivAt (fun x => -(e * τ * (2 * (1 - h ^ 2) * sin (2 * x))))
      (-(1 - h ^ 2) * (4 * τ * e * cos (2 * x))) x ∧
    (4 : ℝ) * 0.295 = 1.18 ∧ (4 : ℝ) * 0.325 = 1.30 := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have e1 : (fun x => circT h x) = fun x => h ^ 2 - (1 - h ^ 2) * cos (2 * x) := by
    funext x; unfold circT; rw [cos_two_mul]; ring
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have : HasDerivAt (fun x => circT h x) (2 * (1 - h ^ 2) * sin (2 * x)) x := by
      rw [e1]
      exact ((h2.cos.const_mul (1 - h ^ 2)).const_sub (h ^ 2)).congr_deriv (by ring)
    exact (((this.const_sub c).const_mul τ).const_mul e).congr_deriv (by ring)
  · exact ((((h2.sin).const_mul (2 * (1 - h ^ 2))).const_mul (e * τ)).neg).congr_deriv (by ring)

/-! ### The table (S7a) -/

/-- `tan² φ = 2p/.37 - 1`, `sin s ≤ .63 - .37/a`, and the formula for `k_actual²` -/
theorem k_actual {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (h37 : 0.37 ≤ 2 * (1 - h ^ 2)) :
    let a := (1 - h ^ 2) / h ^ 2
    1 - 0.37 / (1 - h ^ 2) = 0.63 - 0.37 / a ∧
    (1.30 * tan (phi h) / (2.66 * Rq h)) ^ 2 =
      (4 * 1.30 / 2.66) ^ 2 * ((1.63 * a - 0.37) / (0.37 * √2 * (1 + a) ^ (7 / 2 : ℝ))) := by
  intro a
  obtain ⟨p0, p1⟩ := pp h63 h1
  have h0 : 0 < h := by linarith
  have h2 : 0 < h ^ 2 := by positivity
  refine ⟨by simp only [a]; field_simp; ring, ?_⟩
  have q0 : 0 < 0.37 / (2 * (1 - h ^ 2)) := by positivity
  have q1 : 0.37 / (2 * (1 - h ^ 2)) ≤ 1 := by rw [div_le_one (by positivity)]; exact h37
  have ht : tan (phi h) ^ 2 = 2 * (1 - h ^ 2) / 0.37 - 1 := by
    rw [phi, tan_arccos, div_pow, sq_sqrt q0.le, sq_sqrt (by linarith)]
    field_simp
  have hp : 1 + (1 - h ^ 2) / h ^ 2 = (h ^ 2)⁻¹ := by field_simp; ring
  have e72 : (1 + (1 - h ^ 2) / h ^ 2) ^ (7 / 2 : ℝ) = (h ^ 7)⁻¹ := by
    rw [hp, inv_rpow h2.le, ← rpow_natCast h 2, ← rpow_mul h0.le, ← rpow_natCast h 7]; norm_num
  have s0 : 0 < √2 := by positivity
  simp only [a]
  rw [div_pow, mul_pow, mul_pow 2.66, ht, Rq_sq h0, e72]
  field_simp
  ring

/-- the last two lines of (S7a) in each column -/
theorem S7a_k {h : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (h37 : 0.37 ≤ 2 * (1 - h ^ 2)) :
    let a := (1 - h ^ 2) / h ^ 2
    let k := 1.30 * tan (phi h) / (2.66 * Rq h)
    let S := 0.63 - 0.37 / a
    (a ≤ 1 → k ≤ 0.938 ∧ S ≤ 0.26) ∧ (1 ≤ a → a ≤ 1.25 → k ≤ 0.902 ∧ S ≤ 0.334) ∧
    (1.25 ≤ a → a ≤ 1.40 → k ≤ 0.845 ∧ S ≤ 0.366) ∧
    (1.40 ≤ a → a ≤ 1.52 → k ≤ 0.808 ∧ S ≤ 0.387) := by
  intro a k S
  obtain ⟨p0, p1⟩ := pp h63 h1
  have h0 : 0 < h := by linarith
  have a0 : 0 < a := by simp only [a]; positivity
  have e := (k_actual h63 h1 h37).2
  have e' : k ^ 2 = (4 * 1.30 / 2.66) ^ 2 * gk a / (0.37 * √2) := by
    simp only [k]; rw [e]; unfold gk
    change (4 * 1.30 / 2.66) ^ 2 * ((1.63 * a - 0.37) / (0.37 * √2 * (1 + a) ^ (7 / 2 : ℝ))) = _
    have : 0 < (1 + a) ^ (7 / 2 : ℝ) := by positivity
    generalize (1 + a) ^ (7 / 2 : ℝ) = P at *
    field_simp
  have K : ∀ (A v : ℝ), 0 ≤ v → gk a ≤ gk A → (4 * 1.30 / 2.66) ^ 2 * gk A ≤ v ^ 2 * (0.37 * √2) →
      k ≤ v := by
    intro A v v0 g hv
    refine abs_le_of_sq_le_sq' ?_ v0 |>.2
    rw [e', div_le_iff₀ (by positivity)]
    refine le_trans ?_ hv
    gcongr
  have mC : ∀ A : ℝ, 0 < A → a ≤ A → S ≤ 0.63 - 0.37 / A := by
    intro A A0 hA; have : 0.37 / A ≤ 0.37 / a := by gcongr
    simp only [S]; linarith
  refine ⟨fun A1 => ⟨?_, ?_⟩, fun A1 A2 => ⟨?_, ?_⟩, fun A1 A2 => ⟨?_, ?_⟩, fun A1 A2 => ⟨?_, ?_⟩⟩
  · refine K (2.925 / 4.075) _ (by norm_num) ?_ (by unfold gk; rw [pow72 (by norm_num)]; num_bound)
    rcases le_total a (2.925 / 4.075) with q | q
    · exact gk_max a0.le (Or.inl ⟨q, le_rfl⟩)
    · exact gk_max a0.le (Or.inr ⟨q, le_rfl⟩)
  · have := mC 1 one_pos A1; linarith
  · exact K 1 _ (by norm_num) (gk_max a0.le (Or.inr ⟨A1, by norm_num⟩))
      (by unfold gk; rw [pow72 (by norm_num)]; num_bound)
  · have := mC 1.25 (by norm_num) A2; norm_num at this ⊢; linarith
  · exact K 1.25 _ (by norm_num) (gk_max a0.le (Or.inr ⟨A1, by norm_num⟩))
      (by unfold gk; rw [pow72 (by norm_num)]; num_bound)
  · have := mC 1.40 (by norm_num) A2; norm_num at this ⊢; linarith
  · exact K 1.40 _ (by norm_num) (gk_max a0.le (Or.inr ⟨A1, by norm_num⟩))
      (by unfold gk; rw [pow72 (by norm_num)]; num_bound)
  · have := mC 1.52 (by norm_num) A2; norm_num at this ⊢; linarith

/-- the four comparisons `c - k > 2 S_* (b - k)`, and `c > k` -/
theorem four_comparisons : (1 : ℝ) - 0.938 > 2 * 0.26 * (1.056 - 0.938) ∧
    (1 : ℝ) - 0.902 > 2 * 0.334 * (1.046 - 0.902) ∧
    (0.985 : ℝ) - 0.845 > 2 * 0.366 * (1.027 - 0.845) ∧
    (0.965 : ℝ) - 0.808 > 2 * 0.387 * (1.009 - 0.808) := by norm_num

/-- the values of `R`: `R < .944`, `> .527` for `h ≤ .795`, `> .725` for `h ≤ .70`, `> .42` for
`h ≤ .869` -/
theorem R_values {h : ℝ} (h63 : 0.63 ≤ h) : Rq h < 0.944 ∧ (h ≤ 0.795 → 0.527 < Rq h) ∧
    (h ≤ 0.70 → 0.725 < Rq h) ∧ (h ≤ 0.869 → 0.42 < Rq h) := by
  have h0 : 0 < h := by linarith
  have r0 := Supported.Rq_pos h0
  have low : ∀ H v : ℝ, 0 ≤ v → h ≤ H → v ^ 2 < √2 / (16 * H ^ 5) → v < Rq h := by
    intro H v v0 hH e
    refine abs_lt_of_sq_lt_sq' ?_ r0.le |>.2
    rw [Rq_sq h0]
    refine e.trans_le ?_
    gcongr
  refine ⟨?_, fun H => low _ _ (by norm_num) H (by num_bound),
    fun H => low _ _ (by norm_num) H (by num_bound), fun H => low _ _ (by norm_num) H (by num_bound)⟩
  refine abs_lt_of_sq_lt_sq' ?_ (by norm_num) |>.2
  rw [Rq_sq h0]
  calc √2 / (16 * h ^ 5) ≤ √2 / (16 * 0.63 ^ 5) := by gcongr
    _ < _ := by num_bound

/-- the other `HH` branch: `K J₀ ≥ 2.66 R sin 2θ`, from `S ≤ .815`, `K ≥ 2.92`, `R < .944`;
`J₀ = h sin 2θ / S²` -/
theorem other_HH_branch {h x K : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hK : 2.92 ≤ K)
    (s0 : 0 ≤ sin (2 * x)) (ht : circT h x ≤ 0.63) :
    circS h x ≤ 0.815 ∧ curvJ 0 h x = (1 - h ^ 2) * (h * sin (2 * x) / circS h x ^ 2) ∧
    2.66 * Rq h * sin (2 * x) ≤ K * (h * sin (2 * x) / circS h x ^ 2) := by
  have S1 := circS_le ht
  have S0 := circS_pos (by linarith : 0 < h) h1 x
  refine ⟨S1, by rw [curvJ0]; ring, ?_⟩
  have r := (R_values h63).1
  have a : 0.948 ≤ h / circS h x ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have b : 2.66 * Rq h ≤ K * (h / circS h x ^ 2) := by
    have := mul_le_mul hK a (by norm_num) (by linarith)
    linarith
  calc _ ≤ K * (h / circS h x ^ 2) * sin (2 * x) := by gcongr
    _ = _ := by ring

/-- `HHH`: `cos 2x + cos 2y ≤ tan φ (sin 2x + sin 2y)` for `θ_k ≥ 0`; the left side is
nonpositive for `θ_k ≤ 0` -/
theorem HHH_display {h x y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (hc : IsComp x y w)
    (tw : circT h w ≤ 0.63) (hxy : |x - y| ≤ π / 2) :
    (0 ≤ w → cos (2 * x) + cos (2 * y) ≤ tan (phi h) * (sin (2 * x) + sin (2 * y))) ∧
    (w ≤ 0 → cos (2 * x) + cos (2 * y) ≤ 0) := by
  have cw := cos_pos_of_abs hc.2.2.1
  have cd : 0 ≤ cos (x - y) := by
    rw [abs_le] at hxy; exact cos_nonneg_of_neg_pi_div_two_le_of_le hxy.1 hxy.2
  have e1 : cos (2 * x) + cos (2 * y) = 2 * sin w * cos (x - y) := by
    rw [cos_add_cos, show (2 * x + 2 * y) / 2 = π / 2 - w by linarith [hc.2.2.2],
      cos_pi_div_two_sub]; ring_nf
  have e2 : sin (2 * x) + sin (2 * y) = 2 * cos w * cos (x - y) := by
    rw [sin_add_sin, show (2 * x + 2 * y) / 2 = π / 2 - w by linarith [hc.2.2.2],
      sin_pi_div_two_sub]; ring_nf
  constructor
  · intro w0
    have b := (le_abs_self w).trans (abs_theta_le h63 h1 hc.2.2.1 tw)
    have P := (phi_bounds h63 h1).2
    have t : tan w ≤ tan (phi h) := by
      rcases b.eq_or_lt with q | q
      · rw [← q]
      · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two w0 (by linarith [pi_gt_three]) q).le
    have e3 : sin w = tan w * cos w := (tan_mul_cos cw.ne').symm
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_right t (mul_nonneg cw.le cd)
    linarith
  · intro w0
    have : sin w ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le w0
      (by have := (abs_lt.1 hc.2.2.1).1; linarith [pi_pos])
    rw [e1]; nlinarith [mul_nonneg (neg_nonneg.2 this) cd]

/-- `sin 2y ≥ sin 2φ ≥ √(1-S_*²)` and `sin 2s ≤ 2S_*√(1-S_*²)` -/
theorem sine_partner {h s y w S : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63)
    (hS : 1 - 0.37 / (1 - h ^ 2) ≤ S) (hS1 : S ≤ 0.387) :
    sin (2 * phi h) ≤ sin (2 * y) ∧ √(1 - S ^ 2) ≤ sin (2 * phi h) ∧
      sin (2 * s) ≤ 2 * S * √(1 - S ^ 2) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := neg_partner h63 h1 s0 hc ty tw
  obtain ⟨-, -, -, -, a5, a6, a7, a8⟩ := nonpositive_angle h63 h1 s0 hc ty tw
  obtain ⟨p0, p1⟩ := pp h63 h1
  have hS' : capC h ≤ S := hS
  have S0 := n0.trans hS'
  have by' := (le_abs_self y).trans (abs_theta_le h63 h1 hc.2.1 ty)
  have P := (phi_bounds h63 h1).2
  have hp := pi_gt_d4
  refine ⟨?_, ?_, ?_⟩
  · -- `2y ∈ [π - 2φ, 2φ]`
    have e : sin (2 * y) - sin (2 * phi h) = 2 * sin (y - phi h) * cos (y + phi h) := by
      rw [sin_sub_sin]; ring_nf
    have u1 : sin (y - phi h) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have u2 : cos (y + phi h) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos u1 u2]
  · have q0 : 0 < 0.37 / (2 * (1 - h ^ 2)) := by positivity
    have q1 : 0.37 / (2 * (1 - h ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := capC_mul h63 h1
      nlinarith
    have cp : cos (phi h) ^ 2 = 0.37 / (2 * (1 - h ^ 2)) := by
      rw [phi, cos_arccos (by linarith [sqrt_nonneg (0.37 / (2 * (1 - h ^ 2)))])
        (sqrt_le_one.2 q1), sq_sqrt q0.le]
    have c2 : cos (2 * phi h) = -capC h := by
      rw [cos_two_mul, cp, capC]; field_simp; ring
    have s2 : 0 ≤ sin (2 * phi h) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine sqrt_le_iff.2 ⟨s2, ?_⟩
    have := sin_sq_add_cos_sq (2 * phi h)
    rw [c2] at this
    nlinarith
  · have c0 : 0 ≤ cos s := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have sS : sin s ≤ S := n1.trans hS'
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_sqrt (by nlinarith), sin_two_mul]
    have a : sin s ^ 2 ≤ S ^ 2 := by gcongr
    have b : S ^ 2 ≤ 0.15 := by nlinarith
    have e : (2 * sin s * cos s) ^ 2 = 4 * (sin s ^ 2 * (1 - sin s ^ 2)) := by
      rw [← cos_sq']; ring
    rw [e]; nlinarith

/-! ### The table for `LHH` -/

/-- the four entries of the `HH` columns and the four of the `HL` columns, by multiplication -/
theorem LHH_table :
    ((2.66 : ℝ) * 1.056 * 0.944 * 0.532 - 1.18 * 0.847 < 0.45 ∧
      (2.66 : ℝ) * 1.056 * 0.944 * 0.714 - 1.18 * 0.70 < 1.10 ∧
      (0.79 : ℝ) < 2.66 * 0.965 * 0.527 * 0.922 - 1.18 * 0.387 ∧
      (1.25 : ℝ) < 2.66 * 0.965 * 0.725 * 0.922 - 1.18 * 0.387) ∧
    ((2.312 : ℝ) * 0.161 * 0.795 + 0.086 * (4 * 0.532) < 0.49 ∧
      (2.312 : ℝ) * 0.375 * 0.70 + 0.086 * (4 * 0.714) < 0.94 ∧
      (0.53 : ℝ) < 2.12 * 0.40 * 0.63 ∧ (1.44 : ℝ) < 2.12 * 1.09 * 0.63) ∧
    (1.44 : ℝ) < 2.46 * (0.63 * 0.922 / 0.815 ^ 2) ∧
    (0.45 : ℝ) < 0.53 ∧ (0.49 : ℝ) < 0.79 ∧ (1.10 : ℝ) < 1.44 ∧ (0.94 : ℝ) < 1.25 ∧
      (0.49 : ℝ) < 0.53 ∧ (0.94 : ℝ) < 1.44 := by norm_num

/-- the `HL` bounds: `|J₀(-s)| ≤ 4 sin 2s`, `J₀(y) ≥ .63(.922)/.815²` -/
theorem J0_bounds {h s y w : ℝ} (h63 : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s)
    (hc : IsComp (-s) y w) (ty : circT h y ≤ 0.63) (tw : circT h w ≤ 0.63) :
    h * sin (2 * s) / circS h (-s) ^ 2 ≤ 4 * sin (2 * s) ∧
    0.63 * 0.922 / 0.815 ^ 2 ≤ h * sin (2 * y) / circS h y ^ 2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := neg_facts h63 h1 s0 hc ty tw
  obtain ⟨p0, _⟩ := pp h63 h1
  have h0 : 0 < h := by linarith
  constructor
  · have := curvJ0_le h63 h1 f6
    rw [curvJ0] at this
    have e : circS h (-s) = circS h s := by unfold circS; rw [sin_neg]; ring
    rw [e]
    refine le_of_mul_le_mul_left (a := 1 - h ^ 2) ?_ p0
    calc _ = h * ((1 - h ^ 2) * sin (2 * s)) / circS h s ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have S0 := circS_pos h0 h1 y
    have S1 := circS_le ty
    gcongr

/-- the four tests of `J_{1/3}/h`, strictly as printed -/
theorem third_tests : curvJ (1/3) 0.63 0.28 / (1 - 0.63 ^ 2) / 0.63 < 0.161 ∧
    curvJ (1/3) 0.63 0.398 / (1 - 0.63 ^ 2) / 0.63 < 0.375 ∧
    0.40 < curvJ (1/3) 0.795 0.586 / (1 - 0.795 ^ 2) / 0.795 ∧
    1.09 < curvJ (1/3) 0.70 0.83 / (1 - 0.70 ^ 2) / 0.70 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold curvJ circB circS <;> num_bound

/-! ### Verification of (S7a) -/

private theorem f_core {h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) :
    ∃ T : ℝ, T = tan x / h ∧ 0 < T ∧ T ^ 2 = (1 + (1-h^2)/h^2) * sin x ^ 2 / (1 - sin x ^ 2) ∧
      3 / (3 + (1 + (1-h^2)/h^2) * sin x ^ 2 / (1 - sin x ^ 2)) ≤ arctan T / T ∧
      arctan T / T ≤ 1 - (1 + (1-h^2)/h^2) * sin x ^ 2 / (1 - sin x ^ 2) /
        (3 * (1 + (1 + (1-h^2)/h^2) * sin x ^ 2 / (1 - sin x ^ 2))) ∧
      curvJ (1/4) h x = Rq h * ((1-h^2) * sin (2*x)) *
        ((2 - Lcoef ((1-h^2)/h^2) (sin x^2) * (arctan T / T))
          / (1 + (1-h^2)/h^2 * sin x^2)^(7/4:ℝ)) := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, x1⟩
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi x0 (by linarith [pi_pos])
  set s := sin x with hsd
  set c := cos x with hcd
  have hsc : s^2 + c^2 = 1 := sin_sq_add_cos_sq x
  have hz : 1 - s^2 = c^2 := by linarith
  have hXe : 1 + (1-h^2)/h^2 * s^2 = (h^2 + (1-h^2)*s^2)/h^2 := by field_simp
  have hS : 0 < h^2 + (1-h^2)*s^2 := by nlinarith [mul_pos (pow_pos h0 2) (pow_pos hc 2), pow_pos hs 2]
  have hX : 0 < 1 + (1-h^2)/h^2 * s^2 := by rw [hXe]; positivity
  set X := 1 + (1-h^2)/h^2 * s^2 with hXd
  have hSX : h^2 + (1-h^2)*s^2 = h^2 * X := by rw [hXe]; field_simp
  have hT : 0 < s / c / h := by positivity
  set T := s / c / h with hTd
  have hV : T^2 = (1 + (1-h^2)/h^2) * s^2 / (1 - s^2) := by
    rw [hz, hTd]; field_simp; ring
  have hη := eta_eq hT
  refine ⟨T, ?_, hT, hV, ?_, ?_, ?_⟩
  · rw [hTd, tan_eq_sin_div_cos]
  · rw [← hη, hV]; exact eta_lower (by rw [← hV]; positivity)
  · rw [← hη, hV]; exact eta_upper (by rw [← hV]; positivity)
  · have hB : circB h x = T * (arctan T / T) := by
      rw [circB, tan_eq_sin_div_cos, mul_div_cancel₀ _ hT.ne']
    have hc2 : cos (2*x) = 1 - 2*s^2 := by
      rw [cos_two_mul]; rw [← hcd]; linarith
    have hs2 : sin (2*x) = 2*s*c := sin_two_mul x
    have hCS : circS h x = h^2 * X := hSX
    generalize arctan T / T = η at *
    have hpw : (2 * circS h x) ^ (1/4:ℝ) = 2^(1/4:ℝ) * h^(1/2:ℝ) * X^(1/4:ℝ) := by
      rw [hCS, mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) hX.le,
        ← rpow_natCast h 2, ← rpow_mul h0.le]; norm_num; ring
    have hh : h^(5/2:ℝ) = h^2 * h^(1/2:ℝ) := by
      rw [← rpow_natCast h 2, ← rpow_add h0]; norm_num
    have hk : h^(1/2:ℝ) * h^(1/2:ℝ) = h := by rw [← rpow_add h0]; norm_num
    have hk0 : 0 < h^(1/2:ℝ) := by positivity
    have hY4 : X^(1/4:ℝ) * (X^(1/4:ℝ))^3 = X := by
      rw [← pow_succ', ← rpow_natCast, ← rpow_mul hX.le]; norm_num
    have hY0 : 0 < X^(1/4:ℝ) := by positivity
    have h74 : X^(7/4:ℝ) = X * (X^(1/4:ℝ))^3 := by
      rw [← rpow_natCast, ← rpow_mul hX.le]
      nth_rewrite 2 [← rpow_one X]
      rw [← rpow_add hX]; norm_num
    have hLc : Lcoef ((1-h^2)/h^2) (s^2) = (3*(1-s^2) - (1+s^2)*X)/(2*(1-s^2)) := by
      rw [Lcoef, ← hXd, hz]; field_simp
    rw [h74, hLc]
    unfold curvJ Rq
    rw [hpw, hh, hB, hc2, hs2, hCS]
    generalize X^(1/4:ℝ) = Y at *
    generalize h^(1/2:ℝ) = k at *
    generalize (2:ℝ)^(1/4:ℝ) = g at *
    have hp : (1-h^2) * s^2 = h^2 * (X - 1) := by linarith
    have h1 : (1 - 2 * (1/4:ℝ)) * h * ((1-h^2) * (2*s*c)) -
        1/4 * (h^2*X*(2*(1-h^2)*(1-2*s^2)) - (1-1/4)*((1-h^2)*(2*s*c))^2) * (T*η)
        = h*(1-h^2)*s*c/2 * (2 - (3*(1-s^2) - (1+s^2)*X)/(2*(1-s^2)) * η) := by
      have e : ((1-h^2)*(2*s*c))^2 = 4*(1-h^2)*c^2*(h^2*(X-1)) := by rw [← hp]; ring
      rw [e, hTd, hz]
      field_simp
      rw [← hz]
      ring
    rw [h1]
    have h2 : g*k*Y/(h^2*X)^2 * (h*(1-h^2)*s*c/2) = g/(4*(h^2*k)) * ((1-h^2)*(2*s*c)) / (X*Y^3) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (4*h^3*g*(1-h^2)*s*c*X/2) * (k*k) * hY4 + (2*h^3*g*(1-h^2)*s*c*X^2) * hk
    rw [← mul_assoc, h2]
    ring

/-- `f = X^{-7/4}(2 - Lη)`, `η = arctan √V/√V`, with the two bounds for `η` -/
theorem f_formula {h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) :
    let a := (1 - h ^ 2) / h ^ 2
    let z := sin x ^ 2
    let V := (1 + a) * z / (1 - z)
    √V = tan x / h ∧ 3 / (3 + V) ≤ arctan √V / √V ∧ arctan √V / √V ≤ 1 - V / (3 * (1 + V)) ∧
    curvJ (1/4) h x = (1 - h ^ 2) * (Rq h * sin (2 * x) *
      ((1 + a * z) ^ (-(7 / 4) : ℝ) * (2 - (3 / 2 - (1 + z) * (1 + a * z) / (2 * (1 - z))) *
        (arctan √V / √V)))) := by
  intro a z V
  obtain ⟨T, t1, t0, t2, t3, t4, t5⟩ := f_core h0 x0 x1
  have eV : √V = T := by
    have : V = T ^ 2 := t2.symm
    rw [this, sqrt_sq t0.le]
  have X0 : 0 ≤ 1 + a * z := by
    have : 1 + a * z = circS h x / h ^ 2 := by simp only [a, z, circS]; field_simp
    rw [this, circS_eq]; positivity
  rw [eV]
  refine ⟨t1, t3, t4, ?_⟩
  rw [t5, rpow_neg X0]
  simp only [Lcoef, a, z]
  ring

/-- `(21/16)(1+.228)^{-1/4} > 1.2`; `.70(1.52) = 1.064`; `.15(1.52) = .228`; `.387² < .15` -/
theorem taylor_numbers : (1.2 : ℝ) < 21 / 16 * (1 + 0.228) ^ (-(1 / 4) : ℝ) ∧
    (0.70 : ℝ) * 1.52 = 1.064 ∧ (0.15 : ℝ) * 1.52 = 0.228 ∧ (0.387 : ℝ) ^ 2 < 0.15 ∧
    1 / 0.63 ^ 2 - 1 < (1.52 : ℝ) := ⟨taylor_const, by norm_num, by norm_num, by norm_num, by norm_num⟩

end KeplerHand.Ch3Printed
