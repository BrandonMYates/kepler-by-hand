module

public import KeplerHand.Ch2B.Final
public import KeplerHand.Ch2B.Printed
public import KeplerHand.Ch2Switch

/-! Section 2.6, "Quadratic gain", line by line, and (2.11) as printed.
Coverage list: coverage/Sec02-5-6.md. -/

@[expose] public section

open Real
namespace KeplerHand.Ch2B.Printed
open KeplerHand.Ch2 Lab

/-! ### The table `S`, `d_0`, `C` -/

/-- `c_0 = 1/6 - .045 S²` -/
noncomputable def c0 (S : ℝ) : ℝ := 1 / 6 - 0.045 * S ^ 2

theorem d0_row : 0.894 ≤ sin 0.81 / 0.81 ∧ 0.948 ≤ sin 0.56 / 0.56 ∧ 0.914 ≤ sin 0.725 / 0.725 ∧
    0.943 ≤ sin 0.589 / 0.589 := by
  have k : ∀ S d : ℝ, 0 < S → SinLow S d → d ≤ sin S / S := fun S d hS h => by
    rw [le_div_iff₀ hS]; exact le_trans h (sin_lo7 hS.le)
  exact ⟨k _ _ (by norm_num) tab_81.2.2.2.2.1, k _ _ (by norm_num) tab_56.2.2.2.2.1,
    k _ _ (by norm_num) tab_725.2.2.2.2.1, k _ _ (by norm_num) tab_589.2.2.2.2.1⟩

/-- the check for `L ≤ 0` at `u = 0` and `u = .354 S`, both columns -/
theorem check_neg : ∀ p ∈ [((0.81:ℝ), (0.894:ℝ), (0.122:ℝ)), (0.56, 0.948, 0.1446)],
    ∀ u ∈ [0, 0.354 * p.1], p.2.2 * (1 + u / 2) ^ 2 ≤ p.2.1 * (c0 p.1 + 2 * p.2.1 * u / 9) := by
  unfold c0; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num
/-- the check for `L > 0` -/
theorem check_pos : ∀ p ∈ [((0.725:ℝ), (0.914:ℝ), (0.1005:ℝ)), (0.589, 0.943, 0.120)],
    ∀ u ∈ [0, 0.354 * p.1], p.2.2 * (1 - 0.46 * u) ^ 2 ≤ p.2.1 * (c0 p.1 - 2 * u / 9) := by
  unfold c0; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

section
variable {X Y t : ℝ}

/-- `|L|/s ≤ 1 + u/2`, `u = r s`, for `L ≤ 0` -/
theorem L_neg_ratio (h : Setup X Y t) (hB : 0 < sgnAng t X Y) (hs : sgnAng t X Y ≤ 0.81) :
    |ang t X Y - ang (X + Y - 1) X Y| / sgnAng t X Y ≤ 1 + rr X Y * sgnAng t X Y / 2 := by
  have hr := h.rr_pos
  have hz := h.sin_small (B := sgnAng t X Y) (by rw [abs_of_pos hB]; exact hs)
  rw [abs_of_pos hB] at hz
  have a := IA_half hr.le hB.le hs hz.1 hz.2
  have b := IA_nonneg hr.le hB.le (by norm_num at *; linarith)
  rw [h.L_eq, div_le_iff₀ hB, abs_of_nonpos (by linarith)]
  nlinarith

/-- `A ≥ .97 r (1 - cos s) ≥ .46 r s²` for `s ≤ .725` -/
theorem A_ge {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ^ 2 ≤ 1 / 8) (hs : 0 ≤ s) (hs1 : s ≤ 0.725) :
    0.97 * r * (1 - cos s) ≤ IA r s ∧ 0.46 * r * s ^ 2 ≤ 0.97 * r * (1 - cos s) := by
  have hpi := pi_gt_three
  constructor
  · have d : ∀ x, HasDerivAt (fun x => IA r x - 0.97 * r * (1 - cos x))
        (kA r x - 0.97 * r * (sin x)) x := fun x =>
      ((IA_deriv r x).sub (((hasDerivAt_cos x).const_sub 1).const_mul (0.97 * r))).congr_deriv
        (by simp)
    have := mono_up hs (fun x _ => d x) (fun x hx => by
      have h1 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by norm_num at *; linarith [hx.2])
      have h2 : sin x ≤ 0.6634 := by
        have a := sin_hi5 (x := 0.725) (by norm_num)
        have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by norm_num at *; linarith)
          (hx.2.trans hs1)
        norm_num at a ⊢; linarith
      have h3 : (r * sin x) ^ 2 ≤ 0.0551 := by
        rw [mul_pow]
        have : sin x ^ 2 ≤ 0.6634 ^ 2 := pow_le_pow_left₀ h1 h2 2
        nlinarith [mul_le_mul hr1 this (sq_nonneg _) (by norm_num)]
      have h4 : √(1 + (r * sin x) ^ 2) ≤ 1.0275 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num at *; linarith⟩
      have hy : 0 ≤ r * sin x := mul_nonneg hr h1
      have : 0.97 * (r * sin x) ≤ kA r x := by
        unfold kA; rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h4 hy]
      linarith)
    simp [IA] at this
    unfold IA; linarith
  · have hc : 0.4744 * s ^ 2 ≤ 1 - cos s := by
      have := cos_hi4 hs
      have : s ^ 2 ≤ 0.525625 := by norm_num at *; nlinarith
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 this)]
    have := mul_le_mul_of_nonneg_left hc hr
    have h0 := mul_nonneg hr (sq_nonneg s)
    norm_num at *; linarith

/-- `L/s ≤ 1 - .46u` for `L > 0`, `s = -B` -/
theorem L_pos_ratio (h : Setup X Y t) (hB : sgnAng t X Y < 0) (hs : -0.725 ≤ sgnAng t X Y) :
    (ang t X Y - ang (X + Y - 1) X Y) / (-sgnAng t X Y) ≤ 1 - 0.46 * (rr X Y * (-sgnAng t X Y)) := by
  have hr := h.rr_pos
  have a := IA_ge hr.le h.rr_le (s := -sgnAng t X Y) (by linarith) (by linarith)
  rw [IA_neg] at a
  rw [h.L_eq, div_le_iff₀ (by linarith)]
  nlinarith

/-- `J_{1/3} ≥ W^{1/3} r C L²`, `L ≤ 0`, the two columns -/
theorem J_neg (h : Setup X Y t) (hB : 0 ≤ sgnAng t X Y) :
    (sgnAng t X Y ≤ 0.81 → (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) *
      (rr X Y * 0.122 * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
        (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y)) ∧
    (sgnAng t X Y ≤ 0.56 → (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) *
      (rr X Y * 0.1446 * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
        (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y)) :=
  ⟨h.gain_L_neg tab_81 hB, h.gain_L_neg tab_56 hB⟩
/-- `L ≥ 0`, the two columns -/
theorem J_pos (h : Setup X Y t) (hB : sgnAng t X Y ≤ 0) :
    (-0.725 ≤ sgnAng t X Y → (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) *
      (rr X Y * 0.1005 * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
        (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y)) ∧
    (-0.589 ≤ sgnAng t X Y → (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) *
      (rr X Y * 0.120 * (ang t X Y - ang (X + Y - 1) X Y) ^ 2) ≤ (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y +
        (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * (ang t X Y - ang (X + Y - 1) X Y)) :=
  ⟨h.gain_L_pos tab_725 hB, h.gain_L_pos tab_589 hB⟩

/-! ### The transfer term as the printed integral -/

/-- `t(x)`: the dot at `Z = Z_0 + x`, by the cosine rule -/
noncomputable def tx (X Y x : ℝ) : ℝ :=
  X * Y + √(1 - X ^ 2) * √(1 - Y ^ 2) * cos (ang (X + Y - 1) X Y + x)

theorem tx_at (h : Setup X Y t) {s : ℝ} (hs : s ∈ Set.uIcc (X + Y - 1) t) :
    tx X Y (ang s X Y - ang (X + Y - 1) X Y) = s := by
  have T := h.tri hs
  unfold tx
  rw [add_sub_cancel, cosAng _ _ _ T]
  have h1 := Real.sqrt_pos.2 T.sq₂
  have h2 := Real.sqrt_pos.2 T.sq₃
  field_simp; ring

/-- `t'(x) = -H(t(x))`, and `t(x)` stays between `v` and `t` -/
theorem tx_facts (h : Setup X Y t) {x : ℝ}
    (hx : x ∈ Set.uIcc 0 (ang t X Y - ang (X + Y - 1) X Y)) :
    HasDerivAt (tx X Y) (-√(gramD (tx X Y x) X Y)) x ∧ tx X Y x ∈ Set.uIcc (X + Y - 1) t ∧
      ang (tx X Y x) X Y - ang (X + Y - 1) X Y = x := by
  have T0 := h.tri (Set.left_mem_uIcc (a := X + Y - 1) (b := t))
  have T1 := h.tri (Set.right_mem_uIcc (a := X + Y - 1) (b := t))
  have r0 := angRange _ _ _ T0
  have r1 := angRange _ _ _ T1
  have hz : ang (X + Y - 1) X Y + x ∈ Set.uIcc (ang (X + Y - 1) X Y) (ang t X Y) := by
    rcases Set.mem_uIcc.1 hx with ⟨a, b⟩ | ⟨a, b⟩
    · exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  have hz' : 0 < ang (X + Y - 1) X Y + x ∧ ang (X + Y - 1) X Y + x < π := by
    rcases Set.mem_uIcc.1 hz with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith [r0.1, r0.2, r1.1, r1.2]
  obtain ⟨T, eA, eD⟩ := cosineRule X Y (ang (X + Y - 1) X Y + x)
    (abs_lt.2 ⟨T0.lo₂, T0.hi₂⟩) (abs_lt.2 ⟨T0.lo₃, T0.hi₃⟩) hz'.1 hz'.2
  change TriDots (tx X Y x) X Y at T
  change ang (tx X Y x) X Y = _ at eA
  change √(gramD (tx X Y x) X Y) = _ at eD
  refine ⟨?_, ?_, by rw [eA]; ring⟩
  · have := (((hasDerivAt_id x).const_add (ang (X + Y - 1) X Y)).cos.const_mul
      (√(1 - X ^ 2) * √(1 - Y ^ 2))).const_add (X * Y)
    refine this.congr_deriv ?_
    rw [eD]; simp only [id]; ring
  · -- the angle is strictly monotone in the dot
    have mono : ∀ p q, TriDots p X Y → TriDots q X Y → ang p X Y ≤ ang q X Y → q ≤ p := by
      intro p q Tp Tq hpq
      have c := cos_le_cos_of_nonneg_of_le_pi (angRange _ _ _ Tp).1.le (angRange _ _ _ Tq).2.le hpq
      rw [cosAng _ _ _ Tp, cosAng _ _ _ Tq] at c
      have pp : 0 < √(1 - X ^ 2) * √(1 - Y ^ 2) :=
        mul_pos (Real.sqrt_pos.2 Tp.sq₂) (Real.sqrt_pos.2 Tp.sq₃)
      rw [div_le_div_iff_of_pos_right pp] at c; linarith
    rw [← eA] at hz
    rcases Set.mem_uIcc.1 hz with ⟨a, b⟩ | ⟨a, b⟩
    · exact Set.mem_uIcc.2 (Or.inr ⟨mono _ _ T T1 b |>.trans' le_rfl, mono _ _ T0 T a⟩)
    · exact Set.mem_uIcc.2 (Or.inl ⟨mono _ _ T T0 b, mono _ _ T1 T a⟩)

/-- the skew part is `-q_* ∫₀^L (t(x)-v)/(1-t(x)) dx` -/
theorem skew_integral (h : Setup X Y t) {q : ℝ} (hq : Y - X = q * (1 - (X + Y - 1))) :
    ((ang X Y t - ang Y t X) - (ang X Y (X + Y - 1) - ang Y (X + Y - 1) X))
      + q * (ang t X Y - ang (X + Y - 1) X Y) =
    -(q * ∫ x in (0:ℝ)..(ang t X Y - ang (X + Y - 1) X Y),
      (tx X Y x - (X + Y - 1)) / (1 - tx X Y x)) := by
  set L := ang t X Y - ang (X + Y - 1) X Y with hL
  have hd : ∀ x ∈ Set.uIcc 0 L, HasDerivAt
      (fun x => -((ang X Y (tx X Y x) - ang Y (tx X Y x) X) + q * x))
      (q * ((tx X Y x - (X + Y - 1)) / (1 - tx X Y x))) x := by
    intro x hx
    obtain ⟨d, m, -⟩ := tx_facts h hx
    have T := h.tri m
    have h0 := (h.sqrtD m).1
    have h1 : 0 < 1 - tx X Y x := by linarith [T.hi₁]
    refine (((h.dA m).comp x d).add ((hasDerivAt_id x).const_mul q)).neg.congr_deriv ?_
    rw [hq]; field_simp; ring
  have hc : ContinuousOn (fun x => q * ((tx X Y x - (X + Y - 1)) / (1 - tx X Y x))) (Set.uIcc 0 L) := by
    have c : Continuous (tx X Y) := by unfold tx; fun_prop
    refine continuousOn_const.mul ((c.continuousOn.sub continuousOn_const).div
      (continuousOn_const.sub c.continuousOn) fun x hx => ?_)
    have := (h.tri (tx_facts h hx).2.1).hi₁
    exact (by linarith : 0 < 1 - tx X Y x).ne'
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]
  have e1 : tx X Y L = t := tx_at h Set.right_mem_uIcc
  have e0 : tx X Y 0 = X + Y - 1 := by simpa using tx_at h (Set.left_mem_uIcc (a := X + Y - 1) (b := t))
  simp only [e1, e0]; ring

/-- the integral is nonpositive on both sides of zero -/
theorem integral_nonpos (h : Setup X Y t) :
    ∫ x in (0:ℝ)..(ang t X Y - ang (X + Y - 1) X Y), (tx X Y x - (X + Y - 1)) / (1 - tx X Y x) ≤ 0 := by
  rcases le_total (X + Y - 1) t with ht | ht
  · have hL : ang t X Y - ang (X + Y - 1) X Y ≤ 0 := by linarith [angAntitone _ _ X Y ht]
    rw [intervalIntegral.integral_symm, neg_nonpos]
    refine intervalIntegral.integral_nonneg hL fun x hx => ?_
    have m := (tx_facts h (x := x) (by rw [Set.uIcc_of_ge hL]; exact hx)).2.1
    have := (h.tri m).hi₁
    rw [Set.uIcc_of_le ht] at m
    exact div_nonneg (by linarith [m.1]) (by linarith)
  · have hL : 0 ≤ ang t X Y - ang (X + Y - 1) X Y := by linarith [angAntitone _ _ X Y ht]
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hL fun x hx => ?_
    have m := (tx_facts h (x := x) (by rw [Set.uIcc_of_le hL]; exact hx)).2.1
    have := (h.tri m).hi₁
    rw [Set.uIcc_of_ge ht] at m
    rw [neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [m.2]) (by linarith)

/-- the displayed formula for `R - R(v) - σL`, before the switch -/
theorem R_minus (h : Setup X Y t) {i j k : Lab} {a b c q : ℝ}
    (hq : Y - X = q * (1 - (X + Y - 1))) (hB : sgnAng (X + Y - 1) X Y = 0)
    (h1 : Cedge k i c a X = 0) (h2 : Cedge i j a b Y = 0)
    (hC : Cedge j k b c t = W j b + W k c - lam j k b c * (1 + t) ^ (1 / 3 : ℝ)) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let δ := (W j b - W k c) / 2
    let σ := W i a + (W j b + W k c) / 2 - lam j k b c * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) - δ * q
    R i j k a b c t X Y - R i j k a b c (X + Y - 1) X Y - σ * L =
      lam j k b c * ((1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y + (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) * L)
        - δ * q * ∫ x in (0:ℝ)..L, (tx X Y x - (X + Y - 1)) / (1 - tx X Y x) := by
  intro L δ σ
  have e1 := R_formula i j k a b c t X Y h1 h2
  have e2 := R_formula i j k a b c (X + Y - 1) X Y h1 h2
  have e3 := skew_integral h hq
  simp only at e1 e2
  rw [e1, e2, hC, hB]
  simp only [σ, δ, L]
  linear_combination ((W j b - W k c) / 2) * e3

/-! ### The constants in `Q` -/

/-- `H(v) = 2 W r ≥ .544` -/
theorem Hv (h : Setup X Y t) (hv : X + Y - 1 ≤ 0.316)
    (hP : (1 - (X + Y - 1)) ^ 2 - 0.0169 ≤ 4 * ((1 - X) * (1 - Y))) :
    √(gramD (X + Y - 1) X Y) = 2 * (1 + (X + Y - 1)) * rr X Y ∧ 0.544 ≤ √(gramD (X + Y - 1) X Y) :=
  ⟨h.H_eq, h.H_ge hv hP⟩

/-- `v < XY` -/
theorem v_lt_XY (h : Setup X Y t) : X + Y - 1 < X * Y := by have := h.P; nlinarith
/-- `H(v) ≤ 1/√2` -/
theorem Hv_le (h : Setup X Y t) : √(gramD (X + Y - 1) X Y) ≤ 1 / √2 := by
  refine le_of_sq (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (h.tri Set.left_mem_uIcc).pos.le, gram_at]
  have h0 := h.v0
  have h1 := h.v1
  have h2 : (1 - X) * (1 - Y) ≤ (1 - (X + Y - 1)) ^ 2 / 4 := by nlinarith [sq_nonneg (X - Y)]
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + (X + Y - 1))
  have h4 : (1 - (X + Y - 1)) ^ 2 * (1 + (X + Y - 1)) ≤ 1 := by
    generalize X + Y - 1 = v at *
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1.le), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1.le)]
  norm_num; linarith
end

/-- `arctan (tan(.501)/.63) < .725` -/
theorem cap_725 : arctan (tan 0.501 / 0.63) < 0.725 := by
  have hp := pi_gt_three
  have a := (atan_of_chk (S := 1000000000) (n := 5477) (d := 10000) (a := 501) (b := 1000)
    (e := 1000) (by norm_num) (by decide +kernel)).1
  have b := (atan_of_chk (S := 1000000000) (n := 87) (d := 100) (a := 0) (b := 7249)
    (e := 10000) (by norm_num) (by decide +kernel)).2
  have t1 : tan 0.501 ≤ 0.5477 := by
    by_contra hc
    have := arctan_strictMono (not_le.1 hc)
    rw [arctan_tan (by norm_num at *; linarith) (by norm_num at *; linarith)] at this
    norm_num at *; linarith
  have t2 : tan 0.501 / 0.63 ≤ 0.87 := by rw [div_le_iff₀ (by norm_num)]; norm_num at *; linarith
  have k : arctan (tan 0.501 / 0.63) ≤ arctan 0.87 := arctan_strictMono.monotone t2
  refine k.trans_lt ?_
  norm_num at b ⊢; linarith

/-- `0 ≤ δ ≤ .1202` on `HL` -/
theorem delta_HL {b c : ℝ} (hb : b ≤ 0.26) (hc : 0 ≤ c) : (W H b - W L c) / 2 ≤ 0.1202 := by
  simp only [W, wt, sl]; norm_num at *; linarith
/-- `-δ q_* ≤ .0181` on `HL`, as `0 ≤ δ ≤ .1202` and `|q_*| ≤ .15` -/
theorem Dstar_HL {a b c : ℝ} (h : Lifts a b c) : -((W H b - W L c) / 2 * qst a b c) ≤ 0.0181 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := refBounds a b c h
  obtain ⟨-, -, hb, hb', hc, hc', -⟩ := h
  have d1 := delta_HL hb' hc
  have d0 : 0 ≤ (W H b - W L c) / 2 := by simp only [W, wt, sl]; norm_num at *; linarith
  have q := (abs_le.1 (h1.trans h2)).1
  have k1 := mul_le_mul_of_nonneg_left (by linarith : -qst a b c ≤ 0.15) d0
  norm_num at *; linarith

/-- `-δ q_* ≤ .23(1-c)c/(2-c) ≤ .0255` on `FL` when `c > b` -/
theorem Dstar_FL {a b c : ℝ} (h : Lifts a b c) (hcb : b < c) :
    -((W F b - W L c) / 2 * qst a b c) ≤ 0.23 * (1 - c) * c / (2 - c) ∧
      0.23 * (1 - c) * c / (2 - c) ≤ 0.0255 := by
  obtain ⟨-, -, -, -, -, -, h1, -, -, -, h5⟩ := refBounds a b c h
  obtain ⟨-, -, hb, hb', hc, hc', -⟩ := h
  have q0 := h5 hcb.le
  have hb2 : b ≤ 0.26 := hb'
  have p1 : 0 < 2 - c := by norm_num at *; linarith
  have hy : 0 < 2 * (1 - (b + c) / 2) := by norm_num at *; linarith
  have k1 : |qq b c| = (c - b) / (2 * (1 - (b + c) / 2)) := by
    unfold qq
    rw [abs_div, abs_of_pos hy, abs_of_nonpos (by linarith)]; congr 1; ring
  have k2 : (c - b) / (2 * (1 - (b + c) / 2)) ≤ c / (2 - c) := by
    rw [div_le_div_iff₀ hy p1]; norm_num at *; nlinarith
  have k3 : -qst a b c ≤ c / (2 - c) := by
    rw [← abs_of_nonpos q0]; exact h1.trans (k1.trans_le k2)
  have p2 : 0 ≤ 0.23 * (1 - c) := by norm_num at *; linarith
  constructor
  · have := mul_le_mul_of_nonneg_left k3 p2
    have e : (W F b - W L c) / 2 = 0.23 * (1 - c) := by simp only [W, wt, sl]; norm_num; ring
    rw [e]
    calc _ = 0.23 * (1 - c) * -qst a b c := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · rw [div_le_iff₀ p1]; norm_num at *; nlinarith

/-- `l² = W^{2/3}` and `λ/l² > 1.55` on `HL` -/
theorem lam_l2_HL {b c v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 0.26) (hc : 0 ≤ c) (hv : 0 ≤ v) (hv' : v ≤ 0.316) :
    1.55 < lam H L b c / ((1 + v) ^ (1 / 3 : ℝ)) ^ 2 := by
  have h0 : 0 < 1 + v := by linarith
  have h1 := lam_HL hb hb' hc
  have hl : 0 < (1 + v) ^ (1 / 3 : ℝ) := by positivity
  have hl1 : (1 + v) ^ (1 / 3 : ℝ) ≤ 1.0959 := by
    refine cube_le (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num at *; linarith
  rw [lt_div_iff₀ (by positivity)]
  norm_num at *; nlinarith

theorem lam_l2_aux {N Y V v : ℝ} (hN : 2.212 ≤ N) (hY0 : 0 ≤ Y) (hY : Y ≤ 0.26) (hv : 0 ≤ v)
    (hV : V = v) (hv' : v ≤ 0.316) :
    2.212 / (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤
      N / (1 + Y) ^ (1 / 3 : ℝ) / ((1 + V) ^ (1 / 3 : ℝ)) ^ 2 := by
  subst hV
  have h0 : 0 < 1 + V := by linarith
  have h1 : 0 < 1 + Y := by linarith
  have e : (1 + Y) ^ (1 / 3 : ℝ) * ((1 + V) ^ (1 / 3 : ℝ)) ^ 2 =
      ((1 + Y) * (1 + V) ^ 2) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow h1.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]; norm_num
  rw [div_div, e]
  have m : (1 + Y) * (1 + V) ^ 2 ≤ 1.26 * 1.316 ^ 2 := by
    apply mul_le_mul (by norm_num at *; linarith) _ (by positivity) (by norm_num)
    exact pow_le_pow_left₀ h0.le (by norm_num at *; linarith) 2
  exact div_le_div₀ (by linarith) hN (by positivity) (Real.rpow_le_rpow (by positivity) m (by norm_num))

/-- `λ/l² ≥ 2.212/(1.26·1.316²)^{1/3} > 1.70` on `HH` and `FL` -/
theorem lam_l2_HH_FL {b c v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 0.26) (hc : 0 ≤ c) (hc' : c ≤ 0.26)
    (hv : 0 ≤ v) (hv' : v ≤ 0.316) :
    2.212 / (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤ lam H H b c / ((1 + v) ^ (1 / 3 : ℝ)) ^ 2 ∧
    2.212 / (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤ lam F L b c / ((1 + v) ^ (1 / 3 : ℝ)) ^ 2 ∧
    1.70 < 2.212 / (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hy : 0 ≤ (b + c) / 2 := by linarith
  have hy' : (b + c) / 2 ≤ 0.26 := by norm_num at *; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [lam]
    exact lam_l2_aux (by linarith) hy hy' hv rfl hv'
  · simp only [lam]
    exact lam_l2_aux (by linarith) hy hy' hv rfl hv'
  · have h : (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.301 := by
      refine cube_le (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by positivity)]
    calc (1.70:ℝ) * (1.26 * 1.316 ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.70 * 1.301 :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ < 2.212 := by norm_num

/-- "Substitution proves (2.11)": the six entries of the table, `Q = (λ/l²)(H(v)/2)C - D_*H_*/(2m)` -/
theorem Q_table :
    Qpos H L ≤ 1.55 * (0.544 / 2) * 0.1005 - 0.0181 * 0.708 / (2 * 0.684) ∧
    Qpos H H ≤ 1.70 * (0.544 / 2) * 0.1005 ∧
    Qpos F L ≤ 1.70 * (0.544 / 2) * 0.1005 - 0.0255 * 0.708 / (2 * 0.684) ∧
    Qneg H L ≤ 1.55 * (0.544 / 2) * 0.122 - 0.0181 * 0.75 / (2 * 0.40) ∧
    Qneg H H ≤ 1.70 * (0.544 / 2) * 0.122 ∧
    Qneg F L ≤ 1.70 * (0.544 / 2) * 0.122 - 0.0255 * 0.75 / (2 * 0.32) := by
  simp only [Qpos, Qneg]; norm_num

/-! ### (2.11) as printed -/

/-- the labels of the free edge -/
def Pair (j k : Lab) : Prop := (j = L ∧ k = L) ∨ (j = H ∧ k = L) ∨ (j = H ∧ k = H) ∨ (j = F ∧ k = L)

theorem facts {a b c t : ℝ} (hL : Lifts a b c) (ht : -1 < t) (ht1 : t < 1)
    (hD : 0 < gramD t (ct c a) (ct a b))
    (hH : t ≤ vv a b c → HeightGe 0.63 t (ct c a) (ct a b)) :
    Facts (ct c a) (ct a b) t b c (qst a b c) := by
  obtain ⟨v1, v2, v3, v4, d1, d2, q1, q2, -⟩ := refBounds a b c hL
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := id hL
  have X0 := Ch2C.ct_ge hc ha hc' ha'
  have Y0 := Ch2C.ct_ge ha hb ha' hb'
  have X1 : ct c a < 1 := by have := Ch2C.ct_le hc hc' ha ha'; norm_num at *; linarith
  have Y1 : ct a b < 1 := by have := Ch2C.ct_le ha ha' hb hb'; norm_num at *; linarith
  have hv0 : 0 ≤ vv a b c := by linarith
  have hv1 : vv a b c ≤ 0.316 := by linarith
  have hR := refAngles sgnArctan (X := ct c a) (Y := ct a b) (by linarith) X1 (by linarith) Y1
    hv0 hv1 (by have := q1.trans q2; unfold qst vv at this; exact this)
  have h1v : 0 < 1 - vv a b c := by norm_num at *; linarith
  have hq : ct a b - ct c a = qst a b c * (1 - (ct c a + ct a b - 1)) := by
    unfold qst vv; rw [div_mul_cancel₀]; unfold vv at h1v; exact h1v.ne'
  have e4 : 4 * ((1 - ct c a) * (1 - ct a b)) =
      (1 - (ct c a + ct a b - 1)) ^ 2 - (ct a b - ct c a) ^ 2 := by ring
  have hd1 : (ct a b - ct c a) ^ 2 ≤ 0.0169 := by
    have := sq_le_sq' (abs_le.1 d2).1 (abs_le.1 d2).2; norm_num at *; linarith
  have hd2 : (ct a b - ct c a) ^ 2 ≤ (ct c a + ct a b - 1) ^ 2 :=
    sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2
  exact ⟨⟨by linarith, X1, by linarith, Y1, hv0, ht, ht1, hD⟩, hR.2.1, hq, hv1, by rw [e4]; linarith,
    by rw [e4]; linarith, by linarith, by linarith, fun h => dispUpper a b c t hL ht h (hH h),
    fun h => negCap a b c t hL ht h (hH h), v1, hb, hb', hc, hc'⟩

/-- **(2.11)**: `R ≥ R(v) + σL + QL²` with the printed table, and `L ≥ -.49, -.62, -.75, -.81` -/
theorem eleven {i j k : Lab} {a b c t : ℝ} (hp : Pair j k)
    (hc1 : Cedge k i c a (ct c a) = 0) (hc2 : Cedge i j a b (ct a b) = 0)
    (hL : Lifts a b c) (ht : -1 < t) (htT : t ≤ TE j k b c) (hD : 0 < gramD t (ct c a) (ct a b))
    (hH : t ≤ vv a b c → HeightGe 0.63 t (ct c a) (ct a b)) :
    let v := ct c a + ct a b - 1
    let L := ang t (ct c a) (ct a b) - ang v (ct c a) (ct a b)
    let δ := (W j b - W k c) / 2
    let σ := W i a + (W j b + W k c) / 2 - lam j k b c * (1 + v) ^ (1 / 3 : ℝ) - δ * qst a b c
    R i j k a b c v (ct c a) (ct a b) + σ * L + (if 0 ≤ L then Qpos j k else Qneg j k) * L ^ 2 ≤
      R i j k a b c t (ct c a) (ct a b) ∧ -Lneg j k ≤ L := by
  have hL' := hL
  obtain ⟨ha, ha', hb, hb', hc, hc', hs⟩ := hL'
  obtain ⟨hK2, hl1, hl2, hT1, hT2, tLL, tHL, tHH, tFL⟩ := switchBounds j k b c hp hb hb' hc hc'
  have t1 : ct b c < 1 := by have := Ch2C.ct_le hb hb' hc hc'; norm_num at *; linarith
  obtain ⟨-, -, -, -, -, -, q1, q2, -, q4, q5⟩ := refBounds a b c hL
  have F := facts hL ht (by linarith) hD hH
  have hl0 : 0 < lam j k b c := by linarith
  have hqs : 0 ≤ (b - c) * qst a b c := by
    rcases le_total c b with h | h
    · exact mul_nonneg (by linarith) (q4 h).1
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (q5 h)
  have hC : Cedge j k b c t = W j b + W k c - lam j k b c * (1 + t) ^ (1 / 3 : ℝ) := by
    have hs1 : 0 ≤ 1 + t := by linarith
    have hTe : ((W j b + W k c) / lam j k b c) ^ 3 = 1 + TE j k b c := by unfold TE; ring
    have e3 : ((1 + t) ^ (1 / 3 : ℝ)) ^ 3 = 1 + t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs1]; norm_num
    have := cube_le (a := (1 + t) ^ (1 / 3 : ℝ)) (b := (W j b + W k c) / lam j k b c)
      (div_pos (by linarith) hl0).le (by rw [hTe, e3]; linarith)
    rw [le_div_iff₀ hl0] at this
    unfold Cedge; exact max_eq_left (by linarith)
  have G : EdgeGain j k b c (ct c a) (ct a b) t (qst a b c) := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨T1, T2⟩ := tLL rfl rfl
      exact F.gain_LL hqs hl0 (htT.trans T1.le) (by linarith only [htT, T2])
    · obtain ⟨T1, T2⟩ := tHL rfl rfl
      exact F.gain_HL (q1.trans q2) hl0 (htT.trans T1.le) (by linarith only [htT, T2])
    · obtain ⟨T1, T2⟩ := tHH rfl rfl
      exact F.gain_HH hqs hl0 (htT.trans T1.le) (by linarith only [htT, T2])
    · obtain ⟨T1, T2⟩ := tFL rfl rfl
      exact F.gain_FL q1 (fun h => (q4 h).1) hl0 (htT.trans T1.le) (by linarith only [htT, T2])
  obtain ⟨g1, -, g3⟩ := G
  intro v L δ σ
  refine ⟨?_, g1⟩
  have e1 := R_formula i j k a b c t (ct c a) (ct a b) hc1 hc2
  have e2 := R_formula i j k a b c v (ct c a) (ct a b) hc1 hc2
  simp only at e1 e2
  rw [e1, e2, hC, F.hB]
  simp only [σ, δ, L, v] at *
  linarith

end KeplerHand.Ch2B.Printed
