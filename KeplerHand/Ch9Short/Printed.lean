module

public import KeplerHand.Ch9Short.Final
public import KeplerHand.Ch9Short.Near
public import KeplerHand.Trig.Ratio
public import KeplerHand.Trig.Signed
public import KeplerHand.Numerics

/-! Chapter 9, section 8: side statements of the text, as printed. Nothing depends on this file.

* Lemma `near`: `D_det`, `eta_mono`, `identity_half`, `N7`, `sum_deriv`, `sum_deriv2`, `mid_brace`, `lower_affine`,
  `at_zero`, `at_end`, `quad_end`, `quad_013`.
* "Application to clipped angles": `N8_minorant`, `third_cos`, `first_cos`, `box_det`.
* "The quadratic for three short sides": `ab_ge`, `ab_sq`, `root_identity`, `c_ge`, `MN_bounds`, `NM_eq`,
  `NM_anti`, `R_second`, `cubic_coeffs`, `a3_neg`, `yz_identity`.
* "Checking the pairs": `sym49`, `shifts_zero`. -/

@[expose] public section

open Real
set_option linter.all false
namespace KeplerHand.Short.Printed

theorem K_gt : (0.63 : ℝ) ^ 2 < 11 / 27 := by norm_num

/-! ### Lemma `near` -/

/-- `D = (1-X²)(1-Y²) - (t-XY)²`, and `D_t = -2(t-XY)` -/
theorem D_det (t X Y : ℝ) : gramD t X Y = (1 - X ^ 2) * (1 - Y ^ 2) - (t - X * Y) ^ 2 ∧
    HasDerivAt (fun t => gramD t X Y) (-2 * (t - X * Y)) t := by
  refine ⟨by unfold gramD; ring, ?_⟩
  have h := ((((hasDerivAt_id t).const_mul (2 * X * Y)).const_add (1 - X ^ 2 - Y ^ 2)).sub
    (hasDerivAt_pow 2 t))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [gramD]; ring
  · norm_num; ring
/-- `η = (t - XY)/D` increases while `D > 0` -/
theorem eta_mono {t t' X Y : ℝ} (h : t < t') (h0 : X * Y ≤ t) (hD : 0 < gramD t' X Y) :
    (t - X * Y) / gramD t X Y < (t' - X * Y) / gramD t' X Y := by
  have e : gramD t X Y = gramD t' X Y + (t' - t) * ((t - X * Y) + (t' - X * Y)) := by unfold gramD; ring
  have h1 : 0 < t' - t := sub_pos.2 h
  have hle : gramD t' X Y ≤ gramD t X Y := by
    rw [e]; have := mul_nonneg h1.le (show 0 ≤ (t - X * Y) + (t' - X * Y) by linarith); linarith
  calc (t - X * Y) / gramD t X Y ≤ (t - X * Y) / gramD t' X Y :=
        div_le_div_of_nonneg_left (by linarith) hD hle
    _ < _ := by gcongr
/-- the identity at `t = .5`, with `X = Y + d` -/
theorem identity_half (Y d : ℝ) : let X := Y + d
    gramD 0.5 X Y - 2 * (1 + d) * (0.5 - X * Y) = (1 + 2 * d) * (X * Y - 0.25 - 0.5 * d) := by
  intro X; simp only [X]; unfold gramD; ring
theorem identity_nonneg {Y d : ℝ} (hY : 0.5 ≤ Y) (hd : 0 ≤ d) :
    0 ≤ (1 + 2 * d) * ((Y + d) * Y - 0.25 - 0.5 * d) :=
  mul_nonneg (by linarith) (by norm_num at hY ⊢; nlinarith)
/-- (N7) -/
theorem N7 {t X Y : ℝ} (ht : 11 / 27 ≤ t) (ht' : t ≤ 0.5) (hY : 0.5 ≤ Y) (hYX : Y ≤ X)
    (hX : X ≤ 0.63) : 0 < gramD t X Y ∧ 0 ≤ (t - X * Y) / gramD t X Y ∧
    (t - X * Y) / gramD t X Y ≤ 1 / (2 * (1 + (X - Y))) := by
  obtain ⟨T, h1, h2⟩ := dots_near ht ht' hY hYX hX
  refine ⟨T.pos, div_nonneg (by linarith) T.pos.le, ?_⟩
  rw [div_le_div_iff₀ T.pos (by linarith)]; linarith
/-- the three derivatives in `z = .5 - t`, and the derivative of the weighted sum, with `m = (Q+R)/2`,
`e = (Q-R)/2`, `d = X - Y` -/
theorem sum_deriv {P Q R X Y z : ℝ} (T : TriDots (0.5 - z) X Y) : let t := 0.5 - z
    HasDerivAt (fun z => ang (0.5 - z) X Y) (1 / √(gramD t X Y)) z ∧
    HasDerivAt (fun z => ang X Y (0.5 - z)) (-(Y - t * X) / (1 - t ^ 2) / √(gramD t X Y)) z ∧
    HasDerivAt (fun z => ang Y (0.5 - z) X) (-(X - t * Y) / (1 - t ^ 2) / √(gramD t X Y)) z ∧
    HasDerivAt (fun z => P * ang (0.5 - z) X Y + Q * ang X Y (0.5 - z) + R * ang Y (0.5 - z) X)
      ((P - (X + Y) * ((Q + R) / 2) / (1 + t) + (X - Y) * ((Q - R) / 2) / (1 - t)) / √(gramD t X Y)) z := by
  intro t
  have hz : HasDerivAt (fun z : ℝ => 0.5 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub (0.5 : ℝ)
  have hs : √(gramD t X Y) ≠ 0 := (sqrt_pos.2 T.pos).ne'
  have l1 := T.lo₁; have l2 := T.hi₁
  have a1 : 1 + t ≠ 0 := by have : -1 < t := l1; linarith
  have a2 : 1 - t ≠ 0 := by have : t < 1 := l2; linarith
  have a3 : 1 - t ^ 2 ≠ 0 := by rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]; exact mul_ne_zero a1 a2
  have d1 := (angDeriv₁ _ X Y T).comp z hz
  have d2 := (angDeriv₃ X Y _ T.rot).comp z hz
  have d3 := (angDeriv₂ Y _ X T.rot.rot).comp z hz
  rw [gramD_rot] at d2
  rw [show gramD Y (0.5 - z) X = gramD (0.5 - z) X Y by rw [← gramD_rot]] at d3
  have e1 : HasDerivAt (fun z => ang (0.5 - z) X Y) (1 / √(gramD t X Y)) z :=
    d1.congr_deriv (by simp only [t]; ring)
  have e2 : HasDerivAt (fun z => ang X Y (0.5 - z)) (-(Y - t * X) / (1 - t ^ 2) / √(gramD t X Y)) z :=
    d2.congr_deriv (by simp only [t] at *; field_simp)
  have e3 : HasDerivAt (fun z => ang Y (0.5 - z) X) (-(X - t * Y) / (1 - t ^ 2) / √(gramD t X Y)) z :=
    d3.congr_deriv (by simp only [t] at *; field_simp; try ring)
  refine ⟨e1, e2, e3, (((e1.const_mul P).add (e2.const_mul Q)).add (e3.const_mul R)).congr_deriv ?_⟩
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]
  field_simp; ring
/-- the bracket whose quotient by `F` is the first derivative -/
noncomputable def br (P Q R X Y t : ℝ) : ℝ :=
  P - (X + Y) * ((Q + R) / 2) / (1 + t) + (X - Y) * ((Q - R) / 2) / (1 - t)
/-- the negative second derivative times `F` -/
theorem sum_deriv2 {P Q R X Y z : ℝ} (T : TriDots (0.5 - z) X Y) : let t := 0.5 - z
    let η := (t - X * Y) / gramD t X Y
    HasDerivAt (fun z => br P Q R X Y (0.5 - z) / √(gramD (0.5 - z) X Y))
      (-(η * P + (X + Y) * ((Q + R) / 2) / (1 + t) ^ 2 * (1 - η * (1 + t))
        + (X - Y) * ((Q - R) / 2) / (1 - t) ^ 2 * (1 + η * (1 - t))) / √(gramD t X Y)) z := by
  intro t η
  have hz : HasDerivAt (fun z : ℝ => 0.5 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub (0.5 : ℝ)
  have l1 := T.lo₁; have l2 := T.hi₁
  have a1 : 1 + (0.5 - z) ≠ 0 := by linarith
  have a2 : 1 - (0.5 - z) ≠ 0 := by linarith
  have b1 := ((hz.const_add 1).inv a1).const_mul ((X + Y) * ((Q + R) / 2))
  have b2 := ((hz.const_sub 1).inv a2).const_mul ((X - Y) * ((Q - R) / 2))
  have b := (b1.const_sub P).add b2
  have hD := T.pos
  have c := (((D_det (0.5 - z) X Y).2.comp z hz).sqrt hD.ne')
  have hs := sqrt_pos.2 hD
  have q := b.div c hs.ne'
  refine (q.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [br, div_eq_mul_inv]
  · have hsq : √(gramD (0.5 - z) X Y) ^ 2 = gramD (0.5 - z) X Y := sq_sqrt hD.le
    simp only [Function.comp, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, η, t]
    generalize hS : √(gramD (0.5 - z) X Y) = S at hs hsq ⊢
    rw [← hsq]
    have := hs.ne'
    generalize (0.5 : ℝ) - z = t at a1 a2 ⊢
    field_simp
    ring
/-- "The middle brace is positive." -/
theorem mid_brace {η d t : ℝ} (hd : 0 ≤ d) (h0 : 0 ≤ η) (h1 : η ≤ 1 / (2 * (1 + d))) (ht0 : 0 ≤ t)
    (ht : t ≤ 0.5) : 0 < 1 - η * (1 + t) := by
  have : 1 / (2 * (1 + d)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith
  norm_num at ht; nlinarith
/-- the lower bound, affine in `η`; here `s` is `X + Y`, `e` the signed half difference -/
theorem lower_affine {P m e d s t η : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hs : 1 + d ≤ s) (ht0 : 0 ≤ t)
    (ht : t ≤ 0.5) (h0 : 0 ≤ η) (h1 : η ≤ 1 / (2 * (1 + d))) :
    η * P + (1 + d) * m / 2.25 * (1 - 1.5 * η) - 4 * d * |e| * (1 + 0.5 * η) ≤
      η * P + s * m / (1 + t) ^ 2 * (1 - η * (1 + t)) + d * e / (1 - t) ^ 2 * (1 + η * (1 - t)) := by
  have hη : η ≤ 1 / 2 := h1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have b0 := mid_brace hd h0 h1 ht0 ht
  norm_num at ht
  have p1 : (1 + d) * m / 2.25 * (1 - 1.5 * η) ≤ s * m / (1 + t) ^ 2 * (1 - η * (1 + t)) := by
    apply mul_le_mul _ _ (by linarith) (div_nonneg (mul_nonneg (by linarith) hm) (by positivity))
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (1 + t) ^ 2 ≤ 2.25 := by nlinarith
      have sm : (1 + d) * m ≤ s * m := mul_le_mul_of_nonneg_right hs hm
      exact mul_le_mul sm this (by positivity) (by have := mul_nonneg (show 0 ≤ 1 + d by linarith) hm; linarith)
    · nlinarith
  have i : 1 / (1 - t) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have i0 : 0 ≤ 1 / (1 - t) := by apply div_nonneg <;> linarith
  have e2 : d * e / (1 - t) ^ 2 * (1 + η * (1 - t)) = d * e * ((1 / (1 - t)) ^ 2 + η * (1 / (1 - t))) := by
    have : 1 - t ≠ 0 := by linarith
    field_simp
  have f1 : (1 / (1 - t)) ^ 2 + η * (1 / (1 - t)) ≤ 4 + 2 * η := by
    generalize 1 / (1 - t) = i at *; nlinarith
  have f0 : 0 ≤ (1 / (1 - t)) ^ 2 + η * (1 / (1 - t)) := add_nonneg (sq_nonneg _) (mul_nonneg h0 i0)
  have p2 : -(4 * d * |e| * (1 + 0.5 * η)) ≤ d * e / (1 - t) ^ 2 * (1 + η * (1 - t)) := by
    rw [e2]
    have g1 := mul_le_mul_of_nonneg_left f1 (mul_nonneg hd (abs_nonneg e))
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_abs_le e) hd) f0
    linarith
  linarith
/-- at `η = 0`: `|e|/m ≤ 49/51` from `c ≤ 50 b`, `1.13/2.25 > .52 (49/51)`, and the sign -/
theorem at_zero {b c d : ℝ} (hb : 0 < b) (hbc : b ≤ c) (h50 : c ≤ 50 * b) (hd : 0 ≤ d) (hd' : d ≤ 0.13) :
    (c - b) / 2 / ((b + c) / 2) ≤ 49 / 51 ∧ (0.52 * (49 / 51) : ℝ) < 1.13 / 2.25 ∧
    0 ≤ (1 + d) * ((b + c) / 2) / 2.25 - 4 * d * ((c - b) / 2) := by
  have h1 : (c - b) / 2 ≤ 49 / 51 * ((b + c) / 2) := by linarith
  refine ⟨by rw [div_le_iff₀ (by linarith)]; exact h1, by norm_num, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * d by linarith)
  have h3 : 4 * d * (49 / 51) ≤ (1 + d) / 2.25 := by norm_num at hd' ⊢; linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (b + c) / 2 by linarith)
  have e : (1 + d) * ((b + c) / 2) / 2.25 = (1 + d) / 2.25 * ((b + c) / 2) := by ring
  rw [e]; linarith
/-- the other endpoint `η = 1/(2(1+d))`, multiplied by `2(1+d)` -/
theorem at_end {P m e d : ℝ} (hd : 0 ≤ d) : let η := 1 / (2 * (1 + d))
    2 * (1 + d) * (η * P + (1 + d) * m / 2.25 * (1 - 1.5 * η) - 4 * d * e * (1 + 0.5 * η)) =
      P + (1 + d) * (0.5 + 2 * d) / 2.25 * m - (10 * d + 8 * d ^ 2) * e := by
  intro η; have : 1 + d ≠ 0 := by linarith
  simp only [η]; field_simp; ring
/-- that quadratic, and "the two nonconstant parts have the same ratio of coefficients" -/
theorem quad_ratio (P m e d : ℝ) : P + (1 + d) * (0.5 + 2 * d) / 2.25 * m - (10 * d + 8 * d ^ 2) * e =
    (P + 0.5 / 2.25 * m) + (2.5 * d + 2 * d ^ 2) * (m / 2.25 - 4 * e) := by ring
/-- its minimum on `[0,.13]` is at an endpoint -/
theorem quad_end {P m e d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.13) :
    let q := fun d : ℝ => P + (1 + d) * (0.5 + 2 * d) / 2.25 * m - (10 * d + 8 * d ^ 2) * e
    min (q 0) (q 0.13) ≤ q d := by
  intro q
  have e1 : ∀ d, q d = (P + 0.5 / 2.25 * m) + (2.5 * d + 2 * d ^ 2) * (m / 2.25 - 4 * e) := fun d =>
    quad_ratio P m e d
  rw [e1, e1, e1]
  rcases le_total 0 (m / 2.25 - 4 * e) with h | h
  · refine (min_le_left _ _).trans ?_
    have := mul_nonneg (show 0 ≤ 2.5 * d + 2 * d ^ 2 by positivity) h; linarith
  · refine (min_le_right _ _).trans ?_
    have h2 : 2.5 * d + 2 * d ^ 2 ≤ 2.5 * 0.13 + 2 * 0.13 ^ 2 := by gcongr
    have := mul_le_mul_of_nonpos_right h2 h; linarith
/-- at zero it is positive, at `.13` at least `P + .908 b - .527 c` -/
theorem quad_013 {P b c : ℝ} (hP : 0 < P) (hb : 0 < b) (hbc : b ≤ c) :
    let q := fun d : ℝ => P + (1 + d) * (0.5 + 2 * d) / 2.25 * ((b + c) / 2) - (10 * d + 8 * d ^ 2) * ((c - b) / 2)
    0 < q 0 ∧ P + 0.908 * b - 0.527 * c ≤ q 0.13 := by
  intro q; constructor
  · have : 0 < b + c := by linarith
    simp only [q]; norm_num; positivity
  · simp only [q]; norm_num; linarith

/-! ### Application to clipped angles -/

/-- (N8) is a minorant: `δ₁ ≥ 0 ≥ δ₂`, `gᵢ ≥ 0`, `γᵢ = min(G, [δᵢ]₊)` -/
theorem N8_minorant {W g δ : Fin 3 → ℝ} {J : ℝ} (hg : ∀ i, 0 ≤ g i) (h1 : 0 ≤ δ 0) (h2 : δ 1 ≤ 0) :
    ∑ i, W i * δ i - g 0 * δ 0 - g 2 * max (δ 2) 0 + J ≤
      ∑ i, (W i * δ i - g i * min Ggap (max (δ i) 0)) + J := by
  have G0 : 0 < Ggap := by have := ggapBounds.1; linarith
  simp only [Fin.sum_univ_three]
  have a := mul_le_mul_of_nonneg_left (min_le_right Ggap (max (δ 0) 0)) (hg 0)
  have b := mul_le_mul_of_nonneg_left (min_le_right Ggap (max (δ 2) 0)) (hg 2)
  rw [max_eq_left h1] at a
  have c : min Ggap (max (δ 1) 0) = 0 := by rw [max_eq_right h2, min_eq_right G0.le]
  rw [c, max_eq_left h1]; linarith
/-- the lower bound `X/(1+X) ≥ 1/3` for the cosine at vertex 2 -/
theorem second_cos {X : ℝ} (hX : 0.5 ≤ X) : 1 / 3 ≤ X / (1 + X) ∧
    (X < 1 → (X - X * X) / (√(1 - X ^ 2) * √(1 - X ^ 2)) = X / (1 + X)) := by
  norm_num at hX
  refine ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith, fun h => ?_⟩
  have : 0 < 1 - X ^ 2 := by nlinarith
  rw [mul_self_sqrt this.le, div_eq_div_iff this.ne' (show 1 + X ≠ 0 from ne_of_gt (by linarith))]; ring
/-- the third angle at `K` -/
theorem third_cos : (1 : ℝ) / 3 < (0.5 - 0.63 * (11 / 27)) / √((1 - 0.63 ^ 2) * (1 - (11 / 27) ^ 2)) ∧
    (0.5 * 0.63 - 11 / 27 : ℝ) < 0 := by
  refine ⟨?_, by norm_num⟩
  rw [div_lt_div_iff₀ (by norm_num) (sqrt_pos.2 (by norm_num))]
  have : √((1 - 0.63 ^ 2) * (1 - (11 / 27 : ℝ) ^ 2)) < 0.71 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  linarith
/-- `(K - .25)/.75 = 17/81 = cos(A_* + G)` -/
theorem first_cos : ((11 / 27 - 0.25) / 0.75 : ℝ) = 17 / 81 ∧ cos (Astar + Ggap) = 17 / 81 := by
  refine ⟨by norm_num, ?_⟩
  have e : Astar + Ggap = 2 * π - 4 * Astar := by unfold Ggap; ring
  have c := trig_cos_Astar
  rw [e, show 2 * π - 4 * Astar = -(2 * (2 * Astar)) + 2 * π by ring, cos_add_two_pi, cos_neg, cos_two_mul,
    cos_two_mul, c]; norm_num
/-- on `[K,.63]³` the determinant decreases in each dot, so `D ≥ 1+2(.63)³-3(.63)²`; and that number exceeds
`1.316(1-K)(.5)²`, so `D/M² > .658` with at most one dot below `.5` -/
theorem box_det {a b c : ℝ} (ha : 11 / 27 ≤ a) (ha' : a ≤ 0.63) (hb : 11 / 27 ≤ b) (hb' : b ≤ 0.63)
    (hc : 11 / 27 ≤ c) (hc' : c ≤ 0.63) : 1 + 2 * 0.63 ^ 3 - 3 * 0.63 ^ 2 ≤ gramD a b c ∧
    (1.316 * (1 - 11 / 27) * 0.5 ^ 2 : ℝ) < 1 + 2 * 0.63 ^ 3 - 3 * 0.63 ^ 2 ∧
    (0.5 ≤ b → 0.5 ≤ c → 0.658 * gramM2 a b c < gramD a b c) := by
  have st : ∀ x x' y z : ℝ, 11 / 27 ≤ x → x ≤ x' → y ≤ 0.63 → z ≤ 0.63 → 0 ≤ y → 0 ≤ z →
      gramD x' y z ≤ gramD x y z := by
    intro x x' y z h1 h2 h3 h4 h5 h6
    have : y * z ≤ 0.63 * 0.63 := mul_le_mul h3 h4 h6 (by norm_num)
    have e : gramD x y z - gramD x' y z = (x' - x) * ((x - y * z) + (x' - y * z)) := by unfold gramD; ring
    have := mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ (x - y * z) + (x' - y * z) by norm_num at this; linarith)
    linarith
  have s1 := st a 0.63 b c ha ha' hb' hc' (by linarith) (by linarith)
  have s2 := st b 0.63 c 0.63 hb hb' hc' le_rfl (by linarith) (by norm_num)
  have s3 := st c 0.63 0.63 0.63 hc hc' le_rfl le_rfl (by norm_num) (by norm_num)
  have g : 1 + 2 * 0.63 ^ 3 - 3 * 0.63 ^ 2 ≤ gramD a b c := by
    rw [gramD_rot] at s2 s3
    have r1 : gramD 0.63 b c = gramD b c 0.63 := (gramD_rot _ _ _).symm
    have r2 : gramD b c 0.63 = gramD 0.63 b c := gramD_rot _ _ _
    have e3 : gramD (0.63 : ℝ) 0.63 0.63 = 1 + 2 * 0.63 ^ 3 - 3 * 0.63 ^ 2 := by unfold gramD; ring
    have t2 : gramD c 0.63 0.63 = gramD 0.63 0.63 c := by unfold gramD; ring
    linarith
  have k : (1.316 * (1 - 11 / 27) * 0.5 ^ 2 : ℝ) < 1 + 2 * 0.63 ^ 3 - 3 * 0.63 ^ 2 := by norm_num
  refine ⟨g, k, fun h1 h2 => ?_⟩
  have : (1 - a) * (1 - b) * (1 - c) ≤ (1 - 11 / 27) * 0.5 * 0.5 := by
    norm_num at h1 h2 ha' hb' hc'
    apply mul_le_mul (mul_le_mul _ _ _ _) _ _ _ <;> norm_num <;> linarith
  unfold gramM2; linarith

/-! ### The quadratic for three short sides -/

/-- `a, b ≥ .6031` for `a = 1 - t₂²`, `t₂ ∈ [.5,.63]` -/
theorem ab_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.13) : 0.6031 ≤ 1 - (0.5 + y) ^ 2 := by nlinarith
/-- `(a - b)² = (1+s)² w`, `(a+b)/2 = .75 - s/2 - s²/4 - w/4` -/
theorem ab_sq (y z : ℝ) : let a := 1 - (0.5 + y) ^ 2; let b := 1 - (0.5 + z) ^ 2
    (a - b) ^ 2 = (1 + (y + z)) ^ 2 * (y - z) ^ 2 ∧
    (a + b) / 2 = 0.75 - (y + z) / 2 - (y + z) ^ 2 / 4 - (y - z) ^ 2 / 4 := by
  intro a b; simp only [a, b]; constructor <;> ring
/-- the identity for `√(ab)` -/
theorem root_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) = (a + b) / 2 - (a - b) ^ 2 / (2 * (√a + √b) ^ 2) := by
  rw [sqrt_mul ha.le]
  have h1 := sq_sqrt ha.le; have h2 := sq_sqrt hb.le
  have p1 := sqrt_pos.2 ha; have p2 := sqrt_pos.2 hb
  generalize √a = u at *; generalize √b = v at *
  subst h1; subst h2
  have : u + v ≠ 0 := by positivity
  field_simp; ring
/-- `1/4 + (1+s)²/(8·.6031) ≤ c = .47(1+s)` on `[0,.26]` -/
theorem c_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.26) :
    1 / 4 + (1 + s) ^ 2 / (8 * 0.6031) ≤ 0.47 * (1 + s) := by
  norm_num at h1 ⊢; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
/-- the displayed lower bound for `√(ab)` -/
theorem root_lower {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.13) (hz : 0 ≤ z) (hz' : z ≤ 0.13) :
    0.75 - (y + z) / 2 - (y + z) ^ 2 / 4 - 0.47 * (1 + (y + z)) * (y - z) ^ 2 ≤
      √((1 - (0.5 + y) ^ 2) * (1 - (0.5 + z) ^ 2)) := by
  have a := ab_ge hy hy'; have b := ab_ge hz hz'
  obtain ⟨e1, e2⟩ := ab_sq y z
  have a0 : 0 < 1 - (0.5 + y) ^ 2 := by linarith
  have b0 : 0 < 1 - (0.5 + z) ^ 2 := by linarith
  rw [root_identity a0 b0, e1, e2]
  have ra : √0.6031 ≤ √(1 - (0.5 + y) ^ 2) := sqrt_le_sqrt a
  have rb : √0.6031 ≤ √(1 - (0.5 + z) ^ 2) := sqrt_le_sqrt b
  have r0 : 0 < √(0.6031 : ℝ) := sqrt_pos.2 (by norm_num)
  have r2 : √(0.6031 : ℝ) ^ 2 = 0.6031 := sq_sqrt (by norm_num)
  have h4 : 8 * 0.6031 ≤ 2 * (√(1 - (0.5 + y) ^ 2) + √(1 - (0.5 + z) ^ 2)) ^ 2 := by nlinarith
  have h5 : (1 + (y + z)) ^ 2 * (y - z) ^ 2 / (2 * (√(1 - (0.5 + y) ^ 2) + √(1 - (0.5 + z) ^ 2)) ^ 2) ≤
      (1 + (y + z)) ^ 2 * (y - z) ^ 2 / (8 * 0.6031) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
  have h6 := mul_le_mul_of_nonneg_right (c_ge (s := y + z) (by linarith) (by norm_num at *; linarith))
    (sq_nonneg (y - z))
  have h7 : (1 + (y + z)) ^ 2 * (y - z) ^ 2 / (8 * 0.6031) = (1 + (y + z)) ^ 2 / (8 * 0.6031) * (y - z) ^ 2 := by
    ring
  linarith
/-- `M`, `N` with `c = .47(1+s)` -/
noncomputable def Ms (s w : ℝ) : ℝ := 1 - 2 / 3 * s - 1 / 3 * s ^ 2 - 4 / 3 * (0.47 * (1 + s)) * w
noncomputable def Ns (x s w : ℝ) : ℝ := (-x + s / 3) + s ^ 2 / 6 - (1 / 4 + 0.47 * (1 + s) / 3) * w
theorem MN_bounds {x s w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.13) (hs : 0 ≤ s) (hs' : x + s ≤ 0.26) (hw : 0 ≤ w)
    (hw' : w ≤ 0.13 ^ 2) : 0.79 < Ms s w ∧ -0.14 < Ns x s w := by
  have hcw : (1 + s) * w ≤ 1.26 * 0.13 ^ 2 := mul_le_mul (by norm_num at *; linarith) hw' hw (by norm_num)
  have h2 : s ^ 2 ≤ 0.26 * s := by norm_num at *; nlinarith
  have h3 := sq_nonneg s
  unfold Ms Ns; norm_num at *; constructor <;> nlinarith
/-- `N/M = 1/4 - (.25 + x - s/2 - s²/4 + w/4)/M` -/
theorem NM_eq {x s w : ℝ} (hM : Ms s w ≠ 0) :
    Ns x s w / Ms s w = 1 / 4 - (0.25 + x - s / 2 - s ^ 2 / 4 + w / 4) / Ms s w := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hM]; unfold Ns Ms; ring
/-- decreasing in `w`; concavity is `Short.mobius` -/
theorem NM_anti {x s w w' : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.13) (hs : 0 ≤ s) (hs' : x + s ≤ 0.26) (hw : 0 ≤ w)
    (h : w ≤ w') (hw' : w' ≤ 0.13 ^ 2) : Ns x s w' / Ms s w' ≤ Ns x s w / Ms s w := by
  have b := MN_bounds hx hx' hs hs' hw (h.trans hw')
  have b' := MN_bounds hx hx' hs hs' (hw.trans h) hw'
  rw [NM_eq (by linarith), NM_eq (by linarith)]
  have h1 : 0 ≤ 0.25 + x - s / 2 - s ^ 2 / 4 + w / 4 := by norm_num at *; nlinarith
  have h2 : Ms s w' ≤ Ms s w := by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 / 3 * (0.47 * (1 + s)) by positivity)
    unfold Ms; linarith
  have : (0.25 + x - s / 2 - s ^ 2 / 4 + w / 4) / Ms s w ≤ (0.25 + x - s / 2 - s ^ 2 / 4 + w' / 4) / Ms s w' :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) h2
  linarith
/-- `R''(h) = -1/(2(1+11h/6)³)` -/
theorem R_second {h : ℝ} (hh : -(1 / 2) < h) :
    HasDerivAt (fun h => (209 * h ^ 2 + 228 * h + 72) / (2 * (11 * h + 6) ^ 2)) (-1 / (2 * (1 + 11 * h / 6) ^ 3)) h := by
  have p : 11 * h + 6 ≠ 0 := by linarith
  have p' : 1 + 11 * h / 6 ≠ 0 := by intro H; apply p; linarith
  have n : HasDerivAt (fun h : ℝ => 209 * h ^ 2 + 228 * h + 72) (418 * h + 228) h := by
    refine ((((hasDerivAt_pow 2 h).const_mul 209).add ((hasDerivAt_id h).const_mul 228)).add_const 72).congr_deriv ?_
    norm_num; ring
  have l : HasDerivAt (fun h : ℝ => 11 * h + 6) 11 h := by
    simpa using ((hasDerivAt_id h).const_mul 11).add_const 6
  refine (n.div ((l.pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 p))).congr_deriv ?_
  rw [show 1 + 11 * h / 6 = (11 * h + 6) / 6 by ring]
  simp only [Pi.pow_apply]
  generalize hu : 11 * h + 6 = u at p ⊢
  obtain rfl : h = (u - 6) / 11 := by linarith
  field_simp; ring
/-- after multiplication by `M(M + 11N/6)` -/
theorem cleared (N M V : ℝ) (hM : 0 < M) (hD : 0 < M + 11 * N / 6) :
    (Rrat (N / M) - V) * (M * (M + 11 * N / 6)) = N * M + 19 / 12 * N ^ 2 - M * (M + 11 * N / 6) * V := by
  have : 1 + 11 * (N / M) / 6 = (M + 11 * N / 6) / M := by field_simp
  unfold Rrat; rw [this]
  generalize hd : M + 11 * N / 6 = d at hD ⊢
  obtain rfl : N = (d - M) * 6 / 11 := by linarith
  have := hM.ne'; have := hD.ne'
  field_simp; ring
/-- the coefficients of the cubic in `x`, with `N = -x + n`, `L + Q = -.43x² - (1+s/2)x + v` -/
theorem cubic_coeffs (M n v s x : ℝ) :
    (-x + n) * M + 19 / 12 * (-x + n) ^ 2 - M * (M + 11 * (-x + n) / 6) * (-0.43 * x ^ 2 - (1 + s / 2) * x + v) =
      (n * M + 19 / 12 * n ^ 2 - M * (M + 11 * n / 6) * v)
      + (-M - 19 / 6 * n + M * (M + 11 * n / 6) * (1 + s / 2) + 11 / 6 * M * v) * x
      + (19 / 12 + 0.43 * M * (M + 11 * n / 6) - 11 / 6 * M * (1 + s / 2)) * x ^ 2
      + (-(11 / 6) * 0.43 * M) * x ^ 3 := by ring
/-- `a₃ < 0`, and `3x + s ≤ .52` lowers the cubic to `a₀ + a₁x + Bx²` -/
theorem cubic_lower {a0 a1 a2 a3 x s : ℝ} (h3 : a3 < 0) (hx : 0 ≤ x) (h : 3 * x + s ≤ 0.52) :
    a0 + a1 * x + (a2 + a3 * (0.52 - s) / 3) * x ^ 2 ≤ a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 := by
  have : a3 * (0.52 - s) / 3 ≤ a3 * x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg x)]
theorem range_sum {x y z : ℝ} (hx : x ≤ 0.13) (h : x + (y + z) ≤ 2 * 0.13) : 3 * x + (y + z) ≤ 0.52 := by
  norm_num at *; linarith
/-- `s² - d² = 4yz ≥ 4r[s-r]₊` since `(r-y)(r-z) ≥ 0`, and `x[s-r]₊/2` is covered -/
theorem yz_identity {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.13) (hy : 0 ≤ y) (hy' : y ≤ 0.13) (hz : 0 ≤ z) (hz' : z ≤ 0.13) :
    (y + z) ^ 2 - (y - z) ^ 2 = 4 * y * z ∧ 4 * 0.13 * max (y + z - 0.13) 0 ≤ 4 * y * z ∧
    x * max (y + z - 0.13) 0 / 2 ≤ 13 / 36 * (4 * y * z) := by
  have h : 4 * 0.13 * max (y + z - 0.13) 0 ≤ 4 * y * z := by
    rcases le_total (y + z - 0.13) 0 with h | h
    · rw [max_eq_right h]; have := mul_nonneg hy hz; linarith
    · rw [max_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 hy') (sub_nonneg.2 hz')]
  refine ⟨by ring, h, ?_⟩
  have m := le_max_right (y + z - 0.13) 0
  have := mul_le_mul_of_nonneg_right hx' m
  have p := mul_nonneg hy hz
  norm_num at *; linarith

/-! ### The angular part and the table of differences -/

/-- the angular part at a corner with the stronger penalty -/
theorem angular (w g e m s u δ : ℝ) : (w + s * u) * δ - (g - m * u) * max δ 0 =
    (w - g) * δ + g * min δ 0 + s * u * δ + m * u * max δ 0 := by
  rcases le_total δ 0 with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring
/-- the displayed form, for `0 ≤ u ≤ e` -/
theorem angular_min {w g e m s u δ : ℝ} (hu : 0 ≤ u) (hue : u ≤ e) : (w + s * u) * δ - (g - m * u) * max δ 0 =
    (w - g) * δ + (g - e * m) * min δ 0 + s * u * δ + m * min (e * δ) (u * δ) := by
  rcases le_total δ 0 with h | h
  · rw [max_eq_right h, min_eq_left h, min_eq_left (mul_le_mul_of_nonpos_right hue h)]; ring
  · rw [max_eq_left h, min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right hue h)]; ring
/-- each shift has sum zero -/
theorem shifts_zero : (3 + 7 - 10 : ℤ) = 0 ∧ (8 - 3 - 5 : ℤ) = 0 ∧ (2 + 3 - 5 : ℤ) = 0 := by decide
/-- `R₄` and `R₉` are symmetric in the first two letters (rows are numbered from zero in Lean) -/
theorem sym49 {x y z : Ch9.Lab} (hf : Ch9.IsFace x y z) :
    (dat y x z).R 3 = (dat x y z).R 3 ∧ (dat y x z).R 8 = (dat x y z).R 8 := by
  have h : ∀ x y z : Ch9.Lab, Ch9.IsFace x y z → ((dat y x z).Q 3 = (dat x y z).Q 3 ∧ (dat y x z).Q 8 = (dat x y z).Q 8) ∧
      ((dat y x z).T 3 0 + (dat y x z).T 3 1 + (dat y x z).T 3 2 = (dat x y z).T 3 0 + (dat x y z).T 3 1 + (dat x y z).T 3 2 ∧
       (dat y x z).T 8 0 + (dat y x z).T 8 1 + (dat y x z).T 8 2 = (dat x y z).T 8 0 + (dat x y z).T 8 1 + (dat x y z).T 8 2) := by
    decide +kernel
  obtain ⟨⟨a, b⟩, c, d⟩ := h x y z hf
  exact ⟨by unfold Dat.R; rw [a, c], by unfold Dat.R; rw [b, d]⟩

end KeplerHand.Short.Printed
