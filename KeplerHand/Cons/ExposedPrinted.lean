module

public import KeplerHand.Cons.Exposed

/-! Lemma 24.1: the remaining sentences and numbers of the printed proof, one by one.
What the proof uses directly is in `ExposedB`, `ExposedTri`, `ExposedSphere`, `ExposedArc`,
`Exposed`; the list with the names is `coverage/Exposed.md`. -/

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace KeplerHand.Cons.Exposed.Printed
noncomputable section

/-- `α = arccos (.63)` -/
def alph : ℝ := arccos 0.63

theorem rho0_lt_alph : rho0 < alph := by unfold rho0 alph Astar; num_bound

/-- `sin ρ₀ = 1/√3` determines `ρ₀ = A/2` -/
theorem rho0_eq : rho0 = arcsin (1 / √3) := by
  rw [← sin_rho0, Real.arcsin_sin (by linarith [rho0_pos, Real.pi_pos]) rho0_lt.le]

/-- the cell in terms of angular distances, as printed: distance at most `α` from `w i`, and no
`w j` nearer -/
theorem cell_dist {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1) (i : Fin d) :
    cell w i = {u : Metric.sphere (0 : V3) 1 | arccos ⟪(u : V3), w i⟫ ≤ alph ∧
      ∀ j, arccos ⟪(u : V3), w i⟫ ≤ arccos ⟪(u : V3), w j⟫} := by
  ext u
  have hb (j : Fin d) : ⟪(u : V3), w j⟫ ∈ Icc (-1 : ℝ) 1 := by
    have := abs_real_inner_le_norm (u : V3) (w j)
    rw [hw j, show ‖(u : V3)‖ = 1 by simp, one_mul] at this
    exact abs_le.1 this
  simp only [cell, alph, mem_ofPred_eq]
  rw [Real.strictAntiOn_arccos.le_iff_ge (hb i) (by constructor <;> norm_num)]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [Real.strictAntiOn_arccos.le_iff_ge (hb i) (hb j)]

/-! ### Corners -/

/-- half the distance of two of the points, that is the distance from `w i` to the foot of the
perpendicular, is at least `π/6` -/
theorem leg_ge {p q : V3} (h : ⟪p, q⟫ ≤ 1 / 2) : π / 6 ≤ arccos ⟪p, q⟫ / 2 := by
  have h3 : arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]
  have := Real.arccos_le_arccos h
  linarith

/-- the foot of side `j` is at half the distance from `w i` to `w j` -/
theorem foot_norm {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1)
    (B : OrthonormalBasis (Fin 3) ℝ V3) {j : Fin d} (h : ⟪B 0, w j⟫ ≤ 1 / 2) :
    ‖foot w B j‖ * sin (arccos ⟪B 0, w j⟫ / 2) = cos (arccos ⟪B 0, w j⟫ / 2) := by
  have h2 := norm_sq_frame B (w j)
  rw [hw] at h2
  set a := ⟪B 0, w j⟫ with ha
  have h0 : 0 < 1 - a := by linarith
  have h1 : -1 ≤ a := by nlinarith [sq_nonneg ‖zc B (w j)‖]
  have hc := Real.cos_arccos h1 (by linarith : a ≤ 1)
  have p1 := Real.arccos_nonneg a
  have p2 := Real.arccos_le_pi a
  have s0 : 0 ≤ sin (arccos a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ cos (arccos a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have c2 : cos (arccos a / 2) ^ 2 = (1 + a) / 2 := by
    rw [Real.cos_sq, show 2 * (arccos a / 2) = arccos a by ring, hc]; ring
  have s2 : sin (arccos a / 2) ^ 2 = (1 - a) / 2 := by rw [Real.sin_sq, c2]; ring
  have hf : ‖foot w B j‖ ^ 2 = (1 - a ^ 2) / (1 - a) ^ 2 := by
    rw [foot, norm_div, Complex.norm_real, Real.norm_eq_abs, ← ha, abs_of_pos h0, div_pow]
    congr 1; linarith
  refine (sq_eq_sq₀ (by positivity) c0).1 ?_
  rw [mul_pow, hf, s2, c2]; field_simp; ring

/-- Two of the directions from a corner `x` to three points at the same distance `R` form an angle
of at most `2π/3`. The directions are unit vectors `a`, `b`, `c`. -/
theorem corner_angle {a b c : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    InnerProductGeometry.angle a b ≤ 2 * π / 3 ∨ InnerProductGeometry.angle a c ≤ 2 * π / 3 ∨
      InnerProductGeometry.angle b c ≤ 2 * π / 3 := by
  have h23 : arccos (-(1 / 2)) = 2 * π / 3 := by
    rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]
  have key {p q : V3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : -(1 / 2) ≤ ⟪p, q⟫) :
      InnerProductGeometry.angle p q ≤ 2 * π / 3 := by
    rw [InnerProductGeometry.angle, hp, hq, mul_one, div_one, ← h23]
    exact Real.arccos_le_arccos h
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have k1 := lt_of_not_ge (mt (key ha hb) h1.not_ge)
  have k2 := lt_of_not_ge (mt (key ha hc) h2.not_ge)
  have k3 := lt_of_not_ge (mt (key hb hc) h3.not_ge)
  have hs := sq_nonneg ‖a + b + c‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, ha, hb, hc] at hs
  linarith

/-- the chord of an isosceles triangle with sides `R` and angle at most `2π/3`: if the base is at
least `π/3`, then `sin (π/6) ≤ sin R sin (π/3)` -/
theorem corner_sin {x a b : V3} {R : ℝ} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hxa : ⟪x, a⟫ = 0) (hxb : ⟪x, b⟫ = 0) (hR0 : 0 ≤ R) (hR : R ≤ π)
    (hang : InnerProductGeometry.angle a b ≤ 2 * π / 3)
    (h : ⟪cos R • x + sin R • a, cos R • x + sin R • b⟫ ≤ 1 / 2) :
    sin (π / 6) ≤ sin R * sin (π / 3) := by
  have hs : 0 ≤ sin R := Real.sin_nonneg_of_nonneg_of_le_pi hR0 hR
  have hc : -(1 / 2) ≤ ⟪a, b⟫ := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg a b)
      (by linarith [Real.pi_pos]) hang
    rw [InnerProductGeometry.cos_angle, ha, hb, mul_one, div_one,
      show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at h1
    exact h1
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hax : ⟪a, x⟫ = 0 := by rw [real_inner_comm]; exact hxa
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxb, hax,
    hxx] at h
  have h1 := Real.sin_sq_add_cos_sq R
  have h2 : 1 / 3 ≤ sin R ^ 2 := by nlinarith [sq_nonneg (sin R)]
  rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : 0 < √3 := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, div_pow, h3]; linarith

/-- thus `R ≥ ρ₀` with `sin ρ₀ = 1/√3` -/
theorem corner_ge {R : ℝ} (hR0 : 0 ≤ R) (h : sin (π / 6) ≤ sin R * sin (π / 3)) : rho0 ≤ R := by
  by_contra hc
  push Not at hc
  have h1 : sin R < sin rho0 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos]) rho0_lt.le hc
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : 0 < √3 := by positivity
  rw [Real.sin_pi_div_six, Real.sin_pi_div_three] at h
  rw [sin_rho0, lt_div_iff₀ h4] at h1
  linarith

/-- The two kinds of corners: a side that contains its foot ends at a point at distance `α`
(`cot R = c₀`) or at a point of another side. -/
theorem corner_kinds {ι : Type*} [Fintype ι] {z : ι → ℂ} {c₀ : ℝ} {G : ℝ → ℝ} (h : Bdry z c₀ G)
    {i : ι} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < π / 2)
    (hsd : ∀ x, 0 ≤ x → x ≤ π → (G ((z i).arg + δ * x) = ‖z i‖ * cos x ↔ x ≤ s)) :
    G ((z i).arg + δ * s) = ‖z i‖ * cos s ∧ (G ((z i).arg + δ * s) = c₀ ∨
      ∃ j, j ≠ i ∧ G ((z i).arg + δ * s) = H (z j) ((z i).arg + δ * s)) := by
  have hpi := Real.pi_pos
  refine ⟨(hsd s hs0 (by linarith)).2 le_rfl, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1⟩ := hcon
  have hcont : Continuous fun x : ℝ => (z i).arg + δ * x := by fun_prop
  have e1 : ∀ᶠ x in nhds s, c₀ < G ((z i).arg + δ * x) :=
    (h.cont.comp hcont).continuousAt.eventually_const_lt (lt_of_le_of_ne (h.ge _) (Ne.symm h0))
  have e2 : ∀ᶠ x in nhds s, ∀ j, j ≠ i →
      H (z j) ((z i).arg + δ * x) < G ((z i).arg + δ * x) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun _ hn => absurd hj hn
    have := ((H_continuous (z j)).comp hcont).continuousAt.eventually_lt
      (h.cont.comp hcont).continuousAt (lt_of_le_of_ne (h.geH j _) (Ne.symm (h1 j hj)))
    filter_upwards [this] with x hx _ using hx
  have e3 : ∀ᶠ x in nhds s, x < π / 2 := eventually_lt_nhds hs
  obtain ⟨ε, he, hb⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  obtain ⟨k0, k1, k2⟩ := hb (y := s + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have := (hsd (s + ε / 2) (by linarith) (by linarith)).1 (by
    rcases h.eq ((z i).arg + δ * (s + ε / 2)) with e | ⟨j, e⟩
    · linarith
    · by_cases hj : j = i
      · rw [e, hj, H_arg]
        rcases hδ with rfl | rfl
        · rw [one_mul]
        · rw [neg_one_mul, Real.cos_neg]
      · linarith [k1 j hj])
  linarith

/-! ### Sectors -/

/-- a sector with `R ≥ ρ₀` (`cot R ≤ √2`) throughout has area at least `(1 - cos ρ₀) t` -/
theorem sector_far (B : OrthonormalBasis (Fin 3) ℝ V3) {c : ℝ → ℝ} (hc : Continuous c)
    (h0 : ∀ ψ, 0 ≤ c ψ) {p q : ℝ} (hpq : p ≤ q) (hp : -π ≤ p) (hq : q ≤ π)
    (h : ∀ ψ ∈ Ioo p q, c ψ ≤ √2) :
    (1 - cos rho0) * (q - p) ≤ sphereArea.real (sector B c (Ioo p q)) := by
  rw [sector_area B hc h0 measurableSet_Ioo, inter_eq_right.2 (Ioo_subset_Ioo hp hq)]
  have h1 : ∫ _ in Ioo p q, (1 - cos rho0) = (1 - cos rho0) * (q - p) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]; simp; ring
  rw [← h1]
  refine setIntegral_mono_on (by simp) ?_ measurableSet_Ioo fun ψ hψ => ?_
  · exact ((F_continuous.comp hc).integrableOn_Icc (a := p) (b := q)).mono_set Ioo_subset_Icc_self
  · rw [← F_sqrt2]; exact F_anti (h ψ hψ)

/-- `tan h = tan ρ cos t`, `tan R(ψ) = tan h / cos ψ`: in cotangents, `cot R(ψ) = cot h cos ψ` -/
theorem tan_R {h ψ R : ℝ} (hh : tan h ≠ 0) (hψ : cos ψ ≠ 0) (hR : tan R = tan h / cos ψ) :
    (tan R)⁻¹ = (tan h)⁻¹ * cos ψ := by rw [hR]; field_simp

/-- `1 - cos R` in terms of `cot R` -/
theorem F_cot {R : ℝ} (h0 : 0 < R) (h1 : R < π) : F (cos R / sin R) = 1 - cos R := by
  have hs : 0 < sin R := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have e : √(1 + (cos R / sin R) ^ 2) = 1 / sin R := by
    rw [show 1 + (cos R / sin R) ^ 2 = (1 / sin R) ^ 2 by
      field_simp; linear_combination Real.sin_sq_add_cos_sq R, Real.sqrt_sq (by positivity)]
  rw [F, e]; field_simp

/-- for given `t` the area increases with `ρ`: `cot h = cot ρ / cos t` -/
theorem area_increases {ρ ρ' t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 2) (hρ : 0 < ρ) (h : ρ ≤ ρ')
    (h2 : ρ' < π / 2) : T ((tan ρ)⁻¹ / cos t) t ≤ T ((tan ρ')⁻¹ / cos t) t := by
  have hc : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have t1 : 0 < tan ρ := Real.tan_pos_of_pos_of_lt_pi_div_two hρ (by linarith)
  have t2 : tan ρ ≤ tan ρ' := by
    rcases h.eq_or_lt with rfl | h
    · rfl
    · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) h2 h).le
  refine T_anti h0 h1.le ?_
  gcongr

/-- the second angle `β` at `ρ = ρ₀`: from `cot t cot β = cos ρ₀ = √(2/3)` the area
`t + β - π/2` is `b(t)` -/
theorem second_angle {t β : ℝ} (h0 : 0 < t) (h1 : t < π / 2) (hb0 : 0 < β) (hb1 : β < π / 2)
    (h : (tan t)⁻¹ * (tan β)⁻¹ = cos rho0) :
    cos rho0 = √(2 / 3) ∧ t + β - π / 2 = bfun t ∧ T (√2 / cos t) t = t + β - π / 2 := by
  have ht : 0 < tan t := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hβ : 0 < tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hb0 hb1
  have e : √(2 / 3) * tan t = tan (π / 2 - β) := by
    rw [Real.tan_pi_div_two_sub, ← cos_rho0, ← h]; field_simp
  have e2 : t + β - π / 2 = bfun t := by
    rw [bfun, e, Real.arctan_tan (by linarith) (by linarith)]; ring
  exact ⟨cos_rho0, e2, by rw [T_b h0.le h1, e2]⟩

/-- the triangle with `h = π/6` has hypotenuse `ρ₀` at `t = ρ₀` -/
theorem hyp_rho0 : tan (π / 6) = tan rho0 * cos rho0 := by
  rw [Real.tan_eq_sin_div_cos rho0, sin_rho0, Real.tan_pi_div_six,
    div_mul_cancel₀ _ (by rw [cos_rho0]; positivity)]

/-- the area of a long triangle: `b(ρ₀) + (1 - cos ρ₀)(t - ρ₀)` -/
theorem long_tri {c t : ℝ} (h : rho0 ≤ t) (h1 : t < π / 2) (hc : c ≤ √3) :
    bfun rho0 + (1 - cos rho0) * (t - rho0) ≤ T c t := by
  have h0 := rho0_pos.le.trans h
  refine le_trans ?_ (T_anti h0 h1.le hc)
  rw [← T_sqrt3, T, T, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := rho0) (c := t)
    ((Fc_continuous _).intervalIntegrable _ _) ((Fc_continuous _).intervalIntegrable _ _)]
  have : ∫ x in rho0..t, (1 - cos rho0) ≤ ∫ x in rho0..t, F (√3 * cos x) := by
    refine intervalIntegral.integral_mono_on h (by simp)
      ((Fc_continuous _).intervalIntegrable _ _) fun x hx => ?_
    rw [← F_sqrt2]
    apply F_anti
    have : cos x ≤ cos rho0 := Real.cos_le_cos_of_nonneg_of_le_pi rho0_pos.le
      (by linarith [hx.2, Real.pi_pos]) hx.1
    have h3 : √3 * cos rho0 = √2 := by
      rw [← sqrt3_cos]; field_simp [show cos rho0 ≠ 0 by rw [cos_rho0]; positivity]
    rw [← h3]; gcongr
  simp only [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-! ### Adding the sectors -/

/-- `b'` decreases on `[0, ρ₀]` -/
theorem b_deriv_anti : AntitoneOn (fun t => 1 - √(2 / 3) / (1 - 1 / 3 * sin t ^ 2)) (Icc 0 rho0) := by
  intro s hs t ht hst
  have h1 : sin s ≤ sin t := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hs.1, Real.pi_pos]) (ht.2.trans rho0_lt.le) hst
  have h0 : 0 ≤ sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
    (by linarith [hs.2, rho0_lt, Real.pi_pos])
  have h2 : sin s ^ 2 ≤ sin t ^ 2 := by gcongr
  have h3 := Real.sin_sq_le_one t
  have : √(2 / 3) / (1 - 1 / 3 * sin s ^ 2) ≤ √(2 / 3) / (1 - 1 / 3 * sin t ^ 2) := by
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) <;> linarith
  simp only; linarith

/-- six right triangles with leg `π/6` (`cot = √3`) and hypotenuse `ρ₀` have area `σ` together -/
theorem six_triangles : 6 * T √3 rho0 = sig ∧ (tan (π / 6))⁻¹ = √3 := by
  refine ⟨by rw [T_sqrt3, b_rho0]; ring, ?_⟩
  rw [Real.tan_pi_div_six, one_div, inv_inv]

/-- `2π = 10ρ₀ + (2π - 5A)` and `0 < 2π - 5A < ρ₀` -/
theorem two_pi_split : 2 * π = 10 * rho0 + (2 * π - 5 * Astar) ∧ 0 < 2 * π - 5 * Astar ∧
    2 * π - 5 * Astar < rho0 := ⟨by unfold rho0; ring, Ggap_pos, Ggap_lt⟩

/-- `2πκ + ε(2π) = 10 b(ρ₀) + b(2π - 5A)`, the right side of (eq:cellarea) -/
theorem total : kap * (2 * π) + eps (2 * π) = 10 * bfun rho0 + bfun (2 * π - 5 * Astar) := by
  rw [kap_eps_two_pi, b_rho0]; ring

/-- the values: `.94217 < (5/3)σ + b(2π - 5A) < .94218` -/
theorem cellarea_value : 0.94217 < 5 / 3 * sig + bfun (2 * π - 5 * Astar) ∧
    5 / 3 * sig + bfun (2 * π - 5 * Astar) < 0.94218 :=
  ⟨cellarea_num, by unfold sig bfun Astar; num_bound⟩

/-- the set in the lemma has area at most `4π - .94217 d`, and less if `d ≥ 1` -/
theorem exposed_lt {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1)
    (hij : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2) :
    sphereArea.real {u : Metric.sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63} ≤ 4 * π - 0.94217 * d ∧
      (d ≠ 0 → sphereArea.real {u : Metric.sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63} <
        4 * π - 0.94217 * d) := by
  have h := exposed_le hw hij
  have hk := cellarea_num
  refine ⟨h.trans ?_, fun hd => h.trans_lt ?_⟩
  · have : (0 : ℝ) ≤ d := by positivity
    nlinarith
  · have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    nlinarith

/-- at `d = 11` this is below `2.2026`; when `d` decreases by one it grows by `.94217 < 2.2026` -/
theorem last_numbers : 4 * π - 0.94217 * 11 < 2.2026 ∧
    (∀ d : ℝ, 4 * π - 0.94217 * (d - 1) = 4 * π - 0.94217 * d + 0.94217) ∧
      (0.94217 : ℝ) < 2.2026 :=
  ⟨by num_bound, fun d => by ring, by norm_num⟩

end
end KeplerHand.Cons.Exposed.Printed
