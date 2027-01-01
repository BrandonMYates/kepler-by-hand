module

public import KeplerHand.Cons.ExposedArc
public import KeplerHand.Cons.ExposedSphere
public import KeplerHand.LegendreInt

/-! # Lemma 24.1, the area of the exposed set, with (eq:cellarea)

`cellArea : CellArea` and `exposedArea : ExposedArea`. The cell `Z_i` is seen from `w i` in polar
coordinates (`ExposedSphere`), cut into sectors (`ExposedArc`), and every sector is bounded by
`κ t + ε(t)` (`ExposedTri`, `ExposedB`). -/

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace KeplerHand.Cons.Exposed
noncomputable section

theorem exists_frame0 (v : V3) (hv : ‖v‖ = 1) : ∃ B : OrthonormalBasis (Fin 3) ℝ V3, B 0 = v := by
  obtain ⟨b, hb⟩ := LegendreInt.exists_frame v hv
  exact ⟨b.reindex (Equiv.swap 0 2), by simp [hb]⟩

theorem inner_frame (B : OrthonormalBasis (Fin 3) ℝ V3) (u v : V3) :
    ⟪u, v⟫ = ⟪B 0, u⟫ * ⟪B 0, v⟫ + ‖zc B u‖ * H (zc B v) (Complex.arg (zc B u)) := by
  have h := B.sum_inner_mul_inner u v
  rw [Fin.sum_univ_three] at h
  have e1 := Complex.norm_mul_cos_arg (zc B u)
  have e2 := Complex.norm_mul_sin_arg (zc B u)
  have c (i : Fin 3) : ⟪u, B i⟫ = ⟪B i, u⟫ := real_inner_comm _ _
  rw [← h, H, c 0, c 1, c 2]
  have r1 : (zc B u).re = ⟪B 1, u⟫ := rfl
  have r2 : (zc B u).im = ⟪B 2, u⟫ := rfl
  have r3 : (zc B v).re = ⟪B 1, v⟫ := rfl
  have r4 : (zc B v).im = ⟪B 2, v⟫ := rfl
  rw [r1] at e1; rw [r2] at e2; rw [r3, r4]
  linear_combination -(⟪B 1, v⟫ * e1) - ⟪B 2, v⟫ * e2

/-- `cot α` for `cos α = .63` -/
def cotα : ℝ := 0.63 / √0.6031

theorem cotα_num : 0 < cotα ∧ cotα < √2 := by unfold cotα; constructor <;> num_bound

/-- (eq:cellarea), the number -/
theorem cellarea_num : 0.94217 < 5 / 3 * sig + bfun (2 * π - 5 * Astar) := by
  unfold sig bfun Astar; num_bound

/-- Corners: there is no point at distance less than `ρ₀` from three points at mutual distances at
least `π/3`. Here `cot ρ₀ = √2`, and the point `x/√3` is at distance `ρ₀` from `p`. -/
theorem three_near {p q r x : V3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : ⟪p, q⟫ ≤ 1 / 2) (hpr : ⟪p, r⟫ ≤ 1 / 2) (hqr : ⟪q, r⟫ ≤ 1 / 2) (hx : ‖x‖ ^ 2 = 3)
    (h1 : √2 ≤ ⟪x, p⟫) (h2 : √2 < ⟪x, q⟫) (h3 : √2 < ⟪x, r⟫) : False := by
  have h := abs_real_inner_le_norm x (p + q + r)
  have hs : ‖p + q + r‖ ^ 2 ≤ 6 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hp, hq, hr]; linarith
  have h2' : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : 3 * √2 < ⟪x, p + q + r⟫ := by rw [inner_add_right, inner_add_right]; linarith
  have h5 : 3 * √2 < ‖x‖ * ‖p + q + r‖ := h4.trans_le ((le_abs_self _).trans h)
  have h6 : (3 * √2) ^ 2 < (‖x‖ * ‖p + q + r‖) ^ 2 := by gcongr
  rw [mul_pow, mul_pow, hx, hsq] at h6
  linarith

section cell
variable {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1) (hij : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2)

/-- the cell `Z_i` -/
def cell (w : Fin d → V3) (i : Fin d) : Set (Metric.sphere (0 : V3) 1) :=
  {u | 0.63 ≤ ⟪(u : V3), w i⟫ ∧ ∀ j, ⟪(u : V3), w j⟫ ≤ ⟪(u : V3), w i⟫}

/-- the side towards `w j`: `cot` of the leg and direction of the foot, seen from `B 0` -/
def foot (w : Fin d → V3) (B : OrthonormalBasis (Fin 3) ℝ V3) (j : Fin d) : ℂ :=
  zc B (w j) / ((1 - ⟪B 0, w j⟫ : ℝ) : ℂ)

/-- `cot R(ψ)` -/
def bdry (w : Fin d → V3) (B : OrthonormalBasis (Fin 3) ℝ V3) (i : Fin d) (ψ : ℝ) : ℝ :=
  (Finset.univ : Finset (Option {j // j ≠ i})).sup' ⟨none, Finset.mem_univ _⟩
    fun o => o.elim cotα fun j => H (foot w B j) ψ

theorem H_div (z : ℂ) (r ψ : ℝ) : H (z / (r : ℂ)) ψ = H z ψ / r := by
  simp only [H, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring

theorem bdry_periodic (w : Fin d → V3) (B : OrthonormalBasis (Fin 3) ℝ V3) (i : Fin d) :
    Function.Periodic (bdry w B i) (2 * π) := by
  intro ψ
  have : (fun o : Option {j // j ≠ i} => o.elim cotα fun j => H (foot w B j) (ψ + 2 * π)) =
      fun o => o.elim cotα fun j => H (foot w B j) ψ := by
    funext o
    rcases o with _ | j
    · simp only [Option.elim_none]
    · simp only [Option.elim_some]; exact H_periodic (foot w B j) ψ
  unfold bdry
  rw [this]

theorem region_F (B : OrthonormalBasis (Fin 3) ℝ V3) {c : ℝ → ℝ} (hc : Continuous c)
    (h0 : ∀ ψ, 0 ≤ c ψ) : sphereArea.real (region B c) = ∫ ψ in (-π)..π, F (c ψ) :=
  region_area B hc h0

include hw hij

theorem bdry_ok {B : OrthonormalBasis (Fin 3) ℝ V3} {i : Fin d} (hB : B 0 = w i) :
    Bdry (fun j : {j // j ≠ i} => foot w B j) cotα (bdry w B i) := by
  have ha (j : {j // j ≠ i}) : ⟪B 0, w j⟫ ≤ 1 / 2 := by rw [hB]; exact hij _ _ j.2.symm
  have hval (j : {j // j ≠ i}) (ψ : ℝ) : H (zc B (w j)) ψ = (1 - ⟪B 0, w j⟫) * H (foot w B j) ψ := by
    rw [foot, H_div]; field_simp [show (1 - ⟪B 0, w j⟫) ≠ 0 by linarith [ha j]]
  refine ⟨cotα_num.1, cotα_num.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 := ha j
    have h2 := norm_sq_frame B (w j)
    rw [hw] at h2
    have h0 : 0 < 1 - ⟪B 0, w j⟫ := by linarith
    apply Real.le_sqrt_of_sq_le
    rw [foot, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, div_pow,
      div_le_iff₀ (by positivity)]
    nlinarith
  · refine Continuous.finset_sup'_apply _ fun o _ => ?_
    cases o with
    | none => exact continuous_const
    | some j => exact H_continuous _
  · intro ψ
    exact Finset.le_sup' (fun o : Option {j // j ≠ i} => o.elim cotα fun j => H (foot w B j) ψ)
      (Finset.mem_univ none)
  · intro j ψ
    exact Finset.le_sup' (fun o : Option {j // j ≠ i} => o.elim cotα fun j => H (foot w B j) ψ)
      (Finset.mem_univ (some j))
  · intro ψ
    obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Option {j // j ≠ i})))
      ⟨none, Finset.mem_univ _⟩ (fun o => o.elim cotα fun j => H (foot w B j) ψ)
    cases o with
    | none => exact Or.inl ho
    | some j => exact Or.inr ⟨j, ho⟩
  · intro ψ j k hjk h1
    by_contra h2
    push Not at h2
    let x : V3 := √2 • B 0 + cos ψ • B 1 + sin ψ • B 2
    have o (i j) (hij : i ≠ j) : ⟪B i, B j⟫ = 0 := B.orthonormal.2 hij
    have n (i) : ⟪B i, B i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, B.orthonormal.1 i]; norm_num
    have hx : ‖x‖ ^ 2 = 3 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, n,
        o _ _ (show (0 : Fin 3) ≠ 1 by decide), o _ _ (show (0 : Fin 3) ≠ 2 by decide),
        o _ _ (show (1 : Fin 3) ≠ 0 by decide), o _ _ (show (1 : Fin 3) ≠ 2 by decide),
        o _ _ (show (2 : Fin 3) ≠ 0 by decide), o _ _ (show (2 : Fin 3) ≠ 1 by decide)]
      linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num) + Real.sin_sq_add_cos_sq ψ
    have hin (l : {j // j ≠ i}) : ⟪x, w l⟫ = √2 * ⟪B 0, w l⟫ + H (zc B (w l)) ψ := by
      simp only [x, inner_add_left, real_inner_smul_left, H, zc]; ring
    have hgt (l : {j // j ≠ i}) (h : √2 < H (foot w B l) ψ) : √2 < ⟪x, w l⟫ := by
      rw [hin, hval]
      nlinarith [ha l]
    refine three_near (hw i) (hw j) (hw k) (hij _ _ j.2.symm) (hij _ _ k.2.symm)
      (hij _ _ fun e => hjk (Subtype.ext e)) hx ?_ (hgt j h1) (hgt k h2)
    rw [← hB]
    simp [x, inner_add_left, real_inner_smul_left, o]

omit hij in
theorem cell_eq (hij : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2)
    {B : OrthonormalBasis (Fin 3) ℝ V3} {i : Fin d} (hB : B 0 = w i) :
    cell w i = region B (bdry w B i) := by
  have hOK := bdry_ok hw hij hB
  ext u
  have hu : ‖(u : V3)‖ = 1 := by simp
  have hn := norm_sq_frame B u
  rw [hu] at hn
  have hz := norm_nonneg (zc B u)
  have hside (j : {j // j ≠ i}) : H (foot w B j) (Complex.arg (zc B u)) * ‖zc B u‖ ≤ ⟪B 0, (u : V3)⟫ ↔
      ⟪(u : V3), w j⟫ ≤ ⟪(u : V3), w i⟫ := by
    have ha : 0 < 1 - ⟪B 0, w j⟫ := by
      have := hij _ _ j.2.symm; rw [← hB] at this; linarith
    rw [inner_frame B u (w j), foot, H_div, ← hB, real_inner_comm (B 0) (u : V3), div_mul_eq_mul_div,
      div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  have hsq : (0 : ℝ) < √0.6031 := by positivity
  have hsq2 : √0.6031 ^ 2 = (0.6031 : ℝ) := Real.sq_sqrt (by norm_num)
  have hcirc : cotα * ‖zc B u‖ ≤ ⟪B 0, (u : V3)⟫ ↔ 0.63 ≤ ⟪(u : V3), w i⟫ := by
    rw [← hB, real_inner_comm (B 0) (u : V3), cotα, div_mul_eq_mul_div, div_le_iff₀ hsq]
    constructor <;> intro h
    · by_contra hc
      push Not at hc
      have h0 : 0 ≤ ⟪B 0, (u : V3)⟫ := by
        have : 0 ≤ 0.63 * ‖zc B u‖ := by positivity
        exact nonneg_of_mul_nonneg_left (this.trans h) hsq
      have : √0.6031 < ‖zc B u‖ := lt_of_pow_lt_pow_left₀ 2 hz (by rw [hsq2]; nlinarith)
      nlinarith
    · have : ‖zc B u‖ ≤ √0.6031 := Real.le_sqrt_of_sq_le (by nlinarith)
      nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    show bdry w B i _ * _ ≤ _
    rcases hOK.eq (Complex.arg (zc B u)) with e | ⟨j, e⟩
    · rw [e]; exact hcirc.2 h1
    · rw [e]; exact (hside j).2 (h2 j)
  · intro h
    have h : bdry w B i (Complex.arg (zc B u)) * ‖zc B u‖ ≤ ⟪B 0, (u : V3)⟫ := h
    refine ⟨hcirc.1 ((mul_le_mul_of_nonneg_right (hOK.ge _) hz).trans h), fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj]
    · exact (hside ⟨j, hj⟩).1 ((mul_le_mul_of_nonneg_right (hOK.geH ⟨j, hj⟩ _) hz).trans h)

theorem cell_area (i : Fin d) :
    5 / 3 * sig + bfun (2 * π - 5 * Astar) ≤ sphereArea.real (cell w i) := by
  obtain ⟨B, hB⟩ := exists_frame0 (w i) (hw i)
  have hOK := bdry_ok hw hij hB
  have h0 (ψ : ℝ) : 0 ≤ bdry w B i ψ := hOK.pos.le.trans (hOK.ge ψ)
  rw [cell_eq hw hij hB, region_F B hOK.cont h0]
  exact hOK.area (bdry_periodic w B i)

end cell

/-- (eq:cellarea): `|Z_i| ≥ (5/3) σ + b(2π - 5A) > .94217` -/
theorem cellArea : CellArea := ⟨cellarea_num, fun _ _ hw hij i => cell_area hw hij i⟩

/-- a great circle has area `0` -/
theorem circle_null {v : V3} (hv : v ≠ 0) :
    sphereArea {u : Metric.sphere (0 : V3) 1 | ⟪v, (u : V3)⟫ = 0} = 0 := by
  have hm : MeasurableSet {u : Metric.sphere (0 : V3) 1 | ⟪v, (u : V3)⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [sphereArea, Measure.toSphere_apply' _ hm]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ((ℝ ∙ v)ᗮ : Submodule ℝ V3)) ?_
    (Measure.addHaar_submodule _ _ ?_))
  · rintro _ ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hu : ⟪v, (u : V3)⟫ = 0 := hu
    simp only [inner_smul_right, hu, mul_zero]
  · intro h
    have : v ∈ (ℝ ∙ v)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
    exact hv this

theorem sphere_total : sphereArea.real univ = 4 * π := by
  rw [sphereArea, Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul]
  simp
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

instance : IsFiniteMeasure sphereArea := by unfold sphereArea; infer_instance

/-- the cells cover the complement of the set in the lemma, and only that -/
theorem cells_cover {d : ℕ} (w : Fin d → V3) :
    ⋃ i, cell w i = {u : Metric.sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63}ᶜ := by
  ext u
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_forall, not_lt]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, hi.1⟩, fun ⟨i, hc⟩ => ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪(u : V3), w j⟫)
    ⟨i, Finset.mem_univ i⟩
  exact ⟨k, hc.trans (hk i (Finset.mem_univ i)), fun j => hk j (Finset.mem_univ j)⟩

/-- the cells overlap only in boundaries -/
theorem cells_overlap {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1)
    (hij : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2) {i j : Fin d} (hne : i ≠ j) :
    sphereArea (cell w i ∩ cell w j) = 0 := by
  have hv : w i - w j ≠ 0 := by
    intro e
    have h1 := hij i j hne
    rw [← sub_eq_zero.1 e, real_inner_self_eq_norm_sq, hw i] at h1
    norm_num at h1
  refine measure_mono_null ?_ (circle_null hv)
  rintro u ⟨h1, h2⟩
  show ⟪w i - w j, (u : V3)⟫ = 0
  rw [inner_sub_left, real_inner_comm, real_inner_comm (u : V3) (w j)]
  linarith [h1.2 j, h2.2 i]

/-- the set in the lemma has area at most `4π - d ((5/3) σ + b(2π - 5A))` -/
theorem exposed_le {d : ℕ} {w : Fin d → V3} (hw : ∀ i, ‖w i‖ = 1)
    (hij : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2) :
    sphereArea.real {u : Metric.sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63} ≤
      4 * π - d * (5 / 3 * sig + bfun (2 * π - 5 * Astar)) := by
  have mc (i : Fin d) : MeasurableSet (cell w i) := by
    have : cell w i = {u : Metric.sphere (0 : V3) 1 | 0.63 ≤ ⟪(u : V3), w i⟫} ∩ ⋂ j, {u : Metric.sphere (0 : V3) 1 | ⟪(u : V3), w j⟫ ≤ ⟪(u : V3), w i⟫} := by
      ext u; simp [cell]
    rw [this]
    exact (measurableSet_le measurable_const (by fun_prop)).inter
      (MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop))
  set E := {u : Metric.sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63}
  have hE : E = (⋃ i ∈ (Finset.univ : Finset (Fin d)), cell w i)ᶜ := by
    have h := cells_cover w
    simp only [Finset.mem_univ, iUnion_true]
    rw [h, compl_compl]
  have hdis : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      (Function.onFun (AEDisjoint sphereArea) (cell w)) :=
    fun i _ j _ hne => cells_overlap hw hij hne
  have hsum := measureReal_biUnion_finset₀ hdis fun i _ => (mc i).nullMeasurableSet
  have hcomp := measureReal_add_measureReal_compl (μ := sphereArea)
    (Finset.measurableSet_biUnion Finset.univ fun i _ => mc i)
  rw [← hE, hsum, sphere_total] at hcomp
  have hlow : (d : ℝ) * (5 / 3 * sig + bfun (2 * π - 5 * Astar)) ≤
      ∑ i : Fin d, sphereArea.real (cell w i) := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => sphereArea.real (cell w i))
      (5 / 3 * sig + bfun (2 * π - 5 * Astar)) fun i _ => cell_area hw hij i
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  linarith

/-- **Lemma 24.1.** -/
theorem exposedArea : ExposedArea := by
  intro d w hd hw hij
  have h := exposed_le hw hij
  have hd' : (d : ℝ) ≤ 11 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have := Real.pi_lt_d6
  nlinarith [mul_le_mul_of_nonneg_left cellarea_num.le hd0]

end
end KeplerHand.Cons.Exposed

namespace KeplerHand.Cons
open MeasureTheory

/-- (eq:cellarea) -/
theorem cellArea : CellArea := Exposed.cellArea
/-- Lemma 24.1 -/
theorem exposedArea : ExposedArea := Exposed.exposedArea
theorem sphere_total : sphereArea.real Set.univ = 4 * Real.pi := Exposed.sphere_total

end KeplerHand.Cons
