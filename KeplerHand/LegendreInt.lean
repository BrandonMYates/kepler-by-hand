module

public import KeplerHand.LegendreInt2

/-! Part 3: `∫_{S²} H_v(x) H_x(y) dS(x) = c_j H_v(y)` with `c_j > 0`, and the Gram matrix. -/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators Pointwise

namespace KeplerHand
namespace LegendreInt

/-- The unit sphere, with its surface measure. -/
noncomputable abbrev S2 : Set V3 := Metric.sphere (0 : V3) 1
/-- The surface measure. -/
noncomputable abbrev dS : Measure S2 := (volume : Measure V3).toSphere

/-! ### Rotation invariance of the surface measure -/

/-- An isometry acts on the sphere. -/
def act (g : V3 ≃ₗᵢ[ℝ] V3) (x : S2) : S2 := ⟨g x, by simp⟩

theorem continuous_act (g : V3 ≃ₗᵢ[ℝ] V3) : Continuous (act g) :=
  (g.continuous.comp continuous_subtypeVal).subtype_mk _

theorem mp_act (g : V3 ≃ₗᵢ[ℝ] V3) : MeasurePreserving (act g) dS dS := by
  refine ⟨(continuous_act g).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_act g).measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((continuous_act g).measurable hs)]
  congr 1
  conv_rhs => rw [← (g.measurePreserving).measure_preimage_equiv (f := g.toHomeomorph.toMeasurableEquiv)]
  congr 1
  ext x
  change _ ↔ g x ∈ Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set V3)
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨act g y, hy, rfl⟩, (g.map_smul r y).symm⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨act g.symm y, ?_, rfl⟩, ?_⟩
    · have : act g (act g.symm y) = y := Subtype.ext (g.apply_symm_apply _)
      rwa [this]
    · apply g.injective
      change g (r • g.symm (y : V3)) = g x
      rw [g.map_smul, g.apply_symm_apply]; exact h

theorem integral_act (g : V3 ≃ₗᵢ[ℝ] V3) {f : S2 → ℝ} (hf : Continuous f) :
    ∫ x, f (act g x) ∂dS = ∫ x, f x ∂dS := by
  conv_rhs => rw [← (mp_act g).map_eq]
  rw [integral_map (continuous_act g).measurable.aemeasurable hf.aestronglyMeasurable]

theorem integrable_cont {f : S2 → ℝ} (hf : Continuous f) : Integrable f dS :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### Frames and rotations -/

theorem exists_frame (v : V3) (hv : ‖v‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ V3, b 2 = v := by
  have h : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 rfl⟩

/-- The pole. -/
noncomputable def e3 : V3 := !₂[0, 0, 1]

theorem inner_e3 (y : V3) : (inner ℝ e3 y : ℝ) = y 2 := by simp [inner_V3, e3]

theorem norm_e3 : ‖e3‖ = 1 := by
  have : ‖e3‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e3]; simp [e3]
  nlinarith [norm_nonneg e3]

theorem exists_isometry (v : V3) (hv : ‖v‖ = 1) : ∃ g : V3 ≃ₗᵢ[ℝ] V3, g e3 = v := by
  obtain ⟨b, hb⟩ := exists_frame v hv
  obtain ⟨b', hb'⟩ := exists_frame e3 norm_e3
  exact ⟨b'.equiv b (Equiv.refl _), by rw [← hb', OrthonormalBasis.equiv_apply_basis]; simpa⟩

/-- The rotation through `θ` about the third axis. -/
theorem exists_rot (θ : ℝ) : ∃ g : V3 ≃ₗᵢ[ℝ] V3, ∀ y : V3,
    g y = !₂[Real.cos θ * y 0 - Real.sin θ * y 1, Real.sin θ * y 0 + Real.cos θ * y 1, y 2] := by
  let f : V3 →ₗ[ℝ] V3 :=
    { toFun := fun y =>
        !₂[Real.cos θ * y 0 - Real.sin θ * y 1, Real.sin θ * y 0 + Real.cos θ * y 1, y 2]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  have hf : ∀ y, ‖f y‖ = ‖y‖ := by
    intro y
    have : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_V3, inner_V3]
      simp [f]
      linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  exact ⟨LinearIsometryEquiv.ofSurjective ⟨f, hf⟩
    (LinearMap.surjective_of_injective (f := f)
      (LinearIsometry.injective ⟨f, hf⟩)), fun y => rfl⟩

/-! ### The kernel as a polynomial in `y` with coefficients continuous in `x` -/

/-- `H_x(y)` as a function of `x, y` for `|x| = 1`. -/
noncomputable def K (j : ℕ) (x y : V3) : ℝ := sol j (inner ℝ x y : ℝ) (‖y‖ ^ 2)

/-- `K` is the circle average. -/
theorem K_eq_H (j : ℕ) (b : OrthonormalBasis (Fin 3) ℝ V3) (y : V3) :
    ((K j (b 2) y : ℝ) : ℂ) = H j (b 2) (b 0) (b 1) y := (H_eq_sol j b y).symm

theorem K_act (j : ℕ) (g : V3 ≃ₗᵢ[ℝ] V3) (x y : V3) : K j (g x) (g y) = K j x y := by
  simp [K]

theorem continuous_sol {T : Type*} [TopologicalSpace T] {t r : T → ℝ} (ht : Continuous t)
    (hr : Continuous r) : ∀ j, Continuous fun x => sol j (t x) (r x)
  | 0 => continuous_const
  | 1 => ht
  | j + 2 => by
    simp only [sol]
    exact ((((ht.mul (continuous_sol ht hr (j + 1))).const_smul (2 * (j : ℝ) + 3)).sub
      ((hr.mul (continuous_sol ht hr j)).const_smul ((j : ℝ) + 1))).const_smul ((j : ℝ) + 2)⁻¹)

theorem continuous_K (j : ℕ) (y : V3) : Continuous fun x : S2 => K j x y :=
  continuous_sol (by fun_prop) continuous_const j

noncomputable def coordS (i : Fin 3) : C(S2, ℝ) := ⟨fun x => (x : V3) i, by fun_prop⟩

/-- `y ↦ H_x(y)`, a polynomial whose coefficients are continuous functions of `x`. -/
noncomputable def Kpoly (j : ℕ) : MvPolynomial (Fin 3) C(S2, ℝ) :=
  sol j (∑ i, C (coordS i) * X i) (∑ i, X i ^ 2)

/-- Evaluation of the coefficients at `x`. -/
noncomputable def evS (x : S2) : C(S2, ℝ) →ₐ[ℝ] ℝ := ContinuousMap.evalAlgHom ℝ ℝ x

theorem norm_sq_V3 (y : V3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_V3]; ring

theorem eval_map_Kpoly (j : ℕ) (x : S2) (y : V3) :
    eval (fun i => y i) (map (evS x : C(S2, ℝ) →+* ℝ) (Kpoly j)) = K j x y := by
  have h1 := map_sol (mapAlgHom (σ := Fin 3) (evS x)) (∑ i, C (coordS i) * X i) (∑ i, X i ^ 2) j
  have h2 := map_sol (aeval (R := ℝ) (fun i => y i)) (mapAlgHom (σ := Fin 3) (evS x)
    (∑ i, C (coordS i) * X i)) (mapAlgHom (σ := Fin 3) (evS x) (∑ i, X i ^ 2)) j
  rw [← h1] at h2
  have h3 : eval (fun i => y i) (map (evS x : C(S2, ℝ) →+* ℝ) (Kpoly j))
      = aeval (R := ℝ) (fun i => y i) (mapAlgHom (σ := Fin 3) (evS x) (Kpoly j)) := by
    rw [aeval_eq_eval]; rfl
  rw [h3, Kpoly, h2, K]
  congr 1
  · simp [inner_V3, Fin.sum_univ_three, evS, coordS]
  · simp [norm_sq_V3, Fin.sum_univ_three]

/-- For each `x` it is the averaged polynomial. -/
theorem map_Kpoly (j : ℕ) (b : OrthonormalBasis (Fin 3) ℝ V3) (x : S2) (hx : b 2 = x) :
    map (evS x : C(S2, ℝ) →+* ℝ) (Kpoly j) = Hpoly j (b 2) (b 0) (b 1) := by
  apply MvPolynomial.funext
  intro y
  have h1 := eval_map_Kpoly j x (WithLp.toLp 2 y)
  have h2 := eval_Hpoly j (b 2) (b 0) (b 1) (WithLp.toLp 2 y)
  rw [← K_eq_H, Complex.ofReal_re, hx] at h2
  have hy : (fun i => (WithLp.toLp 2 y : V3) i) = y := rfl
  rw [hy] at h1 h2
  rw [h1, ← h2, hx]

theorem map_lap {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (f : A →+* B)
    (p : MvPolynomial (Fin 3) A) : map f (lap p) = lap (map f p) := by
  simp only [lap, map_sum, pderiv_map]

theorem ext_evS {p q : MvPolynomial (Fin 3) C(S2, ℝ)}
    (h : ∀ x, map (evS x : C(S2, ℝ) →+* ℝ) p = map (evS x : C(S2, ℝ) →+* ℝ) q) : p = q := by
  ext m x
  have := congrArg (fun q => q.coeff m) (h x)
  simpa [coeff_map, evS] using this

theorem lap_Kpoly (j : ℕ) : lap (Kpoly j) = 0 := by
  apply ext_evS
  intro x
  obtain ⟨b, hb⟩ := exists_frame x (by simp)
  rw [map_lap, map_Kpoly j b x hb, lap_Hpoly, map_zero]

theorem Kpoly_homog (j : ℕ) : (Kpoly j).IsHomogeneous j := by
  intro m hm
  obtain ⟨x, hx⟩ : ∃ x, (Kpoly j).coeff m x ≠ 0 := by
    by_contra h; push Not at h
    exact hm (ContinuousMap.ext h)
  obtain ⟨b, hb⟩ := exists_frame x (by simp)
  refine Hpoly_homog j (b 2) (b 0) (b 1) (d := m) ?_
  rw [← map_Kpoly j b x hb, coeff_map]
  exact hx

/-! ### The reproducing identity -/

/-- `f ↦ ∫ H_v(x) f(x) dS(x)` for `v` the third axis. -/
noncomputable def sphL (j : ℕ) : C(S2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x : S2, K j x e3 * f x ∂dS
  map_add' f g := by
    simp only [add_apply, mul_add]
    exact integral_add (integrable_cont ((continuous_K j e3).mul f.continuous))
      (integrable_cont ((continuous_K j e3).mul g.continuous))
  map_smul' c f := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
    rw [integral_const_mul]

/-- `c_j = ∫ H_v(x)² dS(x)`. -/
noncomputable def cj (j : ℕ) : ℝ := ∫ x : S2, K j x e3 ^ 2 ∂dS

/-- `F(y) = ∫ H_v(x) H_x(y) dS(x)` as a polynomial. -/
theorem eval_F (j : ℕ) (y : V3) :
    eval (fun i => y i) (avg (sphL j) (Kpoly j)) = ∫ x : S2, K j x e3 * K j x y ∂dS := by
  rw [eval_avg]
  simp only [sphL, LinearMap.coe_mk, AddHom.coe_mk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  rw [← eval_map_Kpoly, eval_map]
  change evS x (eval _ (Kpoly j)) = _
  rw [← eval₂_id, ← RingHom.coe_coe (evS x), hom_eval₂]
  congr 1

theorem norm_S2 (x : S2) : ‖(x : V3)‖ = 1 := by simp

/-- `H_x(y) = H_y(x)` on the unit sphere. -/
theorem K_eq_legP (j : ℕ) (x y : V3) (hy : ‖y‖ = 1) : K j x y = legP j (inner ℝ x y) := by
  rw [K, hy, one_pow, sol_one]

theorem K_symm (j : ℕ) (x y : V3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : K j x y = K j y x := by
  rw [K_eq_legP j x y hy, K_eq_legP j y x hx, real_inner_comm]

theorem rotInv_of {p : MvPolynomial (Fin 3) ℝ}
    (h : ∀ g : V3 ≃ₗᵢ[ℝ] V3, g e3 = e3 → ∀ y : V3,
      eval (fun i => g y i) p = eval (fun i => y i) p) : RotInv p := by
  intro θ x y z
  obtain ⟨g, hg⟩ := exists_rot θ
  have h1 := h g (by rw [hg]; ext i; fin_cases i <;> simp [e3]) !₂[x, y, z]
  rw [hg] at h1
  have e1 : (![Real.cos θ * x - Real.sin θ * y, Real.sin θ * x + Real.cos θ * y, z] : Fin 3 → ℝ)
      = fun i => (!₂[Real.cos θ * x - Real.sin θ * y, Real.sin θ * x + Real.cos θ * y, z] : V3) i := rfl
  rw [e1]
  exact h1

/-- The identity `∫ H_v(x) H_x(y) dS(x) = c_j H_v(y)` at the third axis, for every `y`. -/
theorem reproducing_pole (j : ℕ) (y : V3) :
    ∫ x : S2, K j x e3 * K j x y ∂dS = cj j * K j e3 y := by
  obtain ⟨b, hb⟩ := exists_frame e3 norm_e3
  set p := avg (sphL j) (Kpoly j) - C (cj j) * Hpoly j (b 2) (b 0) (b 1) with hp
  have hH : ∀ y : V3, eval (fun i => y i) (Hpoly j (b 2) (b 0) (b 1)) = K j e3 y := fun y => by
    rw [eval_Hpoly, ← K_eq_H, Complex.ofReal_re, hb]
  have hev : ∀ y : V3, eval (fun i => y i) p
      = (∫ x : S2, K j x e3 * K j x y ∂dS) - cj j * K j e3 y := fun y => by
    rw [hp, map_sub, map_mul, eval_C, eval_F, hH]
  have h0 : p = 0 := by
    apply eq_zero_of_pole (j := j)
    · exact (avg_homog _ (Kpoly_homog j)).sub (by
        simpa using (isHomogeneous_C _ (cj j)).mul (Hpoly_homog j (b 2) (b 0) (b 1)))
    · apply rotInv_of
      intro g hg y
      rw [hev, hev]
      congr 1
      · rw [← integral_act g (f := fun x : S2 => K j x e3 * K j x (g y))
          ((continuous_K j e3).mul (continuous_K j (g y)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change K j (g x) e3 * K j (g x) (g y) = _
        rw [K_act]
        congr 1
        conv_lhs => rw [← hg]
        rw [K_act]
      · conv_lhs => rw [← hg]
        rw [K_act]
    · have h1 : lap (C (cj j) * Hpoly j (b 2) (b 0) (b 1)) = 0 := by
        have := lap_Hpoly j b
        simp only [lap] at this ⊢
        simp only [C_mul', Derivation.map_smul]
        rw [← Finset.smul_sum, this, smul_zero]
      have h2 : lap (avg (sphL j) (Kpoly j)) = 0 := by
        rw [lap_avg, lap_Kpoly]; simp [avg]
      simp only [lap, hp, map_sub, Finset.sum_sub_distrib] at h1 h2 ⊢
      rw [h1, h2, sub_zero]
    · have h1 := hev e3
      have h2 : (fun i => e3 i) = (![0, 0, 1] : Fin 3 → ℝ) := by
        ext i; fin_cases i <;> simp [e3]
      rw [h2] at h1
      rw [h1, K_eq_legP j e3 e3 norm_e3, real_inner_self_eq_norm_sq, norm_e3, one_pow, legP_one, cj]
      simp [pow_two]
  have := hev y
  rw [h0, map_zero] at this
  linarith

/-- `c_j > 0`. -/
theorem cj_pos (j : ℕ) : 0 < cj j := by
  have hc : Continuous fun x : S2 => K j x e3 ^ 2 := (continuous_K j e3).pow 2
  apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (x := ⟨e3, by simp [norm_e3]⟩)
  simp only
  rw [K_eq_legP j e3 e3 norm_e3, real_inner_self_eq_norm_sq, norm_e3, one_pow, legP_one]
  norm_num

/-- `∫ H_v(x) H_x(y) dS(x) = c_j H_v(y)` for all unit `v` and every `y`; the constant is the same. -/
theorem reproducing (j : ℕ) (v y : V3) (hv : ‖v‖ = 1) :
    ∫ x : S2, K j v x * K j x y ∂dS = cj j * K j v y := by
  obtain ⟨g, hg⟩ := exists_isometry v hv
  have h := reproducing_pole j (g.symm y)
  have h2 : K j e3 (g.symm y) = K j v y := by
    rw [← K_act j g, hg, g.apply_symm_apply]
  rw [h2] at h
  rw [← h, ← integral_act g (f := fun x : S2 => K j v x * K j x y)
    ((continuous_K j v).congr (fun x => K_symm j x v (norm_S2 x) hv) |>.mul (continuous_K j y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change K j v (g x) * K j (g x) y = _
  have e1 : K j v (g x) = K j x e3 := by
    conv_lhs => rw [← hg]
    rw [K_act, K_symm j _ _ norm_e3 (norm_S2 x)]
  have e2 : K j (g x) y = K j x (g.symm y) := by
    conv_lhs => rw [← g.apply_symm_apply y]
    rw [K_act]
  rw [e1, e2]

/-- The Legendre matrices are Gram matrices: `c_j P_j(v·y) = ⟨H_v, H_y⟩` in `L²(S²)`. -/
theorem gram (j : ℕ) (v y : V3) (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) :
    legP j (inner ℝ v y) = (cj j)⁻¹ * ∫ x : S2, K j x v * K j x y ∂dS := by
  have h := reproducing j v y hv
  rw [K_eq_legP j v y hy] at h
  simp only [fun x : S2 => K_symm j v x hv (norm_S2 x)] at h
  rw [h, inv_mul_cancel_left₀ (cj_pos j).ne']

theorem legendrePSD_all : ∀ (j n : ℕ) (v : Fin n → V3) (w : Fin n → ℝ), (∀ i, ‖v i‖ = 1) →
    0 ≤ ∑ i, ∑ k, w i * w k * legP j (inner ℝ (v i) (v k)) := by
  intro j n v w hv
  have hi : ∀ i k, Integrable (fun x : S2 => w i * w k * (K j x (v i) * K j x (v k))) dS :=
    fun i k => integrable_cont
      (continuous_const.mul ((continuous_K j (v i)).mul (continuous_K j (v k))))
  have h : ∑ i, ∑ k, w i * w k * legP j (inner ℝ (v i) (v k))
      = (cj j)⁻¹ * ∫ x : S2, (∑ i, w i * K j x (v i)) ^ 2 ∂dS := by
    have e : ∀ x : S2, (∑ i, w i * K j x (v i)) ^ 2
        = ∑ i, ∑ k, w i * w k * (K j x (v i) * K j x (v k)) := fun x => by
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => hi i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, gram j _ _ (hv i) (hv k)]; ring
  rw [h]
  exact mul_nonneg (inv_nonneg.2 (cj_pos j).le) (integral_nonneg fun x => sq_nonneg _)

theorem legendrePSD_int : LegendrePSD := fun j n v w _ hv => legendrePSD_all j n v w hv

end LegendreInt
end KeplerHand
