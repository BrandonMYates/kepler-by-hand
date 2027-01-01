module

public import KeplerHand.VolLong
public import KeplerHand.Numerics.Tactic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Section 23.7, "Two or three long edges": the printed formulas, numbers and steps that are not already statements
of the other files of VolLong, each as printed. -/

@[expose] public section

open Real Set MeasureTheory
namespace KeplerHand.Vol.Long.Printed

/-- "This gives the last two columns of Table (sectors), because at most two edges share the score in `A₂` and at most
three in `A₃`, and `θ > 0.67`." `n` is the number of edges that share the score. -/
theorem last_columns {G θ n : ℝ} (hn : 1 ≤ n) :
    (0.0138 < G → 0.07458 < G + 0.05 * θ → n ≤ 2 → 0 ≤ θ → 0.0069 < G / n ∧ 0.03729 < G / n + 0.025 * θ) ∧
    (0.0534 < G → n ≤ 3 → 0.67 < θ → 0.0178 < G / n ∧ 0.03455 < G / n + 0.025 * θ) := by
  have n0 : 0 < n := by linarith
  constructor
  · intro h1 h2 h3 h4
    have : G / 2 ≤ G / n := by gcongr
    constructor <;> linarith
  · intro h1 h2 h3
    have : G / 3 ≤ G / n := by gcongr
    constructor <;> linarith

/-! ### The regions -/

/-- The simplex "with the corners `β` and `β` with `s_{ij}` increased by
`(1/(m_i m_j)) (2(∑ m_i)² - ∑ m_k m_l β_kl)`": masses `(2,1,1,1)`, `(2,3,3,2)`; edges in the order `02 01 12 03 23 13`. -/
theorem simplex_corners : (∀ j, cornerStar j = βStar + (Pi.single j (1 / massStar j
      * (2 * (2 + 1 + 1 + 1) ^ 2 - ∑ i, massStar i * βStar i) : ℝ) : Fin 6 → ℝ)) ∧
    (∀ j, cornerPath j = βPath + (Pi.single j (1 / massPath j
      * (2 * (2 + 3 + 3 + 2) ^ 2 - ∑ i, massPath i * βPath i) : ℝ) : Fin 6 → ℝ)) ∧
    massStar = ![2 * 1, 2 * 1, 1 * 1, 2 * 1, 1 * 1, 1 * 1] ∧ massPath = ![2 * 3, 2 * 3, 3 * 3, 2 * 2, 3 * 2, 3 * 2] ∧
    βStar = ![2.463 ^ 2, 2.463 ^ 2, 4, 2.463 ^ 2, 4, 4] ∧ βPath = ![4, 2.463 ^ 2, 2.463 ^ 2, 4, 2.463 ^ 2, 4] ∧
    βA2 = ![2.52 ^ 2, 4, 2.52 ^ 2, 4, 4, 4] := by
  refine ⟨fun j => ?_, fun j => ?_, by norm_num [massStar], by norm_num [massPath], rfl, rfl, rfl⟩
  · unfold cornerStar budStar; congr 2; norm_num; ring
  · unfold cornerPath budPath; congr 2; norm_num; ring

/-! ### Convexity -/

/-- `C_{r,t}` "is the squared distance between the point that divides the opposite edge in the ratio `t : 1-t` and the
point on the line of `e` with coordinate `r`": the edge is `O O'`, the opposite edge `k l`. -/
theorem C_is_distance (O O' k l : V3) (r t : ℝ) :
    ‖((1 - t) • k + t • l) - (O + r • (O' - O))‖ ^ 2
      = Cq r t (‖O' - O‖ ^ 2) (‖k - O‖ ^ 2) (‖k - O'‖ ^ 2) (‖l - O‖ ^ 2) (‖l - O'‖ ^ 2) (‖k - l‖ ^ 2) := by
  have e1 : ((1 - t) • k + t • l) - (O + r • (O' - O)) = (1 - t) • (k - O) + t • (l - O) - r • (O' - O) := by module
  have e2 : k - O' = (k - O) - (O' - O) := by abel
  have e3 : l - O' = (l - O) - (O' - O) := by abel
  have e4 : k - l = (k - O) - (l - O) := by abel
  rw [e1, e2, e3, e4]
  generalize k - O = u
  generalize l - O = v
  generalize O' - O = w
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]
  unfold Cq; ring

/-- "`max_r C_{r,t}(s)⁻¹`" is `rho⁻¹`, so `fD_eq_integral` is formula (sweep). -/
theorem max_r {X P Q A B Z : ℝ} (h : BoxV X P Q A B Z) (t : ℝ) :
    IsGreatest (Set.range fun r => (Cq r t X P Q A B Z)⁻¹) (1 / rho t X P Q A B Z) := by
  have X0 : 0 < X := by linarith [h.hX.1]
  have p := rho_pos h t
  constructor
  · exact ⟨r₀ t X P Q A B, by simp only; rw [Cq_eq X0.ne']; simp⟩
  · rintro _ ⟨r, rfl⟩
    simp only
    rw [← one_div]
    exact one_div_le_one_div_of_le p (rho_le_Cq X0 r t P Q A B Z)

/-- the squared norm of `a v₁ + c v₂ + (1-a-c) v₃` in the squared lengths; it is affine in them -/
def Nt (a c X P Q A B Z : ℝ) : ℝ :=
  a * P + c * A + (1 - a - c) * X - a * (1 - a - c) * Q - c * (1 - a - c) * B - a * c * Z

theorem Nt_is_norm (v₁ v₂ v₃ : V3) (a c : ℝ) : ‖a • v₁ + c • v₂ + (1 - a - c) • v₃‖ ^ 2
    = Nt a c (‖v₃‖ ^ 2) (‖v₁‖ ^ 2) (‖v₁ - v₃‖ ^ 2) (‖v₂‖ ^ 2) (‖v₂ - v₃‖ ^ 2) (‖v₁ - v₂‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v₁ v₂, real_inner_comm v₁ v₃, real_inner_comm v₂ v₃]
  unfold Nt; ring

/-- the triangle `a, c ≥ 0`, `a + c ≤ 1` -/
def Tri : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ 1}

/-- `(u,w) ↦ (u(1-w), uw)` -/
def duffy (v : ℝ × ℝ) : ℝ × ℝ := (v.1 * (1 - v.2), v.1 * v.2)

noncomputable def duffy' (v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![1 - v.2, -v.1; v.2, v.1])

theorem duffy_deriv (v : ℝ × ℝ) : HasFDerivAt duffy (duffy' v) v := by
  unfold duffy duffy'
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) v := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) v := hasFDerivAt_snd
  convert (h1.mul (h2.const_sub 1)).prodMk (h1.mul h2) using 2 <;> ext <;> simp

theorem duffy_det (v : ℝ × ℝ) : (duffy' v).det = v.1 := by
  unfold duffy'
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]; ring

theorem duffy_inj : InjOn duffy (Ioc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨u, w⟩ ⟨hu, hw⟩ ⟨u', w'⟩ ⟨hu', hw'⟩ h
  simp only [duffy, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e : u = u' := by linarith
  subst e
  have : w = w' := mul_left_cancel₀ hu.1.ne' h2
  rw [this]

theorem duffy_image : duffy '' (Ioc 0 1 ×ˢ Icc 0 1) = Tri \ {(0, 0)} := by
  ext ⟨a, c⟩
  constructor
  · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, h⟩
    simp only [duffy, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at hu hw
    refine ⟨⟨mul_nonneg hu.1.le (by linarith [hw.2]), mul_nonneg hu.1.le hw.1, by simp only; linarith [hu.2]⟩, ?_⟩
    simp only [mem_singleton_iff, Prod.mk.injEq]
    rintro ⟨h1, h2⟩
    linarith [hu.1]
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    simp only [mem_singleton_iff, Prod.mk.injEq] at h1 h2 h3 h4
    have p : 0 < a + c := by
      rcases h1.eq_or_lt with h | h
      · rcases h2.eq_or_lt with h' | h'
        · exact absurd ⟨h.symm, h'.symm⟩ h4
        · linarith
      · linarith
    refine ⟨(a + c, c / (a + c)), ⟨⟨p, h3⟩, by positivity, by simp only; rw [div_le_one p]; linarith⟩, ?_⟩
    simp only [duffy, Prod.mk.injEq]
    constructor <;> field_simp
    ring

/-- "projecting the opposite face to the unit sphere gives the solid angle
`Ω/W = ∫_{a,c ≥ 0, a+c ≤ 1} |a v₁ + c v₂ + (1-a-c) v₃|⁻³ da dc`". Left the solid angle at the corner `O` (the excess of
its three dihedral angles), divided by `W`; with `Nt_is_norm` the integrand is the printed one. -/
theorem solid_angle {X P Q A B Z : ℝ} (h : BoxV X P Q A B Z) (h1 : BoxV P X Q A Z B) (h2 : BoxV A X B P Z Q) :
    (ang6 X P Q A B Z + ang6 P X Q A Z B + ang6 A X B P Z Q - π) / √(W2 X P Q A B Z)
      = ∫ v in Tri, (√(Nt v.1 v.2 X P Q A B Z) ^ 3)⁻¹ := by
  have eN : ∀ u w, Nt (u * (1 - w)) (u * w) X P Q A B Z = Nq u w X P Q A B Z := by
    intro u w; unfold Nt Nq; ring
  have cont : Continuous fun v : ℝ × ℝ => v.1 * (√(Nq v.1 v.2 X P Q A B Z) ^ 3)⁻¹ := by
    have c : Continuous fun v : ℝ × ℝ => Nq v.1 v.2 X P Q A B Z := by unfold Nq; fun_prop
    exact continuous_fst.mul ((c.sqrt.pow 3).inv₀ fun v => (pow_pos (sqrt_pos.2 (Nq_pos h v.1 v.2)) 3).ne')
  have m : MeasurableSet (Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := measurableSet_Ioc.prod measurableSet_Icc
  have ae : (Tri \ {(0, 0)} : Set (ℝ × ℝ)) =ᵐ[volume] Tri := sdiff_null_ae_eq_self (measure_singleton _)
  rw [solid_corner h h1 h2, ← setIntegral_congr_set ae, ← duffy_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume m (fun v _ => (duffy_deriv v).hasFDerivWithinAt) duffy_inj]
  have e : ∫ v in Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, |(duffy' v).det| • (√(Nt (duffy v).1 (duffy v).2 X P Q A B Z) ^ 3)⁻¹
      = ∫ v in Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, v.1 * (√(Nq v.1 v.2 X P Q A B Z) ^ 3)⁻¹ := by
    refine setIntegral_congr_fun m fun v hv => ?_
    simp only [duffy_det, duffy, eN, smul_eq_mul]
    rw [abs_of_pos hv.1.1]
  have int : IntegrableOn (fun v : ℝ × ℝ => v.1 * (√(Nq v.1 v.2 X P Q A B Z) ^ 3)⁻¹)
      (Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
    (cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self le_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at int
  rw [e, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ int, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
  simp only
  unfold Jq
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  have n := Nq_pos h u w
  have s := sq_sqrt n.le
  rw [div_eq_mul_inv]
  congr 2
  nth_rewrite 1 [← s]
  ring

/-! ### Lower bounds -/

/-- formula (perW) as printed, with `∑ Ω_i = 2∑ θ_e - 4π` -/
theorem perW_printed {s : Fin 6 → ℝ} (hs : s ∈ Box) (g₀ SΩ : ℝ) (hΩ : SΩ = 2 * ∑ i, th i s - 4 * π) :
    (Gs s - g₀) / Ws s = 1 / 6 - k₁ / 2 * (SΩ / Ws s) - g₀ / Ws s
      + mm * ∑ i, max (2.52 - √(s i)) 0 * th i s / Ws s := by
  have W := Ws_pos hs
  have p := perW hs g₀ 0
  have e : ∀ i, max (2.52 - √(s i)) 0 * th i s / Ws s = max (2.52 - √(s i)) 0 * (De i s / √(s i)) := by
    intro i; rw [mul_div_assoc, th_div i hs]
  simp only [e]
  rw [div_eq_iff W.ne', show Gs s - g₀ = Gs s + 0 * th 0 s - g₀ by ring, p, hΩ]
  unfold solid; ring

/-- "The function `y(P-y)(P+y)²` decreases on `[2,P]`, so `w ≥ w₀ (P²-s_e)/(P²-4)` with `w₀² = P/2 - 1 = 0.26`." -/
theorem short_weight : AntitoneOn (fun y : ℝ => y * (2.52 - y) * (2.52 + y) ^ 2) (Icc 2 2.52) ∧
    (2.52 / 2 - 1 : ℝ) = 0.26 ∧
    ∀ y ∈ Icc (2:ℝ) 2.52, √0.26 * ((2.52 ^ 2 - y ^ 2) / (2.52 ^ 2 - 4)) ≤ √(2.52 / y - 1) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro y hy y' hy' h
    obtain ⟨h1, h2⟩ := hy
    obtain ⟨h3, h4⟩ := hy'
    have d : ∀ t : ℝ, HasDerivAt (fun y : ℝ => y * (2.52 - y) * (2.52 + y) ^ 2)
        ((2.52 + t) * (2.52 ^ 2 + 2.52 * t - 4 * t ^ 2)) t := by
      intro t
      have i := hasDerivAt_id t
      refine ((i.mul (i.const_sub 2.52)).mul ((i.const_add 2.52).pow 2)).congr_deriv ?_
      simp only [id, Pi.mul_apply, Pi.pow_apply]; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc (2:ℝ) 2.52)
      (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) ⟨h1, h2⟩ ⟨h3, h4⟩ h
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by nlinarith [ht.1, ht.2])
  · intro y hy
    have k := w_ge hy.1 hy.2
    have n : 0 ≤ (2.52 ^ 2 - y ^ 2) / (2.52 ^ 2 - 4 : ℝ) := by
      apply div_nonneg _ (by norm_num); nlinarith [hy.1, hy.2]
    refine le_sqrt_of_sq_le ?_
    rwa [mul_pow, sq_sqrt (by norm_num)]

/-- "The mean of `C` is a quarter of the sum of the four squares next to `e`, minus `¼ s_e + ⅙ s_{e'}`" (`r = 1/2`) -/
theorem mean_C (X P Q A B Z : ℝ) : ∫ t in (0:ℝ)..1, Cq (1 / 2) t X P Q A B Z
    = 1 / 4 * (P + Q + A + B) - (1 / 4 * X + 1 / 6 * Z) := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (P + Q) / 2 * t + (A + B - P - Q) / 4 * t ^ 2 - X / 4 * t
      - Z * (t ^ 2 / 2 - t ^ 3 / 3)) (Cq (1 / 2) t X P Q A B Z) t := by
    intro t
    have i := hasDerivAt_id t
    refine ((((i.const_mul ((P + Q) / 2)).add ((hasDerivAt_pow 2 t).const_mul ((A + B - P - Q) / 4))).sub
      (i.const_mul (X / 4))).sub ((((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3)).const_mul Z)).congr_deriv ?_
    unfold Cq; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((by unfold Cq; fun_prop : Continuous fun t => Cq (1 / 2) t X P Q A B Z).intervalIntegrable _ _)]
  ring

/-- "In `A₃` the six squares add up to at most `32`, by the moment of inertia with equal masses." -/
theorem six_squares {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    x ^ 2 + p ^ 2 + q ^ 2 + a ^ 2 + b ^ 2 + z ^ 2 ≤ 32 := by
  have := inertia h 1 1 1 1; norm_num at this; linarith

/-- "So the mean is at most `¼(ℓ_max² - ℓ₋²) + 7/3` in `A₂` and `8 - ½ℓ₋² - 5/3` in `A₃`." In `A₂` one of the four edges
next to `e` is long, the others and `e'` are `2`. -/
theorem mean_bounds {X P Q A B Z : ℝ} (hX : 2.463 ^ 2 ≤ X) :
    (P + Q + A + B ≤ 2.726 ^ 2 + 12 → Z = 4 →
      1 / 4 * (P + Q + A + B) - (1 / 4 * X + 1 / 6 * Z) ≤ 1 / 4 * (2.726 ^ 2 - 2.463 ^ 2) + 7 / 3) ∧
    (X + P + Q + A + B + Z ≤ 32 → 4 ≤ Z →
      1 / 4 * (P + Q + A + B) - (1 / 4 * X + 1 / 6 * Z) ≤ 8 - 1 / 2 * 2.463 ^ 2 - 5 / 3) := by
  constructor <;> intro h1 h2 <;> linarith

/-- "So `θ_e/W` is above `0.145` and `0.12`" for a long edge with `y ≤ P` -/
theorem theta_over_W {X P Q A B Z : ℝ} (h : BoxV X P Q A B Z) (hX : 2.463 ^ 2 ≤ X) (hX' : X ≤ 2.52 ^ 2) :
    (P + Q + A + B ≤ 2.726 ^ 2 + 12 → Z = 4 → 0.145 < ang6 X P Q A B Z / √(W2 X P Q A B Z)) ∧
    (X + P + Q + A + B + Z ≤ 32 → 0.12 < ang6 X P Q A B Z / √(W2 X P Q A B Z)) := by
  have X0 : 0 < X := by linarith [h.hX.1]
  have s : √X ≤ 2.52 := by rw [sqrt_le_left (by norm_num)]; exact hX'
  have s0 : 0 < √X := sqrt_pos.2 X0
  have e : ang6 X P Q A B Z / √(W2 X P Q A B Z) = fD X P Q A B Z / √X := by
    rw [sqrt_W2 h]; unfold fD
    have := (sqrt_pos.2 (fM_pos h)).ne'
    field_simp
  rw [e]
  have key : ∀ {μ κ : ℝ}, 0 < μ → 0 < κ → κ * (2.52 * μ) < 1 →
      1 / 4 * (P + Q + A + B) - (1 / 4 * X + 1 / 6 * Z) ≤ μ → κ < fD X P Q A B Z / √X := by
    intro μ κ h1 h2 h3 h4
    have f := fD_ge h h1 (by linarith)
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right f s0.le)
    rw [div_div, lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt ?_ h3
    have : μ * √X ≤ 2.52 * μ := by rw [mul_comm]; gcongr
    gcongr
  constructor
  · intro h1 h2
    exact key (by norm_num) (by norm_num) (by norm_num) ((mean_bounds hX).1 h1 h2)
  · intro h1
    exact key (by norm_num) (by norm_num) (by norm_num) ((mean_bounds hX).2 h1 h.hZ.1)

/-- "The summand is at least `0.145 max(P²-s_e,0)/(2P)` in `A₂` and `0.12 (P²-s_e)/(2P)` in `A₃`, also if `y > P`":
from the bound `κ` for `θ_e/W`. -/
theorem long_summand {y T κ : ℝ} (hy : 0 < y) (hκ : 0 ≤ κ) (h : y ≤ 2.52 → κ ≤ T) :
    κ * (max (2.52 ^ 2 - y ^ 2) 0 / (2 * 2.52)) ≤ max (2.52 - y) 0 * T ∧
    κ * ((2.52 ^ 2 - y ^ 2) / (2 * 2.52)) ≤ max (2.52 - y) 0 * T := by
  have a : κ * (max (2.52 ^ 2 - y ^ 2) 0 / (2 * 2.52)) ≤ max (2.52 - y) 0 * T := by
    rcases le_total y 2.52 with h1 | h1
    · rw [max_eq_left (by nlinarith), max_eq_left (by linarith), mul_comm]
      have : (2.52 ^ 2 - y ^ 2) / (2 * 2.52) ≤ 2.52 - y := by rw [div_le_iff₀ (by norm_num)]; nlinarith
      exact mul_le_mul this (h h1) hκ (by linarith)
    · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; simp
  refine ⟨a, le_trans ?_ a⟩
  gcongr
  exact le_max_left _ _

/-! ### The corners -/

/-- "`X = s_ij`, `b_r = (X + s_ir - s_jr)/2`, `R_r = s_ir - b_r²/X`, `H = (s_ik + s_il - s_kl)/2 - b_k b_l/X` …
`θ_ij = arccos(H/√(R_k R_l))`, `W² = X(R_k R_l - H²)`" -/
theorem corner_formulas {X P Q A B Z : ℝ} (hX : X ≠ 0) :
    let bk := (X + P - Q) / 2
    let bl := (X + A - B) / 2
    let Rk := P - bk ^ 2 / X
    let Rl := A - bl ^ 2 / X
    let H := (P + A - Z) / 2 - bk * bl / X
    ang6 X P Q A B Z = arccos (H / √(Rk * Rl)) ∧ W2 X P Q A B Z = X * (Rk * Rl - H ^ 2) := by
  intro bk bl Rk Rl H
  have e1 : fR X P Q = Rk := by simp only [fR, Rk, bk]; field_simp; ring
  have e2 : fR X A B = Rl := by simp only [fR, Rl, bl]; field_simp; ring
  have e3 : fH X P Q A B Z = H := by simp only [fH, H, bk, bl]; field_simp; ring
  constructor
  · unfold ang6; rw [e1, e2, e3]
  · rw [W2_eq hX]; unfold fM; rw [e1, e2, e3]

/-- "`∑_i Ω_i = 2∑_e θ_e - 4π`": each solid angle is the sum of three of the six angles minus `π`, and each edge has two
ends. Edges `02 01 12 03 23 13`. -/
theorem sum_solid (θ : Fin 6 → ℝ) : (θ 0 + θ 1 + θ 3 - π) + (θ 1 + θ 2 + θ 5 - π) + (θ 0 + θ 2 + θ 4 - π)
    + (θ 3 + θ 4 + θ 5 - π) = 2 * ∑ i, θ i - 4 * π := by
  simp only [Fin.sum_univ_six]; ring

end KeplerHand.Vol.Long.Printed
