module

public import KeplerHand.Contracts.Density

/-! From the finite union theorem to `Δ 3 = π/√18` (`opening.tex`). -/

@[expose] public section

open MeasureTheory Filter Metric Topology
open LeanEval.Geometry.KeplerConjectureProblem
namespace KeplerHand
namespace Density

theorem vol_ball (x : E 3) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball x r)).toReal = 4 * Real.pi / 3 * r ^ 3 := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem isPacking_iff (X : Set (E 3)) : IsPacking X ↔ Separated X := by
  unfold IsPacking Separated Set.Pairwise
  simp only [disjoint_ball_ball_iff one_pos one_pos]
  norm_num

theorem const_eq : (4 * Real.pi / 3) / (4 * Real.sqrt 2) = Real.pi / Real.sqrt 18 := by
  have h : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]
  field_simp

theorem finite_inter {X : Set (E 3)} (hX : Separated X) (R : ℝ) :
    (X ∩ ball 0 R).Finite := by
  have : DiscreteTopology X := DiscreteTopology.of_forall_le_dist (r := 2) two_pos
    fun x y hne => hX x.2 y.2 (fun h => hne (Subtype.ext h))
  have hc : IsClosed X := Metric.isClosed_of_pairwise_le_dist two_pos hX
  have := Metric.finite_isBounded_inter_isClosed (isDiscrete_iff_discreteTopology.2 this)
    (isBounded_ball (x := (0 : E 3)) (r := R)) hc
  rwa [Set.inter_comm] at this

/-- The union bound at radius `R`. -/
theorem covered_le (hF : FiniteUnion) {X : Set (E 3)} (hX : Separated X) {R : ℝ} (hR : 0 < R) :
    coveredFraction X R ≤ Real.pi / Real.sqrt 18 * ((R + (1 + Real.sqrt 2)) / R) ^ 3 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hfin := finite_inter hX (R + 1)
  set S := hfin.toFinset with hS
  have hmem : ∀ v ∈ S, v ∈ X ∧ dist v 0 < R + 1 := fun v hv => by
    simpa [hS] using hv
  have hsep : Separated (S : Set V3) := fun x hx y hy h => hX (hmem x hx).1 (hmem y hy).1 h
  have h1 := hF S hsep
  have h2 : (volume (⋃ v ∈ S, ball v (Real.sqrt 2))).toReal ≤
      4 * Real.pi / 3 * (R + (1 + Real.sqrt 2)) ^ 3 := by
    rw [← vol_ball 0 (by positivity)]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono ?_)
    refine Set.iUnion₂_subset fun v hv => ball_subset_ball' ?_
    linarith [(hmem v hv).2]
  have h3 : (volume ((⋃ x ∈ X, ball x 1) ∩ ball (0 : E 3) R)).toReal ≤
      S.card * (4 * Real.pi / 3) := by
    have hsub : (⋃ x ∈ X, ball x 1) ∩ ball (0 : E 3) R ⊆ ⋃ v ∈ S, ball v 1 := by
      rintro y ⟨hy, hyR⟩
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 hy
      refine Set.mem_iUnion₂.2 ⟨x, ?_, hxy⟩
      have : dist x 0 < R + 1 := by
        have := dist_triangle x y 0
        rw [mem_ball] at hxy hyR
        rw [dist_comm] at hxy
        linarith
      exact hfin.mem_toFinset.2 ⟨hx, this⟩
    have hle : volume ((⋃ x ∈ X, ball x 1) ∩ ball (0 : E 3) R) ≤
        ∑ v ∈ S, volume (ball v 1) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun v _ => (measure_ball_lt_top (x := v)).ne) hle
    rw [ENNReal.toReal_sum fun v _ => (measure_ball_lt_top (x := v)).ne] at this
    rw [Finset.sum_congr rfl fun v _ => vol_ball v zero_le_one] at this
    simpa using this
  unfold coveredFraction
  rw [vol_ball _ hR.le, div_le_iff₀ (by positivity), ← const_eq]
  have h4 : (S.card : ℝ) ≤ 4 * Real.pi / 3 * (R + (1 + Real.sqrt 2)) ^ 3 / (4 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by field_simp

theorem tendsto_ratio (c k : ℝ) :
    Tendsto (fun R : ℝ => c * ((R + k) / R) ^ 3) atTop (𝓝 c) := by
  have h : Tendsto (fun R : ℝ => c * (1 + k * R⁻¹) ^ 3) atTop (𝓝 (c * (1 + k * 0) ^ 3)) :=
    (((tendsto_inv_atTop_zero.const_mul k).const_add 1).pow 3).const_mul c
  simp only [mul_zero, add_zero, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  field_simp

theorem covered_nonneg (X : Set (E 3)) (R : ℝ) : 0 ≤ coveredFraction X R := by
  unfold coveredFraction; positivity

theorem density_le (hF : FiniteUnion) {X : Set (E 3)} (hX : Separated X) :
    density X ≤ Real.pi / Real.sqrt 18 := by
  have ht := tendsto_ratio (Real.pi / Real.sqrt 18) (1 + Real.sqrt 2)
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with R hR using covered_le hF hX hR
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun R => covered_nonneg X R

/-! ### The face-centered cubic packing -/

/-- Rows of the map from integer coordinates to the lattice
`√2 {(i,j,k) : i+j+k even}`. -/
noncomputable def M : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt 2 • !![1, 1, 0; 1, 0, 1; 0, 1, 1]

noncomputable def L : E 3 →ₗ[ℝ] E 3 :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis M

theorem L_apply (x : E 3) : L x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
  rw [L, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl

theorem abs_det_L : |LinearMap.det L| = 4 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : LinearMap.det L = -(4 * Real.sqrt 2) := by
    rw [L, LinearMap.det_toLin, M, Matrix.det_smul, Matrix.det_fin_three]
    simp
    linear_combination (-2 * Real.sqrt 2) * h2
  rw [this, abs_neg, abs_of_nonneg (by positivity)]

theorem norm_L_sq (x : E 3) :
    ‖L x‖ ^ 2 = 2 * ((x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, L_apply]
  simp [M, Fin.sum_univ_three, Matrix.mulVec, dotProduct, sq_abs]
  linear_combination ((x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2) * h2

noncomputable def intPt (z : Fin 3 → ℤ) : E 3 := WithLp.toLp 2 fun i => (z i : ℝ)

/-- The face-centered cubic lattice. -/
noncomputable def fcc : Set (E 3) := Set.range fun z : Fin 3 → ℤ => L (intPt z)

theorem fcc_separated : Separated fcc := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hne
  have hzw : z ≠ w := fun h => hne (by rw [h])
  simp only [dist_eq_norm, ← map_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_L_sq]
  obtain ⟨a, ha⟩ : ∃ a, a = z 0 - w 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = z 1 - w 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = z 2 - w 2 := ⟨_, rfl⟩
  have key : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c := by
    by_contra hcon
    have h0 : (a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2 ≤ 0 := by linarith
    have e1 : a + b = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      linarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
    have e2 : a + c = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      linarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
    have e3 : b + c = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      linarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
    apply hzw
    funext i
    fin_cases i <;> simp <;> omega
  have key' : (1 : ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c := by exact_mod_cast key
  have h0 : (intPt z - intPt w) 0 = a := by simp [intPt, ha]
  have h1 : (intPt z - intPt w) 1 = b := by simp [intPt, hb]
  have h2 : (intPt z - intPt w) 2 = c := by simp [intPt, hc]
  rw [h0, h1, h2]
  nlinarith

def cube : Set (E 3) := WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) 1)

theorem vol_cube : volume cube = 1 := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

theorem vol_cell (v : E 3) : (volume ((fun x => v + x) '' (L '' cube))).toReal =
    4 * Real.sqrt 2 := by
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, vol_cube,
    abs_det_L, mul_one, ENNReal.toReal_ofReal (by positivity)]

theorem cell_norm {x : E 3} (hx : x ∈ cube) : ‖L x‖ ≤ 5 := by
  have h : ∀ i, 0 ≤ x i ∧ x i < 1 := fun i => hx i (Set.mem_univ i)
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [norm_L_sq]
  have aux : ∀ i j, (x i + x j) ^ 2 ≤ 4 := fun i j => by
    nlinarith [h i, h j]
  linarith [aux 0 1, aux 0 2, aux 1 2]

theorem L_surj : Function.Surjective L := by
  have : IsUnit (LinearMap.det L) := isUnit_iff_ne_zero.2 fun h => by
    have := abs_det_L
    rw [h, abs_zero] at this
    have : 0 < Real.sqrt 2 := by positivity
    linarith
  exact ((LinearMap.isUnit_iff_isUnit_det L).2 this |> (Module.End.isUnit_iff L).1).2

theorem exists_cell (y : E 3) : ∃ v ∈ fcc, y ∈ (fun x => v + x) '' (L '' cube) := by
  obtain ⟨x, rfl⟩ := L_surj y
  refine ⟨_, ⟨fun i => ⌊x i⌋, rfl⟩, _,
    ⟨WithLp.toLp 2 fun i => Int.fract (x i), fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩, ?_⟩
  simp only [← map_add]
  congr 1
  ext i
  simp [intPt]

theorem le_covered {R : ℝ} (hR : 6 < R) :
    Real.pi / Real.sqrt 18 * ((R + (-6)) / R) ^ 3 ≤ coveredFraction fcc R := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hfin := finite_inter fcc_separated (R - 1)
  set S := hfin.toFinset with hS
  have hmem : ∀ v, v ∈ S ↔ v ∈ fcc ∧ dist v 0 < R - 1 := fun v => by simp [hS]
  have h1 : 4 * Real.pi / 3 * (R + (-6)) ^ 3 ≤ S.card * (4 * Real.sqrt 2) := by
    have hsub : ball (0 : E 3) (R + (-6)) ⊆ ⋃ v ∈ S, (fun x => v + x) '' (L '' cube) := by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := exists_cell y
      refine Set.mem_iUnion₂.2 ⟨v, (hmem v).2 ⟨hv, ?_⟩, hyv⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hyv
      have h5 := cell_norm hx
      rw [mem_ball_zero_iff] at hy
      rw [dist_zero_right]
      have := norm_sub_le (v + L x) (L x)
      simp only [add_sub_cancel_right] at this
      linarith
    have hne : ∀ v : E 3, volume ((fun x => v + x) '' (L '' cube)) ≠ ⊤ := fun v h => by
      have := vol_cell v
      rw [h, ENNReal.toReal_top] at this
      linarith
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun v _ => hne v)
      ((measure_mono hsub).trans (measure_biUnion_finset_le S _))
    rw [ENNReal.toReal_sum fun v _ => hne v, vol_ball _ (by linarith)] at this
    rw [Finset.sum_congr rfl fun v _ => vol_cell v] at this
    simpa using this
  have h2 : S.card * (4 * Real.pi / 3) ≤
      (volume ((⋃ x ∈ fcc, ball x 1) ∩ ball (0 : E 3) R)).toReal := by
    have hsub : (⋃ v ∈ S, ball v 1) ⊆ (⋃ x ∈ fcc, ball x 1) ∩ ball (0 : E 3) R := by
      refine Set.iUnion₂_subset fun v hv => Set.subset_inter ?_ (ball_subset_ball' ?_)
      · exact Set.subset_biUnion_of_mem (u := fun x : E 3 => ball x 1) ((hmem v).1 hv).1
      · linarith [((hmem v).1 hv).2]
    have hdis : (S : Set (E 3)).PairwiseDisjoint fun v => ball v 1 := fun x hx y hy h =>
      (isPacking_iff fcc).2 fcc_separated ((hmem x).1 hx).1 ((hmem y).1 hy).1 h
    have := ENNReal.toReal_mono
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      (measure_mono (μ := volume) hsub)
    rw [measure_biUnion_finset hdis fun v _ => measurableSet_ball,
      ENNReal.toReal_sum fun v _ => (measure_ball_lt_top (x := v)).ne] at this
    rw [Finset.sum_congr rfl fun v _ => vol_ball v zero_le_one] at this
    simpa using this
  have hR0 : 0 < R := by linarith
  unfold coveredFraction
  rw [vol_ball _ hR0.le, le_div_iff₀ (by positivity), ← const_eq]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).2 h1) (by positivity : 0 ≤ 4 * Real.pi / 3)).trans h2)
  field_simp

theorem density_fcc (hF : FiniteUnion) : density fcc = Real.pi / Real.sqrt 18 := by
  refine le_antisymm (density_le hF fcc_separated) ?_
  have ht := tendsto_ratio (Real.pi / Real.sqrt 18) (-6)
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_ ht.isCoboundedUnder_le ?_
  · filter_upwards [eventually_gt_atTop 6] with R hR using le_covered hR
  · refine ⟨1, eventually_map.2 (Eventually.of_forall fun R => ?_)⟩
    exact div_le_one_of_le₀ (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono Set.inter_subset_right)) ENNReal.toReal_nonneg

end Density

open Density

theorem fccAttains : FccAttains := fun hF =>
  ⟨fcc, (isPacking_iff _).2 fcc_separated, density_fcc hF⟩

theorem densityOfFiniteUnion : DensityOfFiniteUnion := fun hF => by
  have hub : ∀ δ ∈ {δ : ℝ | ∃ X : Set (E 3), IsPacking X ∧ density X = δ},
      δ ≤ Real.pi / Real.sqrt 18 := by
    rintro _ ⟨X, hX, rfl⟩
    exact density_le hF ((isPacking_iff X).1 hX)
  exact le_antisymm (csSup_le ⟨_, fccAttains hF⟩ hub) (le_csSup ⟨_, hub⟩ (fccAttains hF))

/-- The form used by the assembly in `Solution.lean`. -/
theorem kepler_of_finiteUnion : KeplerHand.FiniteUnion →
    LeanEval.Geometry.KeplerConjectureProblem.Δ 3 = Real.pi / Real.sqrt 18 :=
  densityOfFiniteUnion

end KeplerHand
