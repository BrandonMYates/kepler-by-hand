module

public import KeplerHand.Contracts.Cons
public import KeplerHand.Density
public import KeplerHand.Equality
public import KeplerHand.VolSigns.Score

/-! Theorem A with (2), Theorem B, Corollary C (balls of any radius; the face-centered cubic lattice
attains the bound) and the bound for the moving upper density. -/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators Pointwise
namespace KeplerHand
namespace Cons
open Density

theorem theoremA1 (hN : NeighborBound) (hV : VolumeDeficit) : TheoremA1 := finiteUnion_of hN hV

theorem theoremA2 (hN : NeighborBound) (hV : VolumeDeficit) : TheoremA2 :=
  ⟨Vol.k₂_bounds, fun S hS => ⟨hV S hS, fun v hv => deficit_nonneg hN S hS v hv⟩⟩

theorem theoremB (h15 : HarmonicBound) (h14 : FourteenBound) (h13 : ThirteenBound) : TheoremB :=
  fun _ p h1 h2 => ⟨weightedNeighborBound (neighborBound h15 h14 h13) p h1 h2,
    weightedNeighborBound_eq_iff h15 h14 h13 p h1 h2⟩

/-! ### Counting centers in a ball -/

theorem finite_inter' {V : Set V3} (hV : Separated V) (x : V3) (R : ℝ) : (V ∩ ball x R).Finite :=
  (finite_inter hV (R + dist x 0)).subset
    (inter_subset_inter_right _ (ball_subset_ball' le_rfl))

theorem vol_ball_ne_top (x : V3) (R : ℝ) : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne

/-- (1) for the centers in a ball: the enlarged balls fit inside the ball of radius `R + √2` -/
theorem count_le (hA : TheoremA1) {V : Set V3} (hV : Separated V) (x : V3) {R : ℝ} (hR : 0 ≤ R) :
    4 * Real.sqrt 2 * (V ∩ ball x R).ncard ≤ 4 * Real.pi / 3 * (R + Real.sqrt 2) ^ 3 := by
  have hfin := finite_inter' hV x R
  have h := hA hfin.toFinset fun a ha b hb hab => hV (hfin.mem_toFinset.1 ha).1
    (hfin.mem_toFinset.1 hb).1 hab
  rw [← Set.ncard_eq_toFinset_card _ hfin] at h
  refine h.trans ?_
  rw [← vol_ball x (by positivity)]
  refine ENNReal.toReal_mono (vol_ball_ne_top _ _) (measure_mono ?_)
  refine iUnion₂_subset fun v hv => ball_subset_ball' ?_
  have : dist v x < R := (hfin.mem_toFinset.1 hv).2
  linarith

/-- the unit balls meeting `B_R(x)` have centers in `B_{R+1}(x)` -/
theorem covered_le_count {V : Set V3} (hV : Separated V) (x : V3) (R : ℝ) :
    (volume ((⋃ v ∈ V, ball v 1) ∩ ball x R)).toReal ≤
      (V ∩ ball x (R + 1)).ncard * (4 * Real.pi / 3) := by
  have hfin := finite_inter' hV x (R + 1)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : (⋃ v ∈ V, ball v 1) ∩ ball x R ⊆ ⋃ v ∈ hfin.toFinset, ball v 1 := by
    rintro y ⟨hy, hyR⟩
    obtain ⟨v, hv, hvy⟩ := mem_iUnion₂.1 hy
    refine mem_iUnion₂.2 ⟨v, hfin.mem_toFinset.2 ⟨hv, ?_⟩, hvy⟩
    rw [mem_ball] at hyR hvy ⊢
    rw [dist_comm] at hvy
    linarith [dist_triangle v y x]
  have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun v _ => vol_ball_ne_top v 1)
    ((measure_mono hsub).trans (measure_biUnion_finset_le (μ := volume) _ _))
  rw [ENNReal.toReal_sum fun v _ => vol_ball_ne_top v 1,
    Finset.sum_congr rfl fun v _ => vol_ball v zero_le_one] at this
  simpa using this

theorem frac_le (hA : TheoremA1) {V : Set V3} (hV : Separated V) (x : V3) {R : ℝ} (hR : 0 < R) :
    frac V x R ≤ Real.pi / Real.sqrt 18 * ((R + (1 + Real.sqrt 2)) / R) ^ 3 := by
  have h1 := count_le hA hV x (R := R + 1) (by linarith)
  have h2 := covered_le_count hV x R
  have h3 : ((V ∩ ball x (R + 1)).ncard : ℝ) ≤
      4 * Real.pi / 3 * (R + (1 + Real.sqrt 2)) ^ 3 / (4 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [show R + (1 + Real.sqrt 2) = R + 1 + Real.sqrt 2 by ring]
    linarith
  unfold frac fracR
  rw [vol_ball _ hR.le, div_le_iff₀ (by positivity), ← const_eq]
  calc _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by field_simp

theorem fracR_nonneg (r : ℝ) (V : Set V3) (x : V3) (R : ℝ) : 0 ≤ fracR r V x R := by
  unfold fracR; positivity

theorem fracR_le_one (r : ℝ) (V : Set V3) (x : V3) (R : ℝ) : fracR r V x R ≤ 1 :=
  div_le_one_of_le₀ (ENNReal.toReal_mono (vol_ball_ne_top _ _)
    (measure_mono inter_subset_right)) ENNReal.toReal_nonneg

/-- the moving upper density is at most `π/√18`, by (1) for the centers in `B_{R+1}(x)` -/
theorem movingLe (hA : TheoremA1) : MovingLe := by
  intro V hV
  have ht := tendsto_ratio (Real.pi / Real.sqrt 18) (1 + Real.sqrt 2)
  unfold movingUpperDensity
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with R hR using ciSup_le fun x => frac_le hA hV x hR
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun R =>
      Real.iSup_nonneg fun x => fracR_nonneg 1 V x R

/-! ### Balls of any radius: scale to radius one -/

theorem separated_scale {r : ℝ} (hr : 0 < r) {V : Set V3} (hV : PackingR r V) :
    Separated (r⁻¹ • V) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have := hV hx hy fun h => hne (by rw [h])
  simp only [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  rw [inv_mul_eq_div, le_div_iff₀ hr]
  exact this

theorem fracR_scale {r : ℝ} (hr : 0 < r) (V : Set V3) (x : V3) (R : ℝ) :
    fracR r V x R = frac (r⁻¹ • V) (r⁻¹ • x) (R / r) := by
  have hr' : r⁻¹ ≠ 0 := (inv_pos.2 hr).ne'
  have hb : ∀ (v : V3) (s : ℝ), ball (r⁻¹ • v) (s / r) = r⁻¹ • ball v s := fun v s => by
    rw [_root_.smul_ball hr', Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
  have hu : (⋃ v ∈ r⁻¹ • V, ball v 1) = r⁻¹ • ⋃ v ∈ V, ball v r := by
    simp only [Set.smul_set_iUnion, ← hb, div_self hr.ne']
    ext y; simp [Set.mem_smul_set]
  unfold frac fracR
  rw [hu, hb, ← Set.smul_set_inter₀ hr', Measure.addHaar_smul, Measure.addHaar_smul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left]
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  exact abs_ne_zero.2 (pow_ne_zero _ hr')

theorem upperDensityR_le (hA : TheoremA1) {r : ℝ} (hr : 0 < r) {V : Set V3} (hV : PackingR r V) :
    upperDensityR r V ≤ Real.pi / Real.sqrt 18 := by
  have ht := (tendsto_ratio (Real.pi / Real.sqrt 18) (1 + Real.sqrt 2)).comp
    (tendsto_id.atTop_div_const hr)
  unfold upperDensityR
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [fracR_scale hr]
    exact frac_le hA (separated_scale hr hV) _ (div_pos hR hr)
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun R => fracR_nonneg r V 0 R

/-! ### The face-centered cubic lattice -/

theorem fccSet_eq : fccSet = Density.fcc := by
  have key : ∀ z : Fin 3 → ℤ, L (intPt z) = Real.sqrt 2 •
      (!₂[((z 0 + z 1 : ℤ) : ℝ), ((z 0 + z 2 : ℤ) : ℝ), ((z 1 + z 2 : ℤ) : ℝ)] : V3) := by
    intro z
    rw [L_apply]
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, intPt] <;> ring
  ext x
  constructor
  · rintro ⟨i, j, k, ⟨m, hm⟩, rfl⟩
    refine ⟨![m - k, m - j, m - i], ?_⟩
    simp only [key]
    congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 2; omega
  · rintro ⟨z, rfl⟩
    exact ⟨_, _, _, ⟨z 0 + z 1 + z 2, by ring⟩, key z⟩

theorem fccSet_separated : Separated fccSet := fccSet_eq ▸ fcc_separated

theorem fccSet_hasDensity (hA : TheoremA1) : HasDensity fccSet (Real.pi / Real.sqrt 18) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ratio (Real.pi / Real.sqrt 18) (-6))
    (tendsto_ratio (Real.pi / Real.sqrt 18) (1 + Real.sqrt 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 6] with R hR
    rw [fccSet_eq]; exact le_covered hR
  · filter_upwards [eventually_gt_atTop 0] with R hR using frac_le hA fccSet_separated 0 hR

theorem corollaryC (hA : TheoremA1) : CorollaryC :=
  ⟨fun _ hr _ hV => upperDensityR_le hA hr hV, fccSet_separated,
    (fccSet_hasDensity hA).limsup_eq, fccSet_hasDensity hA⟩

end Cons
end KeplerHand
