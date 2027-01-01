/-
The count of centers of a Barlow packing in a ball (Section 24, first paragraph of the proof of Theorem 24.3):

"A layer has area `2√3` per center. The prisms over fundamental parallelograms about the centers, extended
halfway to the neighboring layers, tile space and have volume `2√3 √(8/3) = 4√2` and bounded diameter. So a ball
`B_R(x)` contains `|B_R|/(4√2) + O(R²)` centers, uniformly in `x` and in the packing."

* `Frame.volume_cell` : the prism about a center has volume `4√2`;
* `Frame.cell_cover`, `Frame.cell_disjoint` : the prisms tile space;
* `Frame.cell_subset` : a prism lies within distance 3 of its center;
* `Frame.count` : the count, with the explicit absolute constant `63 (4π/3)/(4√2)` in the error.
-/
module

public import KeplerHand.Cons.BarlowFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open Real MeasureTheory Metric
open scoped RealInnerProductSpace

namespace KeplerHand.Cons

noncomputable section

namespace Frame

variable (F : Frame)

/-- The linear map with columns `a, b, √(8/3) n`. -/
def L : V3 →ₗ[ℝ] V3 where
  toFun c := F.T (c 0) (c 1) (c 2)
  map_add' c d := by simp only [T, PiLp.add_apply]; module
  map_smul' r c := by simp only [T, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

theorem L_apply (c : V3) : F.L c = F.T (c 0) (c 1) (c 2) := rfl

/-- `2√3 · √(8/3) = 4√2`, as the determinant of the frame. -/
theorem abs_det_L : |LinearMap.det F.L| = 4 * √2 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ)
  let M := LinearMap.toMatrix e.toBasis e.toBasis F.L
  have hdet : LinearMap.det F.L = M.det := (LinearMap.det_toMatrix e.toBasis F.L).symm
  have hM : ∀ i j, M i j = F.L (e j) i := by
    intro i j
    simp [M, LinearMap.toMatrix_apply, e]
  have hcol : ∀ i j, (M.transpose * M) i j = ⟪F.L (e i), F.L (e j)⟫ := by
    intro i j
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, hM, hM]
    simp [mul_comm]
  have h0 : F.L (e 0) = F.a := by simp [L_apply, T, e]
  have h1 : F.L (e 1) = F.b := by simp [L_apply, T, e]
  have h2 : F.L (e 2) = √(8/3) • F.n := by simp [L_apply, T, e]
  have h8 : √(8 / 3 : ℝ) * √(8 / 3 : ℝ) = 8 / 3 := Real.mul_self_sqrt (by norm_num)
  have hba : ⟪F.b, F.a⟫ = 2 := by rw [real_inner_comm]; exact F.hab
  have hna : ⟪F.n, F.a⟫ = 0 := by rw [real_inner_comm]; exact F.han
  have hnb : ⟪F.n, F.b⟫ = 0 := by rw [real_inner_comm]; exact F.hbn
  have haa : ⟪F.a, F.a⟫ = 4 := by rw [real_inner_self_eq_norm_sq, F.ha]; norm_num
  have hbb : ⟪F.b, F.b⟫ = 4 := by rw [real_inner_self_eq_norm_sq, F.hb]; norm_num
  have hnn : ⟪F.n, F.n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hn]; norm_num
  have hsq : M.det * M.det = 32 := by
    have : (M.transpose * M).det = 32 := by
      rw [Matrix.det_fin_three]
      simp only [hcol, h0, h1, h2, real_inner_smul_left, real_inner_smul_right, haa, hbb, hnn, hba, hna, hnb,
        F.hab, F.han, F.hbn]
      linear_combination 12 * h8
    rwa [Matrix.det_mul, Matrix.det_transpose] at this
  rw [hdet, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * √2), ← sq_eq_sq_iff_abs_eq_abs, mul_pow,
    Real.sq_sqrt (by norm_num)]
  linarith [pow_two M.det]

/-- The half-open unit cube about the origin. -/
def cube : Set V3 := {c | ∀ i, c i ∈ Set.Ico (-1/2 : ℝ) (1/2)}

theorem volume_cube : volume cube = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have e : cube = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 3 => Set.Ico (-1/2 : ℝ) (1/2)) := by
    ext c; simp [cube]
  rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,
    volume_pi_pi]
  norm_num

theorem measurableSet_cube : MeasurableSet cube := by
  have : cube = ⋂ i, (fun c : V3 => c i) ⁻¹' Set.Ico (-1/2 : ℝ) (1/2) := by ext c; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun c : V3 => c i) measurableSet_Ico

/-- The prism about the center `v`. -/
def cell (v : V3) : Set V3 := {w | w - v ∈ F.L '' cube}

theorem cell_eq (v : V3) : F.cell v = (fun w => w - v) ⁻¹' (F.L '' cube) := rfl

theorem det_ne : LinearMap.det F.L ≠ 0 := by
  intro h
  have := F.abs_det_L
  rw [h, abs_zero] at this
  have : 0 < 4 * √2 := by positivity
  linarith

theorem L_inj : Function.Injective F.L := by
  have : IsUnit F.L := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 F.det_ne)
  exact ((Module.End.isUnit_iff _).1 this).1

theorem T_inj {x y z x' y' z' : ℝ} (h : F.T x y z = F.T x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  have h' : F.L !₂[x, y, z] = F.L !₂[x', y', z'] := by simpa [L_apply] using h
  have := F.L_inj h'
  have e0 := congrArg (fun c : V3 => c 0) this
  have e1 := congrArg (fun c : V3 => c 1) this
  have e2 := congrArg (fun c : V3 => c 2) this
  exact ⟨by simpa using e0, by simpa using e1, by simpa using e2⟩

theorem mem_cell {w v : V3} : w ∈ F.cell v ↔ ∃ x y z : ℝ, x ∈ Set.Ico (-1/2 : ℝ) (1/2) ∧
    y ∈ Set.Ico (-1/2 : ℝ) (1/2) ∧ z ∈ Set.Ico (-1/2 : ℝ) (1/2) ∧ w = v + F.T x y z := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c 0, c 1, c 2, hc 0, hc 1, hc 2, by rw [← L_apply, h]; abel⟩
  · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
    refine ⟨!₂[x, y, z], ?_, by simp [L_apply]⟩
    intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz

theorem volume_cell (v : V3) : volume (F.cell v) = ENNReal.ofReal (4 * √2) := by
  simp only [cell_eq, sub_eq_add_neg]
  rw [measure_preimage_add_right, Measure.addHaar_image_linearMap, volume_cube, mul_one, F.abs_det_L]

theorem measurableSet_cell (v : V3) : MeasurableSet (F.cell v) := by
  have h : MeasurableSet (F.L '' cube) := by
    have hc : Continuous F.L := F.L.continuous_of_finiteDimensional
    exact measurableSet_cube.image_of_continuousOn_injOn hc.continuousOn F.L_inj.injOn
  exact (measurable_id.sub_const v) h

/-- The prisms cover space. -/
theorem cell_cover (w : V3) : ∃ v ∈ F.centers, w ∈ F.cell v := by
  obtain ⟨x, y, z, h⟩ := F.T_surj (w - F.p)
  have key : ∀ r : ℝ, r - ⌊r + 1/2⌋ ∈ Set.Ico (-1/2 : ℝ) (1/2) := fun r =>
    ⟨by linarith [Int.floor_le (r + 1/2)], by linarith [Int.lt_floor_add_one (r + 1/2)]⟩
  set k := ⌊z + 1/2⌋ with hk
  refine ⟨F.pt (⌊x - F.t k / 3 + 1/2⌋, ⌊y - F.t k / 3 + 1/2⌋, k), ⟨_, rfl⟩, F.mem_cell.2
    ⟨_, _, _, key (x - F.t k / 3), key (y - F.t k / 3), key z, ?_⟩⟩
  have hw : w = F.p + F.T x y z := by rw [h]; abel
  rw [hw, pt, add_assoc, T_add]
  congr 2 <;> ring

/-- Distinct prisms are disjoint. -/
theorem cell_disjoint {v v' : V3} (hv : v ∈ F.centers) (hv' : v' ∈ F.centers) (hne : v ≠ v') :
    Disjoint (F.cell v) (F.cell v') := by
  rw [Set.disjoint_left]
  intro w h h'
  obtain ⟨⟨m, l, k⟩, rfl⟩ := hv
  obtain ⟨⟨m', l', k'⟩, rfl⟩ := hv'
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := F.mem_cell.1 h
  obtain ⟨x', y', z', hx', hy', hz', e'⟩ := F.mem_cell.1 h'
  have h1 := e.symm.trans e'
  simp only [pt, add_assoc, T_add] at h1
  obtain ⟨h2, h3, h4⟩ := F.T_inj (add_left_cancel h1)
  have key : ∀ i j : ℤ, ∀ r s : ℝ, r ∈ Set.Ico (-1/2 : ℝ) (1/2) → s ∈ Set.Ico (-1/2 : ℝ) (1/2) →
      (i : ℝ) + r = j + s → i = j := by
    intro i j r s hr hs hh
    have a1 : (i : ℝ) < j + 1 := by linarith [hr.1, hs.2]
    have a2 : (j : ℝ) < i + 1 := by linarith [hr.2, hs.1]
    have a1' : i < j + 1 := by exact_mod_cast a1
    have a2' : j < i + 1 := by exact_mod_cast a2
    omega
  have hk : k = k' := key _ _ _ _ hz hz' h4
  subst hk
  have hm : m = m' := key _ _ _ _ hx hx' (by linarith)
  have hl : l = l' := key _ _ _ _ hy hy' (by linarith)
  subst hm hl
  exact hne rfl

/-- The prisms have bounded diameter. -/
theorem cell_subset {w v : V3} (h : w ∈ F.cell v) : dist w v ≤ 3 := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := F.mem_cell.1 h
  rw [dist_eq_norm, add_sub_cancel_left]
  have h1 := F.norm_T_sq x y z
  have sq : ∀ r : ℝ, r ∈ Set.Ico (-1/2 : ℝ) (1/2) → r ^ 2 ≤ 1/4 := fun r hr => by nlinarith [hr.1, hr.2]
  have := sq x hx
  have := sq y hy
  have := sq z hz
  apply le_of_sq_le_sq _ (by norm_num)
  nlinarith [sq_nonneg (x - y)]

theorem volume_ball3 (x : V3) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) ∧
    volume (ball x r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
  have h : volume (ball x r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact ⟨by rw [Measure.addHaar_closedBall_eq_addHaar_ball]; exact h, h⟩

theorem finite_inter (x : V3) (R : ℝ) : (F.centers ∩ closedBall x R).Finite := by
  have hs := F.separated
  have : DiscreteTopology F.centers := DiscreteTopology.of_forall_le_dist (r := 2) two_pos
    fun x y hne => hs x.2 y.2 (fun h => hne (Subtype.ext h))
  have hc : IsClosed F.centers := Metric.isClosed_of_pairwise_le_dist two_pos hs
  have := Metric.finite_isBounded_inter_isClosed (isDiscrete_iff_discreteTopology.2 this)
    (isBounded_closedBall (x := x) (r := R)) hc
  rwa [Set.inter_comm] at this

/-- The count as two inequalities, for any set between the open and the closed ball. -/
theorem count_bounds (x : V3) (R : ℝ) (B : Set V3) (h1 : ball x R ⊆ B) (h2 : B ⊆ closedBall x R)
    (hR : 0 ≤ R) :
    4 * √2 * (F.centers ∩ B).ncard ≤ 4 / 3 * π * (R + 3) ^ 3 ∧
    ∀ r, 0 ≤ r → r + 3 ≤ R → 4 / 3 * π * r ^ 3 ≤ 4 * √2 * (F.centers ∩ B).ncard := by
  have hfin : (F.centers ∩ B).Finite := (F.finite_inter x R).subset (Set.inter_subset_inter_right _ h2)
  have hU : volume (⋃ v ∈ hfin.toFinset, F.cell v) = ENNReal.ofReal (4 * √2 * (F.centers ∩ B).ncard) := by
    rw [measure_biUnion_finset]
    · simp only [volume_cell, Finset.sum_const, nsmul_eq_mul]
      rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * √2), ENNReal.ofReal_natCast]
    · intro v hv v' hv' hne
      simp only [Set.Finite.coe_toFinset] at hv hv'
      exact F.cell_disjoint hv.1 hv'.1 hne
    · exact fun v _ => F.measurableSet_cell v
  constructor
  · have hs : (⋃ v ∈ hfin.toFinset, F.cell v) ⊆ closedBall x (R + 3) := by
      intro w hw
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset] at hw
      obtain ⟨v, hv, hwv⟩ := hw
      have a := F.cell_subset hwv
      have b := mem_closedBall.1 (h2 hv.2)
      rw [mem_closedBall]
      linarith [dist_triangle w v x]
    have := measure_mono (μ := volume) hs
    rw [hU, (volume_ball3 x (by linarith)).1] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  · intro r hr hrR
    have hs : ball x r ⊆ ⋃ v ∈ hfin.toFinset, F.cell v := by
      intro w hw
      obtain ⟨v, hv, hwv⟩ := F.cell_cover w
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      refine ⟨v, ⟨hv, h1 ?_⟩, hwv⟩
      have a := F.cell_subset hwv
      rw [mem_ball] at hw ⊢
      rw [dist_comm] at a
      linarith [dist_triangle v w x]
    have := measure_mono (μ := volume) hs
    rw [hU, (volume_ball3 x hr).2] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- The absolute constant in the error term. -/
def countConst : ℝ := 63 * (4 / 3 * π) / (4 * √2)

/-- "A ball `B_R(x)` contains `|B_R|/(4√2) + O(R²)` centers, uniformly in `x` and in the packing." -/
theorem count (x : V3) (R : ℝ) (hR : 1 ≤ R) (B : Set V3) (h1 : ball x R ⊆ B) (h2 : B ⊆ closedBall x R) :
    |((F.centers ∩ B).ncard : ℝ) - 4 / 3 * π * R ^ 3 / (4 * √2)| ≤ countConst * R ^ 2 := by
  obtain ⟨hu, hl⟩ := F.count_bounds x R B h1 h2 (by linarith)
  set N : ℝ := ((F.centers ∩ B).ncard : ℝ)
  have hd : (0 : ℝ) < 4 * √2 := by positivity
  have hπ : (0 : ℝ) < 4 / 3 * π := by positivity
  have hup : 4 * √2 * N - 4 / 3 * π * R ^ 3 ≤ 63 * (4 / 3 * π) * R ^ 2 := by
    have : (R + 3) ^ 3 ≤ R ^ 3 + 63 * R ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hπ.le]
  have hlo : 4 / 3 * π * R ^ 3 - 4 * √2 * N ≤ 63 * (4 / 3 * π) * R ^ 2 := by
    by_cases h3 : 3 ≤ R
    · have a := hl (R - 3) (by linarith) (by linarith)
      have : R ^ 3 ≤ (R - 3) ^ 3 + 63 * R ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hπ.le]
    · have : R ^ 3 ≤ 63 * R ^ 2 := by nlinarith [sq_nonneg R]
      have hN : 0 ≤ 4 * √2 * N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hπ.le]
  have e : N - 4 / 3 * π * R ^ 3 / (4 * √2) = (4 * √2 * N - 4 / 3 * π * R ^ 3) / (4 * √2) := by
    field_simp
  have e' : countConst * R ^ 2 * (4 * √2) = 63 * (4 / 3 * π) * R ^ 2 := by
    rw [countConst]; field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, e']
  exact abs_le.2 ⟨by linarith, hup⟩

end Frame

end

end KeplerHand.Cons
