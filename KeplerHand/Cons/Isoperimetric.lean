module

public import KeplerHand.Contracts.Iso
public import KeplerHand.Cons.PrekopaLeindler

/-! The Brunn-Minkowski inequality in every dimension and the isoperimetric inequality for a finite union of
equal balls, as used in the proof of Corollary E (Section 24). -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal Pointwise
namespace KeplerHand.Iso

/-- Brunn-Minkowski in the multiplicative form -/
theorem bm_mul {n : ℕ} {l : ℝ} (l0 : 0 < l) (l1 : l < 1) {A B C : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (H : ∀ x ∈ A, ∀ y ∈ B, (1 - l) • x + l • y ∈ C) :
    volume A ^ (1 - l) * volume B ^ l ≤ volume C := by
  have l1' : 0 < 1 - l := by linarith
  have := prekopa_leindler n l l0 l1 (A.indicator 1) (B.indicator 1) (C.indicator 1)
    (measurable_one.indicator hA) (measurable_one.indicator hB) (measurable_one.indicator hC) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [hx, hy, H x hx y hy]
        · simp [hy, ENNReal.zero_rpow_of_pos l0]
      · simp [hx, ENNReal.zero_rpow_of_pos l1'])
  simpa [lintegral_indicator_one, hA, hB, hC] using this

/-- **Brunn-Minkowski**, for measurable sets of positive finite volume, `n ≥ 1`:
`|A|^{1/n} + |B|^{1/n} ≤ |C|^{1/n}` when `C` contains all sums `x + y` -/
theorem brunn_minkowski {n : ℕ} (hn : n ≠ 0) {A B C : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (A0 : 0 < volume.real A) (B0 : 0 < volume.real B) (Ct : volume C ≠ ∞)
    (H : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume.real A ^ (1 / n : ℝ) + volume.real B ^ (1 / n : ℝ) ≤ volume.real C ^ (1 / n : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set a := volume.real A ^ (1 / n : ℝ) with ha
  set b := volume.real B ^ (1 / n : ℝ) with hb
  have a0 : 0 < a := rpow_pos_of_pos A0 _
  have b0 : 0 < b := rpow_pos_of_pos B0 _
  have an : a ^ n = volume.real A := by rw [ha, one_div]; exact rpow_inv_natCast_pow A0.le hn
  have bn : b ^ n = volume.real B := by rw [hb, one_div]; exact rpow_inv_natCast_pow B0.le hn
  have s0 : 0 < a + b := by linarith
  have l1' : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  have sm : ∀ (c : ℝ), 0 < c → ∀ X : Set (EuclideanSpace ℝ (Fin n)), volume.real (c • X) = c ^ n * volume.real X := by
    intro c hc X
    rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      finrank_euclideanSpace_fin, abs_of_pos (by positivity)]; rfl
  have key := bm_mul (l := b / (a + b)) (by positivity) (by rw [div_lt_one s0]; linarith)
    (hA.const_smul₀ ((a + b) / a)) (hB.const_smul₀ ((a + b) / b)) hC (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have e1 : (a / (a + b)) • (((a + b) / a) • x) = x := by
        rw [smul_smul, show a / (a + b) * ((a + b) / a) = 1 by field_simp, one_smul]
      have e2 : (b / (a + b)) • (((a + b) / b) • y) = y := by
        rw [smul_smul, show b / (a + b) * ((a + b) / b) = 1 by field_simp, one_smul]
      show (1 - b / (a + b)) • (((a + b) / a) • x) + (b / (a + b)) • (((a + b) / b) • y) ∈ C
      rw [l1', e1, e2]; exact H x hx y hy)
  have k := ENNReal.toReal_mono Ct key
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at k
  change volume.real _ ^ _ * volume.real _ ^ _ ≤ volume.real C at k
  rw [sm _ (by positivity), sm _ (by positivity), ← an, ← bn, ← mul_pow, ← mul_pow,
    div_mul_cancel₀ _ a0.ne', div_mul_cancel₀ _ b0.ne', ← rpow_add (by positivity)] at k
  simp only [sub_add_cancel, rpow_one] at k
  calc a + b = ((a + b) ^ n) ^ (1 / n : ℝ) := by rw [one_div]; exact (pow_rpow_inv_natCast s0.le hn).symm
    _ ≤ _ := rpow_le_rpow (by positivity) k (by positivity)

theorem vol_ball {ρ : ℝ} (h : 0 ≤ ρ) (x : V3) : volume.real (Metric.closedBall x ρ) = 4 / 3 * π * ρ ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal (by positivity)]; ring

theorem union_compact (X : Finset V3) (ρ : ℝ) : IsCompact (⋃ x ∈ X, Metric.closedBall x ρ) :=
  X.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem ballsVol_pos {X : Finset V3} (hX : X.Nonempty) {r : ℝ} (hr : 0 < r) : 0 < ballsVol X r := by
  obtain ⟨x, hx⟩ := hX
  have h : volume.real (Metric.closedBall x r) ≤ ballsVol X r :=
    measureReal_mono (subset_biUnion_of_mem (u := fun x => Metric.closedBall x r) hx) (union_compact X r).measure_lt_top.ne
  rw [vol_ball hr.le] at h
  exact lt_of_lt_of_le (by positivity) h

/-- growth of the volume with the radius -/
theorem ballsVol_growth {X : Finset V3} (hX : X.Nonempty) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    (ballsVol X r ^ (1 / 3 : ℝ) + (4 / 3 * π) ^ (1 / 3 : ℝ) * e) ^ 3 ≤ ballsVol X (r + e) := by
  have bp : 0 < volume.real (Metric.closedBall (0 : V3) e) := by rw [vol_ball he.le]; positivity
  have h := brunn_minkowski (n := 3) (by norm_num) (union_compact X r).measurableSet
    (Metric.isClosed_closedBall (x := (0 : V3)) (ε := e)).measurableSet (union_compact X (r + e)).measurableSet
    (ballsVol_pos hX hr) bp (union_compact X (r + e)).measure_lt_top.ne (by
      intro x hx y hy
      simp only [mem_iUnion, Metric.mem_closedBall, exists_prop, dist_zero_right] at *
      obtain ⟨v, hv, hd⟩ := hx
      refine ⟨v, hv, ?_⟩
      calc dist (x + y) v ≤ dist (x + y) x + dist x v := dist_triangle _ _ _
        _ ≤ r + e := by rw [dist_self_add_left]; linarith)
  change ballsVol X r ^ _ + _ ≤ ballsVol X (r + e) ^ _ at h
  have ee : (e ^ 3 : ℝ) ^ (1 / 3 : ℝ) = e := by
    have := pow_rpow_inv_natCast he.le (n := 3) (by norm_num)
    simpa using this
  rw [vol_ball he.le, mul_rpow (by positivity) (by positivity)] at h
  push_cast at h
  rw [ee] at h
  have v0 := ballsVol_pos hX hr
  have v1 := ballsVol_pos hX (r := r + e) (by linarith)
  calc _ ≤ (ballsVol X (r + e) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
    _ = _ := by
      have := rpow_inv_natCast_pow v1.le (n := 3) (by norm_num)
      simpa using this

/-- the boundary area is at least `3 |W|^{2/3} (4π/3)^{1/3}`, written with cube roots -/
theorem iso_cube {X : Finset V3} (hX : X.Nonempty) {r : ℝ} (hr : 0 < r) {S : ℝ}
    (hS : HasDerivWithinAt (ballsVol X) S (Ici r) r) :
    3 * (ballsVol X r ^ (1 / 3 : ℝ)) ^ 2 * (4 / 3 * π) ^ (1 / 3 : ℝ) ≤ S := by
  have v0 := ballsVol_pos hX hr
  set V := ballsVol X r ^ (1 / 3 : ℝ) with hV
  set k := (4 / 3 * π) ^ (1 / 3 : ℝ) with hk
  have V0 : 0 < V := by positivity
  have k0 : 0 < k := by positivity
  have V3' : V ^ 3 = ballsVol X r := by
    have := rpow_inv_natCast_pow v0.le (n := 3) (by norm_num)
    simpa [hV] using this
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hS
  rw [Ici_sdiff_left] at hs
  refine ge_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
  have e0 : 0 < t - r := by linarith
  have g := ballsVol_growth hX hr e0
  rw [add_sub_cancel, ← hV, ← hk] at g
  rw [slope_def_field, le_div_iff₀ e0, ← V3']
  have : 0 ≤ 3 * V * (k * (t - r)) ^ 2 + (k * (t - r)) ^ 3 := by positivity
  nlinarith

theorem isoBalls : IsoBalls := by
  intro X hX r hr S hS
  have v0 := ballsVol_pos hX hr
  have h := pow_le_pow_left₀ (by positivity) (iso_cube hX hr hS) 3
  have a : (ballsVol X r ^ (1 / 3 : ℝ)) ^ 3 = ballsVol X r := by
    simpa using rpow_inv_natCast_pow v0.le (n := 3) (by norm_num)
  have b : ((4 / 3 * π) ^ (1 / 3 : ℝ)) ^ 3 = 4 / 3 * π := by
    simpa using rpow_inv_natCast_pow (x := 4 / 3 * π) (by positivity) (n := 3) (by norm_num)
  calc 36 * π * ballsVol X r ^ 2
      = 27 * ((ballsVol X r ^ (1 / 3 : ℝ)) ^ 3) ^ 2 * ((4 / 3 * π) ^ (1 / 3 : ℝ)) ^ 3 := by rw [a, b]; ring
    _ = (3 * (ballsVol X r ^ (1 / 3 : ℝ)) ^ 2 * (4 / 3 * π) ^ (1 / 3 : ℝ)) ^ 3 := by ring
    _ ≤ S ^ 3 := h

theorem isoBalls' : IsoBalls' := by
  intro X hX r hr S hS
  have v0 := ballsVol_pos hX hr
  have S0 : 0 ≤ S := le_trans (by positivity) (iso_cube hX hr hS)
  have h := rpow_le_rpow (by positivity) (isoBalls X hX r hr S hS) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast (ballsVol X r) 2, ← rpow_mul v0.le,
    ← rpow_natCast S 3, ← rpow_mul S0] at h
  norm_num at h ⊢
  exact h

end KeplerHand.Iso
