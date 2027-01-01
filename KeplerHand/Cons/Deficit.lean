module

public import KeplerHand.Cons.Count
public import KeplerHand.Contracts.Cons

/-! Section 24.7: the deficits of an infinite packing, and (eq:deficitsum).
* `defi_eq`: `D_v` for `V` is `D_v` for any finite part of `V` that contains the centers near `v`.
* `defi_le`: "the deficits with respect to `S` are at least those with respect to `V`".
* `touching_of_defi`: "by the equality case of Theorem B every ball touches twelve others".
* `deficitSum : TheoremA2 → DeficitSum`. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
open scoped BigOperators
namespace KeplerHand.Cons.Equal

theorem Lfun_nonneg (h : ℝ) : 0 ≤ Lfun h := le_max_right _ _
theorem Lfun_pos {h : ℝ} (hh : Lfun h ≠ 0) : h < 1.26 := by
  by_contra hcon
  exact hh (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))

theorem defi_eq {V : Set V3} {S : Finset V3} {v : V3} (hS : (S : Set V3) ⊆ V)
    (h : V ∩ ball v 2.52 ⊆ S) : defi V v = deficit S v := by
  unfold defi deficit
  congr 1
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext w
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Function.mem_support,
    Finset.coe_erase, Finset.mem_coe]
  refine and_congr_left fun hw => and_congr_left fun _ => ⟨fun hv => ?_, fun hv => hS hv⟩
  exact h ⟨hv, by have := Lfun_pos hw; rw [mem_ball]; linarith⟩

theorem deficit_anti {S S' : Finset V3} (h : S ⊆ S') (v : V3) : deficit S' v ≤ deficit S v := by
  unfold deficit
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase v h)
    (f := fun w => Lfun (dist w v / 2)) fun w _ _ => Lfun_nonneg _
  linarith

theorem exists_near {V : Set V3} (hV : Separated V) (S : Finset V3) (hS : (S : Set V3) ⊆ V) (v : V3) :
    ∃ S' : Finset V3, S ⊆ S' ∧ (S' : Set V3) ⊆ V ∧ V ∩ ball v 2.52 ⊆ S' := by
  classical
  have hf := fin_ball hV v 2.52
  refine ⟨S ∪ hf.toFinset, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.coe_union, hf.coe_toFinset]
    exact Set.union_subset hS Set.inter_subset_left
  · rw [Finset.coe_union, hf.coe_toFinset]
    exact Set.subset_union_right

theorem defi_le {V : Set V3} (hV : Separated V) {S : Finset V3} (hS : (S : Set V3) ⊆ V) (v : V3) :
    defi V v ≤ deficit S v := by
  obtain ⟨S', h1, h2, h3⟩ := exists_near hV S hS v
  rw [defi_eq h2 h3]
  exact deficit_anti h1 v

theorem defi_nonneg (hA : TheoremA2) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V) :
    0 ≤ defi V v := by
  obtain ⟨S', h1, h2, h3⟩ := exists_near hV {v} (by simpa using hv) v
  rw [defi_eq h2 h3]
  exact (hA.2 S' (hV.mono h2)).2 v (h1 (by simp))

theorem defi_shift (V : Set V3) (y v : V3) : defi (shift V y) v = defi V (v + y) := by
  unfold defi
  congr 1
  have : V \ {v + y} = (fun w => w + y) '' (shift V y \ {v}) := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, shift, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w - y, ⟨by simpa using h1, fun e => h2 (by rw [← e]; simp)⟩, by simp⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, fun e => h2 (add_right_cancel e)⟩
  rw [this, finsum_mem_image (add_left_injective y).injOn]
  simp

theorem shift_sep {V : Set V3} (hV : Separated V) (y : V3) : Separated (shift V y) := by
  intro a ha b hb hab
  have := hV ha hb (fun e => hab (add_right_cancel e))
  simpa using this

theorem touching_of_defi (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V)
    (h0 : defi V v = 0) : (touching V v).ncard = 12 := by
  classical
  have hf : (V ∩ ball v 3).Finite := fin_ball hV v 3
  set S := hf.toFinset with hSd
  have hS : (S : Set V3) ⊆ V := by rw [hf.coe_toFinset]; exact Set.inter_subset_left
  have hS3 : V ∩ ball v 2.52 ⊆ S := by
    rw [hf.coe_toFinset]; exact Set.inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  rw [defi_eq hS hS3] at h0
  set N := (S.erase v).filter (fun w => dist w v / 2 ≤ 1.26) with hN
  have hmem : ∀ w ∈ N, w ∈ V ∧ w ≠ v ∧ dist w v / 2 ≤ 1.26 := by
    intro w hw
    simp only [hN, Finset.mem_filter, Finset.mem_erase] at hw
    exact ⟨hS hw.1.2, hw.1.1, hw.2⟩
  let e := N.equivFin.symm
  let p : Fin N.card → V3 := fun i => (1 / 2 : ℝ) • ((e i : V3) - v)
  have hnorm : ∀ i, ‖p i‖ = dist (e i : V3) v / 2 := by
    intro i
    simp only [p, norm_smul, dist_eq_norm]
    norm_num
    ring
  have key := hB _ p (fun i => by
      have h := hmem _ (e i).2
      have := hV h.1 hv h.2.1
      rw [hnorm]; exact ⟨by linarith, h.2.2⟩) (fun i j hij => by
      have hne : (e i : V3) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
      have h2 := hV (hmem _ (e i).2).1 (hmem _ (e j).2).1 hne
      have : ‖p i - p j‖ = dist (e i : V3) (e j : V3) / 2 := by
        simp only [p, dist_eq_norm, ← smul_sub, norm_smul, sub_sub_sub_cancel_right]
        norm_num
        ring
      rw [this]; linarith)
  have hsum : ∑ w ∈ S.erase v, Lfun (dist w v / 2) = ∑ i, (1.26 - ‖p i‖) / 0.26 := by
    have h1 : ∑ w ∈ S.erase v, Lfun (dist w v / 2) = ∑ w ∈ N, Lfun (dist w v / 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hw'
      have : ¬ dist w v / 2 ≤ 1.26 := fun h => hw' (Finset.mem_filter.2 ⟨hw, h⟩)
      push Not at this
      exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    rw [h1, ← Finset.sum_coe_sort, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hmem _ (e i).2).2.2
    rw [Lfun, max_eq_left (div_nonneg (by linarith) (by norm_num)), hnorm]
  have h12 : ∑ i, (1.26 - ‖p i‖) / 0.26 = 12 := by
    rw [← hsum]; unfold deficit at h0; linarith
  obtain ⟨hc, hp⟩ := key.2.1 h12
  have : touching V v = N := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      rw [dist_comm] at h2
      have hwS : w ∈ S := hf.mem_toFinset.2 ⟨h1, by rw [mem_ball, h2]; norm_num⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_erase.2
        ⟨fun e => by rw [e, dist_self] at h2; norm_num at h2, hwS⟩, by rw [h2]; norm_num⟩)
    · intro hw
      have hw : w ∈ N := hw
      refine ⟨(hmem w hw).1, ?_⟩
      have := hp (e.symm ⟨w, hw⟩)
      rw [hnorm, Equiv.apply_symm_apply] at this
      rw [dist_comm]; linarith
  rw [this, Set.ncard_coe_finset, hc]

/-- (eq:deficitsum) -/
theorem deficitSum (hA : TheoremA2) : DeficitSum := by
  refine ⟨4 * Real.pi / 3 * 15, fun V hV x R hR => ?_⟩
  have hf := fin_ball hV x R
  set S := hf.toFinset with hSd
  have hS : (S : Set V3) = V ∩ ball x R := hf.coe_toFinset
  have hSV : (S : Set V3) ⊆ V := by rw [hS]; exact Set.inter_subset_left
  have h1 := (hA.2 S (hV.mono hSV)).1
  have hk : 0 < k₂ := lt_trans (by norm_num) hA.1.1
  have h2 : ∑ᶠ v ∈ V ∩ ball x R, defi V v ≤ ∑ v ∈ S, deficit S v := by
    rw [← hS, finsum_mem_coe_finset]
    exact Finset.sum_le_sum fun v _ => defi_le hV hSV v
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_pos Real.pi_pos hk).le
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 1.42 := by nlinarith
  have h3 : (volume (⋃ v ∈ S, ball v (Real.sqrt 2))).toReal ≤
      4 * Real.pi / 3 * (R + Real.sqrt 2) ^ 3 := by
    rw [← Density.vol_ball x (by linarith)]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono ?_)
    refine Set.iUnion₂_subset fun v hv => ball_subset_ball' ?_
    have := mem_ball.1 (hf.mem_toFinset.1 hv).2
    linarith
  have h4 : (R + Real.sqrt 2) ^ 3 ≤ R ^ 3 + 15 * R ^ 2 := by
    have : (R + Real.sqrt 2) ^ 3 = R ^ 3 + 3 * Real.sqrt 2 * R ^ 2 + 6 * R + 2 * Real.sqrt 2 := by
      have : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs]
      linear_combination 3 * R * hs + this
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg R)]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * Real.pi / 3 by positivity)
  rw [Density.vol_ball x (by linarith), Set.ncard_eq_toFinset_card _ hf]
  linarith

end KeplerHand.Cons.Equal
