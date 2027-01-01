module

public import KeplerHand.Conclusion

/-! Chapter 21, "Use at a center of a packing" (Conclusion.tex), for a packing with any number of
centers. Finiteness is the paper's argument: the disjoint open balls of radius `1/2` around the
centers at distance at most `1.26` lie in a ball of radius `1.76`. -/

@[expose] public section

open MeasureTheory Metric
open scoped BigOperators
namespace KeplerHand

/-- The centers at distance at most `1.26` from `v`. -/
def near (S : Set V3) (v : V3) : Set V3 := {w | w ∈ S ∧ w ≠ v ∧ dist w v ≤ 1.26}

theorem card_near_le (S : Set V3) (hS : S.Pairwise fun x y => 1 ≤ dist x y) (v : V3)
    (F : Finset V3) (hF : (F : Set V3) ⊆ near S v) : (F.card : ℝ) ≤ 3.52 ^ 3 := by
  have hsub : (⋃ w ∈ F, ball w (1 / 2 : ℝ)) ⊆ ball v 1.76 := by
    intro x hx
    simp only [Set.mem_iUnion, mem_ball, exists_prop] at hx ⊢
    obtain ⟨w, hw, hx⟩ := hx
    have := (hF hw).2.2
    linarith [dist_triangle x w v]
  have hdis : (F : Set V3).PairwiseDisjoint fun w => ball w (1 / 2 : ℝ) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hS (hF hx).1 (hF hy).1 hxy])
  have h := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis fun _ _ => measurableSet_ball] at h
  have hr : ∀ (x : V3) (r : ℝ), 0 < r → volume.real (ball x r) = r ^ 3 * volume.real (ball (0 : V3) 1) := by
    intro x r hr
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Measure.real]
  have hpos : 0 < volume.real (ball (0 : V3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h' : ∑ w ∈ F, volume.real (ball w (1 / 2 : ℝ)) ≤ volume.real (ball v 1.76) := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum fun _ _ => measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne h
  rw [hr v 1.76 (by norm_num), Finset.sum_congr rfl fun w _ => hr w (1 / 2) (by norm_num),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h'
  have := le_of_mul_le_mul_right h' hpos
  norm_num at this ⊢
  linarith

theorem near_finite (S : Set V3) (hS : S.Pairwise fun x y => 1 ≤ dist x y) (v : V3) :
    (near S v).Finite := by
  by_contra h
  obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq h 44
  have := card_near_le S hS v F hF
  rw [hc] at this
  norm_num at this

/-- Only finitely many of the other centers contribute. -/
theorem support_finite (S : Set V3) (hS : S.Pairwise fun x y => 1 ≤ dist x y) (v : V3) :
    ((S \ {v}) ∩ Function.support fun w => Lfun (dist w v)).Finite := by
  refine (near_finite S hS v).subset fun w hw => ⟨hw.1.1, hw.1.2, ?_⟩
  by_contra h
  push Not at h
  exact hw.2 (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))

/-- **Use at a center of a packing.** If the centers are at least one apart, the sum over all other
centers of `[(1.26 - r)/.26]₊`, for center distance `r`, is at most twelve. -/
theorem center_sum_le (hN : NeighborBound) (S : Set V3)
    (hS : S.Pairwise fun x y => 1 ≤ dist x y) (v : V3) (hv : v ∈ S) :
    ∑ᶠ w ∈ S \ {v}, Lfun (dist w v) ≤ 12 := by
  classical
  have hfin := support_finite S hS v
  rw [finsum_mem_eq_sum _ hfin]
  set F := hfin.toFinset with hFdef
  have hF : ∀ w ∈ F, w ∈ S ∧ w ≠ v := fun w hw => by
    have := (hfin.mem_toFinset.1 hw).1
    exact ⟨this.1, this.2⟩
  have hvF : v ∉ F := fun h => (hF v h).2 rfl
  let g : V3 → V3 := fun w => (2 : ℝ) • w
  have hg : Function.Injective g := smul_right_injective V3 two_ne_zero
  have hd : ∀ x y, dist (g x) (g y) = 2 * dist x y := fun x y => by
    simp [g, dist_eq_norm, ← smul_sub, norm_smul]
  have hsep : Separated ((insert v F).image g : Finset V3) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_insert] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have hx' : x ∈ S := hx.elim (fun h => h ▸ hv) fun h => (hF x h).1
    have hy' : y ∈ S := hy.elim (fun h => h ▸ hv) fun h => (hF y h).1
    have := hS hx' hy' fun h => hxy (by rw [h])
    change 2 ≤ dist (g x) (g y)
    rw [hd]; linarith
  have key := deficit_nonneg hN _ hsep (g v) (Finset.mem_image_of_mem g (Finset.mem_insert_self v F))
  have he : ((insert v F).image g).erase (g v) = F.image g := by
    rw [Finset.image_insert, Finset.erase_insert]
    simpa [hg.eq_iff] using hvF
  rw [deficit, he, Finset.sum_image fun _ _ _ _ h => hg h] at key
  have : ∀ w, Lfun (dist (g w) (g v) / 2) = Lfun (dist w v) := fun w => by
    rw [hd]; congr 1; ring
  simp only [this] at key
  linarith

end KeplerHand
