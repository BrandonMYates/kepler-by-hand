module

public import KeplerHand.Statements

/-! Section 24, Corollary `cor:thirteen`. `v` is a center of a packing of unit balls with centers
`C`, that is, distinct points of `C` are at distance at least two.

* `thirteen_sum` : (a), the distances from `v` to any thirteen other centers have sum `> 26.52`.
* `thirteenth_far` : (b), if twelve others touch the ball at `v`, every further center is at
  distance `> 2.52` from `v`.

As in the text, `v` is moved to the origin and all lengths are halved. The input is
`ThirteenBound`: thirteen points as in Theorem B have total lift `∑ (|pᵢ| - 1) > .26`, which is
Theorem B for `n = 13` with its equality case, `∑ (1.26 - |pᵢ|) < 12 (.26)`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Cons

/-- `v` at the origin, lengths halved: thirteen points with norms at least one and mutual distances
at least one have norms of sum greater than `13.26`. -/
theorem sum_norm_gt (h13 : ThirteenBound) (p : Fin 13 → V3) (h1 : ∀ i, 1 ≤ ‖p i‖)
    (h2 : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) : 13.26 < ∑ i, ‖p i‖ := by
  by_cases h : ∀ i, ‖p i‖ ≤ 1.26
  · -- the thirteen points are as in Theorem B
    have := h13 p ⟨h1, h, h2⟩
    simp only [U, lift, Finset.sum_sub_distrib] at this
    norm_num at this ⊢
    linarith
  · -- some `|pᵢ|` exceeds `1.26`, and the other twelve are at least one
    push Not at h
    obtain ⟨i, hi⟩ := h
    have e := Finset.add_sum_erase Finset.univ (fun j => ‖p j‖) (Finset.mem_univ i)
    have k := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j => ‖p j‖) 1 fun j _ => h1 j
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at k
    norm_num at k hi ⊢
    linarith

/-- the same for a finite set of centers, before halving -/
theorem sum_dist_gt (h13 : ThirteenBound) {C : Set V3} (hC : C.Pairwise fun x y => 2 ≤ dist x y)
    {v : V3} (hv : v ∈ C) (F : Finset V3) (hF : (F : Set V3) ⊆ C) (hvF : v ∉ F)
    (hc : F.card = 13) : 26.52 < ∑ w ∈ F, dist w v := by
  let e : Fin 13 ≃ F := (F.equivFinOfCardEq hc).symm
  let p : Fin 13 → V3 := fun i => (1 / 2 : ℝ) • ((e i : V3) - v)
  have hn : ∀ i, ‖p i‖ = dist (e i : V3) v / 2 := fun i => by
    simp only [p, norm_smul, dist_eq_norm]; norm_num; ring
  have hd : ∀ i j, dist (p i) (p j) = dist (e i : V3) (e j) / 2 := fun i j => by
    simp only [p, dist_smul₀, dist_sub_right]; norm_num; ring
  have h := sum_norm_gt h13 p
    (fun i => by
      have := hC (hF (e i).2) hv fun h => hvF (h ▸ (e i).2)
      rw [hn]; linarith)
    (fun i j hij => by
      have := hC (hF (e i).2) (hF (e j).2) fun h => hij (e.injective (Subtype.ext h))
      rw [hd]; linarith)
  have hs : ∑ i, dist (e i : V3) v = ∑ w ∈ F, dist w v := by
    rw [e.sum_comp (fun w : F => dist (w : V3) v), Finset.sum_coe_sort F fun w => dist w v]
  simp only [hn, ← Finset.sum_div, hs] at h
  norm_num at h ⊢
  linarith

/-- **Corollary (a).** -/
theorem thirteen_sum (h13 : ThirteenBound) {C : Set V3}
    (hC : C.Pairwise fun x y => 2 ≤ dist x y) {v : V3} (hv : v ∈ C) (F : Finset V3)
    (hF : (F : Set V3) ⊆ C) (hvF : v ∉ F) (hc : F.card = 13) : 26.52 < ∑ w ∈ F, dist w v :=
  sum_dist_gt h13 hC hv F hF hvF hc

open Classical in
/-- **Corollary (b).** `F` is the set of twelve centers whose balls touch the ball at `v`. -/
theorem thirteenth_far (h13 : ThirteenBound) {C : Set V3}
    (hC : C.Pairwise fun x y => 2 ≤ dist x y) {v : V3} (hv : v ∈ C) (F : Finset V3)
    (hF : (F : Set V3) ⊆ C) (hc : F.card = 12) (ht : ∀ w ∈ F, dist w v = 2) {w : V3} (hw : w ∈ C)
    (hwv : w ≠ v) (hwF : w ∉ F) : 2.52 < dist w v := by
  have hvF : v ∉ F := fun h => by simpa using ht v h
  have h := sum_dist_gt h13 hC hv (insert w F)
    (by rw [Finset.coe_insert]; exact Set.insert_subset hw hF)
    (by rw [Finset.mem_insert, not_or]; exact ⟨hwv.symm, hvF⟩)
    (by rw [Finset.card_insert_of_notMem hwF, hc])
  rw [Finset.sum_insert hwF, Finset.sum_congr rfl ht, Finset.sum_const, hc] at h
  norm_num at h ⊢
  linarith

end KeplerHand.Cons
