module

public import KeplerHand.Cons.CompactCore
public import KeplerHand.Contracts.Cons

/-! Section 24.4, the use of the equality case of Theorem B in the proof of Lemma 24.2
(`lem:compact`): a center of a packing has deficit zero if and only if its ball touches twelve
others. Theorem B with its equality case enters as the
hypothesis `TheoremB`. -/

@[expose] public section

open Filter Topology Metric
namespace KeplerHand.Cons.Compact

theorem Lfun_eq {h : ℝ} (hh : h ≤ 1.26) : Lfun h = (1.26 - h) / 0.26 :=
  max_eq_left (div_nonneg (by linarith) (by norm_num))

/-- The neighbors of `v`, moved to the origin and halved, form a local configuration with the
same weighted count. -/
theorem exists_local {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V) :
    ∃ (n : ℕ) (p : Fin n → V3), IsLocal p ∧ nbrSum V v = ∑ i, (1.26 - ‖p i‖) / 0.26 ∧
      ((n = 12 ∧ ∀ i, ‖p i‖ = 1) → (touching V v).ncard = 12) := by
  classical
  let F : Finset V3 := (finite_inter_closedBall hV v 2.52).toFinset.erase v
  have hF : ∀ w, w ∈ F ↔ w ≠ v ∧ w ∈ V ∧ dist w v ≤ 2.52 := by simp [F]
  let e := F.equivFin
  let p : Fin F.card → V3 := fun i => (2 : ℝ)⁻¹ • ((e.symm i : V3) - v)
  have hn : ∀ i, ‖p i‖ = dist (e.symm i : V3) v / 2 := fun i => by
    simp only [p, norm_smul, dist_eq_norm, norm_inv, Real.norm_ofNat]; ring
  have hm := fun i => (hF _).1 (e.symm i).2
  have hloc : IsLocal p := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · rw [hn]; linarith [hV (hm i).2.1 hv (hm i).1]
    · rw [hn]; linarith [(hm i).2.2]
    · have h1 : (e.symm i : V3) ≠ e.symm j := fun h => hij (e.symm.injective (Subtype.ext h))
      have h2 := hV (hm i).2.1 (hm j).2.1 h1
      have h3 : dist (p i) (p j) = dist (e.symm i : V3) (e.symm j) / 2 := by
        simp only [p, dist_smul₀, dist_sub_right, norm_inv, Real.norm_ofNat]; ring
      linarith
  have hs : nbrSum V v = ∑ i, Lfun ‖p i‖ := by
    rw [nbrSum_eq F (fun w hw => ⟨((hF w).1 hw).2.1, ((hF w).1 hw).1⟩)
      fun w a b c => (hF w).2 ⟨b, a, c.le⟩, ← Finset.sum_coe_sort F,
      ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [hn]
  refine ⟨_, p, hloc, ?_, ?_⟩
  · rw [hs, Finset.sum_congr rfl fun i _ => Lfun_eq (hloc.le i)]
  · rintro ⟨h12, h0⟩
    have : touching V v = F := by
      ext w
      simp only [Cons.touching, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨a, b⟩
        refine (hF w).2 ⟨?_, a, by rw [dist_comm, b]; norm_num⟩
        rintro rfl
        rw [dist_self] at b
        norm_num at b
      · intro hw
        refine ⟨((hF w).1 hw).2.1, ?_⟩
        have h1 := h0 (e ⟨w, hw⟩)
        rw [hn, Equiv.symm_apply_apply] at h1
        change dist w v / 2 = 1 at h1
        rw [dist_comm]
        linarith
    rw [this, Set.ncard_coe_finset, h12]

/-- Theorem B: the deficits are nonnegative. -/
theorem nbrSum_le (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V) :
    nbrSum V v ≤ 12 := by
  obtain ⟨n, p, hp, h, -⟩ := exists_local hV hv
  exact h ▸ (hB n p (fun i => ⟨hp.one_le i, hp.le i⟩)
    fun i j hij => by simpa [dist_eq_norm] using hp.sep i j hij).1

/-- The equality case of Theorem B: deficit zero means twelve touching balls. -/
theorem touching_of_nbrSum (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3}
    (hv : v ∈ V) (h : nbrSum V v = 12) : (touching V v).ncard = 12 := by
  obtain ⟨n, p, hp, h1, h2⟩ := exists_local hV hv
  exact h2 ((hB n p (fun i => ⟨hp.one_le i, hp.le i⟩)
    fun i j hij => by simpa [dist_eq_norm] using hp.sep i j hij).2.1 (h1 ▸ h))

/-- If the ball at `v` touches twelve others, the deficit vanishes. -/
theorem nbrSum_of_touching (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3}
    (hv : v ∈ V) (h : (touching V v).ncard = 12) : nbrSum V v = 12 := by
  classical
  refine le_antisymm (nbrSum_le hB hV hv) ?_
  let F : Finset V3 := (finite_inter_closedBall hV v 2.52).toFinset.erase v
  have hF : ∀ w, w ∈ F ↔ w ≠ v ∧ w ∈ V ∧ dist w v ≤ 2.52 := by simp [F]
  rw [nbrSum_eq F (fun w hw => ⟨((hF w).1 hw).2.1, ((hF w).1 hw).1⟩)
      fun w a b c => (hF w).2 ⟨b, a, c.le⟩]
  have hfin : (touching V v).Finite := Set.finite_of_ncard_ne_zero (by rw [h]; norm_num)
  have hsub : hfin.toFinset ⊆ F := by
    intro w hw
    obtain ⟨a, b⟩ := hfin.mem_toFinset.1 hw
    refine (hF w).2 ⟨?_, a, by rw [dist_comm, b]; norm_num⟩
    rintro rfl
    rw [dist_self] at b
    norm_num at b
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun w _ _ => Lfun_nonneg _)
  have h1 : ∀ w ∈ hfin.toFinset, Lfun (dist w v / 2) = 1 := fun w hw => by
    rw [dist_comm, (hfin.mem_toFinset.1 hw).2, Lfun_eq (by norm_num)]; norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin, h]
  norm_num

/-- In the limit of packings whose deficits tend to `0` uniformly on every `B_L`, every ball
touches twelve others. -/
theorem Conv.touching_ncard (hB : TheoremB) {V : ℕ → Set V3} {W : Set V3} (h : Conv V W)
    (hV : ∀ j, Separated (V j)) (hne : ∀ j, (V j).Nonempty)
    (hD : ∀ L : ℝ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ V j, ‖v‖ ≤ L → |12 - nbrSum (V j) v| ≤ ε) :
    ∀ v ∈ W, (touching W v).ncard = 12 := by
  intro v hv
  have hW := h.separated hV hne
  obtain ⟨u, hu, huv⟩ := h.exists_approx (fun j => isClosed_of_separated (hV j)) hne hv
  refine touching_of_nbrSum hB hW hv ?_
  refine tendsto_nhds_unique (h.tendsto_nbrSum hV hv hu huv) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hD (‖v‖ + 1) (ε / 2) (half_pos hε),
    huv.norm.eventually_lt_const (show ‖v‖ < ‖v‖ + 1 by linarith)] with j h1 h2
  rw [dist_comm, Real.dist_eq]
  linarith [h1 (u j) (hu j) h2.le]

end KeplerHand.Cons.Compact
