module

public import KeplerHand.VolCells.Defs

/-! Chapter 23, section 1, "Cutting the union": the covering half of the cutting. Up to a null set,
every point of the union of the open balls of radius `√2` about the sites lies in a cell of one of
the four types (`tileCover : TileCover`).

Argument. Given `z` in the union, minimise over `q` the largest of `|q-z|² - 2` and of
`|q-z|² - |q-v|²` for `v ∈ S`. At a minimiser `z` is in the convex hull of the active points (`q`
itself for the first term, `v` for the others), for otherwise a hyperplane separates `z` from them
and moving `q` along its normal lowers the maximum. If the first term is active, `q` is in no open
ball and the active sites are at distance `√2` from it; a Caratheodory reduction makes the vectors
`v - q` linearly independent, and `z` is in a cell of type 1, 2 or 3. Otherwise the active sites are
on a sphere about `q` of radius `< √2`, and Caratheodory puts `z` in a cell of type 4. The exceptions
are in the affine span of at most three sites, a null set. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

namespace Cover

/-- The affine spans of at most three sites. -/
def bad (S : Finset V3) : Set V3 :=
  ⋃ T ∈ S.powerset.filter (fun T => T.card ≤ 3), (affineSpan ℝ (T : Set V3) : Set V3)

lemma volume_bad (S : Finset V3) : volume (bad S) = 0 := by
  unfold bad
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun T hT => ?_
  have hT3 : T.card ≤ 3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).2
  apply Measure.addHaar_affineSubspace
  intro htop
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp at htop
  · have h1 : vectorSpan ℝ (T : Set V3) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have h2 := finrank_vectorSpan_image_finset_le ℝ (id : V3 → V3) T (n := T.card - 1)
      (by have := hne.card_pos; omega)
    rw [Finset.image_id, h1, finrank_top] at h2
    have h3 : Module.finrank ℝ V3 = 3 := by simp [V3]
    omega

lemma mem_bad {S T : Finset V3} (hT : T ⊆ S) (h3 : T.card ≤ 3) {z : V3}
    (hz : z ∈ convexHull ℝ (T : Set V3)) : z ∈ bad S := by
  unfold bad
  simp only [Set.mem_iUnion]
  exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, h3⟩, convexHull_subset_affineSpan _ hz⟩

/-- Separation of a point from a finite set, by a vector. -/
lemma exists_dir (A : Finset V3) (z : V3) (h : z ∉ convexHull ℝ (A : Set V3)) :
    ∃ d : V3, ∀ a ∈ A, inner ℝ d (a - z) < 0 := by
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (A : Set V3))
    (A.finite_toSet.isClosed_convexHull ℝ) h
  refine ⟨(InnerProductSpace.toDual ℝ V3).symm f, fun a ha => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, map_sub]
  have := hf a (subset_convexHull ℝ _ ha)
  linarith

lemma sq_move (q d z : V3) (t : ℝ) :
    ‖q + t • d - z‖ ^ 2 = ‖q - z‖ ^ 2 + 2 * t * inner ℝ d (q - z) + t ^ 2 * ‖d‖ ^ 2 := by
  have : q + t • d - z = (q - z) + t • d := by abel
  rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  ring

/-- The minimiser: `M` is the value of the maximum there. -/
lemma exists_min (S : Finset V3) (hS : S.Nonempty) (z : V3) : ∃ (q : V3) (M : ℝ),
    ‖q - z‖ ^ 2 - 2 ≤ M ∧ (∀ v ∈ S, ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 ≤ M) ∧
    ∀ p : V3, ¬ (‖p - z‖ ^ 2 - 2 < M ∧ ∀ v ∈ S, ‖p - z‖ ^ 2 - ‖p - v‖ ^ 2 < M) := by
  set G : V3 → ℝ := fun q => max (‖q - z‖ ^ 2 - 2)
    (S.sup' hS fun v => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2) with hG
  have hc : Continuous G := by
    apply Continuous.max (by fun_prop)
    exact Continuous.finset_sup'_apply hS (fun v _ => by fun_prop)
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall z 2).exists_isMinOn
    ⟨z, Metric.mem_closedBall_self (by norm_num)⟩ hc.continuousOn
  have hz : G z ≤ 0 := by
    simp only [hG, sub_self, norm_zero]
    refine max_le (by norm_num) (Finset.sup'_le _ _ fun v _ => ?_)
    have := sq_nonneg ‖z - v‖
    linarith
  have hmin : ∀ p, G q ≤ G p := by
    intro p
    by_cases hp : p ∈ Metric.closedBall z 2
    · exact hq hp
    · have h1 : G q ≤ G z := hq (Metric.mem_closedBall_self (by norm_num))
      have h2 : ‖p - z‖ ^ 2 - 2 ≤ G p := le_max_left _ _
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hp
      nlinarith
  refine ⟨q, G q, le_max_left _ _, fun v hv => ?_, fun p hp => ?_⟩
  · exact (Finset.le_sup' (fun v => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2) hv).trans (le_max_right _ _)
  · exact absurd (hmin p) (not_le.2 (max_lt hp.1 ((Finset.sup'_lt_iff hS).2 hp.2)))

/-- At the minimiser `z` is in the convex hull of the active points. -/
lemma exists_active (S : Finset V3) (hS : S.Nonempty) (z : V3) : ∃ (q : V3) (M : ℝ),
    ‖q - z‖ ^ 2 - 2 ≤ M ∧ (∀ v ∈ S, ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 ≤ M) ∧
    z ∈ convexHull ℝ (((S.filter fun v => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 = M) ∪
      (if ‖q - z‖ ^ 2 - 2 = M then {q} else ∅) : Finset V3) : Set V3) := by
  obtain ⟨q, M, h1, h2, h3⟩ := exists_min S hS z
  refine ⟨q, M, h1, h2, ?_⟩
  by_contra hz
  obtain ⟨d, hd⟩ := exists_dir _ z hz
  have e1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖q + t • d - z‖ ^ 2 - 2 < M := by
    rcases h1.lt_or_eq with h | h
    · have hc : Continuous fun t : ℝ => ‖q + t • d - z‖ ^ 2 - 2 := by fun_prop
      exact (hc.tendsto 0).eventually_lt_const (by simpa using h) |>.filter_mono nhdsWithin_le_nhds
    · have hdq : inner ℝ d (q - z) < 0 := hd q (by simp [h])
      have hc : Continuous fun t : ℝ => 2 * inner ℝ d (q - z) + t * ‖d‖ ^ 2 := by fun_prop
      have := (hc.tendsto 0).eventually_lt_const (u := 0) (by simp only [zero_mul, add_zero]; linarith)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      rw [sq_move]
      have := mul_neg_of_pos_of_neg (Set.mem_Ioi.1 ht0) ht
      nlinarith
  have e2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ v ∈ S, ‖q + t • d - z‖ ^ 2 - ‖q + t • d - v‖ ^ 2 < M := by
    rw [Filter.eventually_all_finset]
    intro v hv
    rcases (h2 v hv).lt_or_eq with h | h
    · have hc : Continuous fun t : ℝ => ‖q + t • d - z‖ ^ 2 - ‖q + t • d - v‖ ^ 2 := by fun_prop
      exact (hc.tendsto 0).eventually_lt_const (by simpa using h) |>.filter_mono nhdsWithin_le_nhds
    · have hdv : inner ℝ d (v - z) < 0 := hd v (by simp [h, hv])
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have := mul_neg_of_pos_of_neg (Set.mem_Ioi.1 ht0) hdv
      have e : inner ℝ d (v - z) = inner ℝ d (q - z) - inner ℝ d (q - v) := by
        rw [← inner_sub_right]; congr 1; abel
      rw [e] at this
      rw [sq_move, sq_move]
      nlinarith
  obtain ⟨t, ht⟩ := (e1.and e2).exists
  exact h3 _ ht

/-- Caratheodory for `Σ c ≤ 1`: the vectors can be taken linearly independent, with positive
coefficients. -/
lemma cone_reduce (q x : V3) : ∀ (n : ℕ) (T : Finset V3), T.card = n → ∀ c : V3 → ℝ,
    (∀ v ∈ T, 0 ≤ c v) → ∑ v ∈ T, c v ≤ 1 → x = ∑ v ∈ T, c v • (v - q) →
    ∃ T' ⊆ T, ∃ c' : V3 → ℝ, LinearIndependent ℝ (fun w : T' => (w : V3) - q) ∧
      (∀ v ∈ T', 0 < c' v) ∧ ∑ v ∈ T', c' v ≤ 1 ∧ x = ∑ v ∈ T', c' v • (v - q) := by
  intro n
  induction n with
  | zero =>
    intro T hT c h0 h1 hx
    refine ⟨T, subset_rfl, c, ?_, ?_, h1, hx⟩ <;> obtain rfl := Finset.card_eq_zero.1 hT
    · exact linearIndependent_empty_type
    · simp
  | succ n ih =>
    intro T hT c h0 h1 hx
    -- it is enough to have a representation with a zero coefficient
    have key : ∀ c' : V3 → ℝ, (∀ v ∈ T, 0 ≤ c' v) → ∑ v ∈ T, c' v ≤ 1 →
        x = ∑ v ∈ T, c' v • (v - q) → (∃ v ∈ T, c' v = 0) →
        ∃ T' ⊆ T, ∃ c' : V3 → ℝ, LinearIndependent ℝ (fun w : T' => (w : V3) - q) ∧
          (∀ v ∈ T', 0 < c' v) ∧ ∑ v ∈ T', c' v ≤ 1 ∧ x = ∑ v ∈ T', c' v • (v - q) := by
      rintro c' h0' h1' hx' ⟨v, hv, hcv⟩
      rw [← Finset.add_sum_erase _ _ hv, hcv, zero_add] at h1'
      rw [← Finset.add_sum_erase _ _ hv, hcv, zero_smul, zero_add] at hx'
      obtain ⟨T', hT', r⟩ := ih (T.erase v) (by rw [Finset.card_erase_of_mem hv, hT]; rfl) c'
        (fun w hw => h0' w (Finset.mem_of_mem_erase hw)) h1' hx'
      exact ⟨T', hT'.trans (Finset.erase_subset _ _), r⟩
    by_cases hzero : ∃ v ∈ T, c v = 0
    · exact key c h0 h1 hx hzero
    push Not at hzero
    have hpos : ∀ v ∈ T, 0 < c v := fun v hv => (h0 v hv).lt_of_ne' (hzero v hv)
    by_cases hli : LinearIndependent ℝ (fun w : T => (w : V3) - q)
    · exact ⟨T, subset_rfl, c, hli, hpos, h1, hx⟩
    -- a relation with nonnegative sum and a positive coefficient
    have hrel : ∃ l : V3 → ℝ, ∑ v ∈ T, l v • (v - q) = 0 ∧ 0 ≤ ∑ v ∈ T, l v ∧
        ∃ v ∈ T, 0 < l v := by
      rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hg, i, hi⟩ := hli
      set l : V3 → ℝ := fun v => if h : v ∈ T then g ⟨v, h⟩ else 0 with hl
      have hl0 : ∑ v ∈ T, l v • (v - q) = 0 := by
        rw [← Finset.sum_coe_sort, ← hg]
        exact Finset.sum_congr rfl fun v _ => by simp [hl]
      have hli : l i ≠ 0 := by simpa [hl] using hi
      have pos : ∀ m : V3 → ℝ, m i ≠ 0 → 0 ≤ ∑ v ∈ T, m v → ∃ v ∈ T, 0 < m v := by
        intro m hm hs
        by_contra hcon
        push Not at hcon
        have := (Finset.sum_eq_zero_iff_of_nonpos hcon).1
          (le_antisymm (Finset.sum_nonpos hcon) hs) i i.2
        exact hm this
      rcases le_total 0 (∑ v ∈ T, l v) with h | h
      · exact ⟨l, hl0, h, pos l hli h⟩
      · have h' : 0 ≤ ∑ v ∈ T, (fun v => - l v) v := by simpa using h
        exact ⟨fun v => - l v, by simp [neg_smul, -neg_sub, hl0], h',
          pos (fun v => - l v) (by simpa using hli) h'⟩
    obtain ⟨l, hl0, hls, v₁, hv₁, hlv₁⟩ := hrel
    obtain ⟨v₀, hv₀, hmin⟩ := (T.filter fun v => 0 < l v).exists_min_image (fun v => c v / l v)
      ⟨v₁, Finset.mem_filter.2 ⟨hv₁, hlv₁⟩⟩
    rw [Finset.mem_filter] at hv₀
    have ht : 0 ≤ c v₀ / l v₀ := div_nonneg (h0 _ hv₀.1) hv₀.2.le
    refine key (fun v => c v - c v₀ / l v₀ * l v) (fun v hv => ?_) ?_ ?_ ⟨v₀, hv₀.1, ?_⟩
    · rcases le_or_gt (l v) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ht h
        have := h0 v hv
        linarith
      · have := hmin v (Finset.mem_filter.2 ⟨hv, h⟩)
        rw [le_div_iff₀ h] at this
        linarith
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have := mul_nonneg ht hls
      linarith
    · simp only [sub_smul, mul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hl0, smul_zero, sub_zero, hx]
    · have := hv₀.2.ne'
      field_simp; ring

end Cover

open Cover

theorem tileCover : TileCover := by
  intro S _
  refine ⟨bad S, volume_bad S, fun z hz => ?_⟩
  simp only [ballU, Set.mem_iUnion, Metric.mem_ball] at hz
  obtain ⟨v₀, hv₀, hzv⟩ := hz
  obtain ⟨q, M, h1, h2, h3⟩ := exists_active S ⟨v₀, hv₀⟩ z
  by_cases hbad : z ∈ bad S
  · exact Or.inl hbad
  refine Or.inr ?_
  simp only [Set.mem_iUnion]
  set T := S.filter fun v => ‖q - z‖ ^ 2 - ‖q - v‖ ^ 2 = M with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  by_cases hM : ‖q - z‖ ^ 2 - 2 = M
  · -- types 1, 2, 3
    have hK : q ∈ Kset S := by
      intro w hw
      rw [dist_eq_norm]
      apply Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      have := h2 w hw
      linarith
    have hd : ∀ w ∈ T, dist q w = Real.sqrt 2 := by
      intro w hw
      rw [dist_eq_norm, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _)]
      have := (Finset.mem_filter.1 hw).2
      nlinarith
    have hqT : q ∉ T := by
      intro h
      have := hd q h
      rw [dist_self] at this
      have : 0 < Real.sqrt 2 := by positivity
      linarith
    rw [ite_eq_left hM, Finset.union_comm, ← Finset.insert_eq, Finset.mem_convexHull'] at h3
    obtain ⟨w, hw0, hw1, hwz⟩ := h3
    rw [Finset.sum_insert hqT] at hw1 hwz
    have hq0 := hw0 q (Finset.mem_insert_self _ _)
    have hx : z - q = ∑ v ∈ T, w v • (v - q) := by
      simp only [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hwz,
        show ∑ v ∈ T, w v = 1 - w q by linarith, sub_smul, one_smul]
      abel
    obtain ⟨T', hT', c, hli, hc0, hc1, hcz⟩ := cone_reduce q (z - q) _ T rfl w
      (fun v hv => hw0 v (Finset.mem_insert_of_mem hv)) (by linarith) hx
    have hz' : z = q + ∑ v ∈ T', c v • (v - q) := by rw [← hcz]; abel
    have hlt : ∑ v ∈ T', c v < 1 := by
      refine hc1.lt_of_ne fun h => hbad (mem_bad (hT'.trans hTS) ?_ ?_)
      · have := hli.fintype_card_le_finrank
        simpa [V3] using this
      · rw [Finset.mem_convexHull']
        refine ⟨c, fun v hv => (hc0 v hv).le, h, ?_⟩
        rw [hz']
        simp only [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h, one_smul]
        abel
    have hne : T'.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      rw [Finset.sum_empty, add_zero] at hz'
      have := hK v₀ hv₀
      rw [← hz'] at this
      linarith
    exact ⟨T', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hT'.trans hTS), hne⟩,
      Or.inl ⟨q, ⟨hK, fun w hw => hd w (hT' hw)⟩, hli, c, hc0, hlt, hz'⟩⟩
  · -- type 4
    rw [ite_eq_right hM, Finset.union_empty, convexHull_eq_union] at h3
    simp only [Set.mem_iUnion] at h3
    obtain ⟨T', hT', hai, hzT⟩ := h3
    have hT' : T' ⊆ T := by exact_mod_cast hT'
    have hcard : T'.card ≤ 4 := by
      have := hai.card_le_finrank_succ
      have h4 : Module.finrank ℝ (vectorSpan ℝ (Set.range fun w : T' => (w : V3))) ≤ 3 := by
        have := Submodule.finrank_le (vectorSpan ℝ (Set.range fun w : T' => (w : V3)))
        simpa [V3] using this
      rw [Fintype.card_coe] at this
      exact this.trans (Nat.succ_le_succ h4)
    have h4 : T'.card = 4 := by
      by_contra h
      exact hbad (mem_bad (hT'.trans hTS) (by omega) hzT)
    rw [Finset.mem_convexHull'] at hzT
    obtain ⟨c, hc0, hc1, hcz⟩ := hzT
    have hpos : ∀ v ∈ T', 0 < c v := by
      intro v hv
      refine (hc0 v hv).lt_of_ne' fun h => hbad (mem_bad (T := T'.erase v)
        ((Finset.erase_subset _ _).trans (hT'.trans hTS))
        (by rw [Finset.card_erase_of_mem hv, h4]) ?_)
      rw [Finset.mem_convexHull']
      refine ⟨c, fun w hw => hc0 w (Finset.mem_of_mem_erase hw), ?_, ?_⟩
      · rw [← hc1, ← Finset.add_sum_erase _ _ hv, h, zero_add]
      · rw [← hcz, ← Finset.add_sum_erase _ _ hv, h, zero_smul, zero_add]
    have hlt := h1.lt_of_ne hM
    have hne : T'.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨T', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hT'.trans hTS), hne⟩,
      Or.inr ⟨⟨h4, hai, q, Real.sqrt (‖q - z‖ ^ 2 - M), ?_, ?_⟩, c, hpos, hc1, hcz.symm⟩⟩
    · exact Real.sqrt_lt_sqrt_iff_of_pos (by norm_num) |>.2 (by linarith)
    · intro w hw
      have := (Finset.mem_filter.1 (hT' hw)).2
      rw [dist_comm, dist_eq_norm, show ‖q - z‖ ^ 2 - M = ‖q - w‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]

end
end KeplerHand.Vol
