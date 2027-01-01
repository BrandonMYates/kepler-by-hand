module

public import KeplerHand.Statements

/-! Chapter 21 and the end of Chapter 23, section 1: the neighbor bound and the finite union theorem,
deduced from the top-level contracts. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand

theorem IsLocal.U_nonneg {n : ℕ} {p : Fin n → V3} (hp : IsLocal p) : 0 ≤ U p :=
  Finset.sum_nonneg fun i _ => sub_nonneg.2 (hp.one_le i)

theorem thirteenBound (h14 : FourteenBound) (hc : CoverStep) (hh : HullTriExists)
    (h3 : ExcessGeThreeImpossible) (h2 : ExcessGeTwo) (he : ExcessTwoImpossible) :
    ThirteenBound := by
  intro p hp
  by_contra hU
  push Not at hU
  have hcov : Covers p := hc 13 p hp fun q hq => by
    have := h14 q hq
    linarith
  obtain ⟨T, hT⟩ := hh 13 p hp hcov
  have := he p T hp hT (le_antisymm (h3 p T hp hT hU) (h2 T))
  linarith

theorem neighborBound (h15 : HarmonicBound) (h14 : FourteenBound) (h13 : ThirteenBound) :
    NeighborBound := by
  intro n p hp
  have hU := hp.U_nonneg
  rcases le_or_gt n 12 with h | h
  · have : (n : ℝ) ≤ 12 := by exact_mod_cast h
    have : 0 ≤ U p / 0.26 := by positivity
    linarith
  · obtain rfl | rfl | h' : n = 13 ∨ n = 14 ∨ 15 ≤ n := by omega
    · have := h13 p hp
      have : 1 < U p / 0.26 := by rw [lt_div_iff₀ (by norm_num)]; linarith
      push_cast
      linarith
    · have := h14 p hp
      have : 2 < U p / 0.26 := by rw [lt_div_iff₀ (by norm_num)]; linarith
      push_cast
      linarith
    · linarith [h15 n p h' hp]

/-- The strict inequality of Chapter 21: with thirteen or more neighbors `n - E < 12`. -/
theorem neighborBound_strict (h15 : HarmonicBound) (h14 : FourteenBound) (h13 : ThirteenBound)
    {n : ℕ} (hn : 13 ≤ n) (p : Fin n → V3) (hp : IsLocal p) : (n : ℝ) - U p / 0.26 < 12 := by
  obtain rfl | rfl | h' : n = 13 ∨ n = 14 ∨ 15 ≤ n := by omega
  · have := h13 p hp
    have : 1 < U p / 0.26 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    push_cast
    linarith
  · have := h14 p hp
    have : 2 < U p / 0.26 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    push_cast
    linarith
  · linarith [h15 n p h' hp]

/-- The case of equality in the neighbor bound (first lines of the proof in Chapter 21):
twelve neighbors, all with zero lift. -/
theorem neighborBound_eq_iff (h15 : HarmonicBound) (h14 : FourteenBound) (h13 : ThirteenBound)
    {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) :
    (n : ℝ) - U p / 0.26 = 12 ↔ n = 12 ∧ ∀ i, lift p i = 0 := by
  have hl : ∀ i ∈ Finset.univ, 0 ≤ lift p i := fun i _ => sub_nonneg.2 (hp.one_le i)
  constructor
  · intro h
    have hn : n ≤ 12 := by
      by_contra hn
      exact absurd h (neighborBound_strict h15 h14 h13 (by omega) p hp).ne
    have hn' : (n : ℝ) ≤ 12 := by exact_mod_cast hn
    have hU := hp.U_nonneg
    have h0 : 0 ≤ U p / 0.26 := by positivity
    have hU0 : U p = 0 := by
      have : U p / 0.26 = 0 := by linarith
      have h26 : (0.26 : ℝ) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.1 this).resolve_right h26
    refine ⟨by exact_mod_cast (show (n : ℝ) = 12 by linarith), fun i => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg hl).1 hU0 i (Finset.mem_univ i)
  · rintro ⟨rfl, h⟩
    have : U p = 0 := Finset.sum_eq_zero fun i _ => h i
    rw [this]; norm_num

/-- The remark "Use at a center of a packing". -/
theorem deficit_nonneg (hN : NeighborBound) (S : Finset V3) (hS : Separated (S : Set V3))
    (v : V3) (hv : v ∈ S) : 0 ≤ deficit S v := by
  classical
  set N := (S.erase v).filter (fun w => dist w v / 2 ≤ 1.26) with hNdef
  have hmem : ∀ w ∈ N, w ∈ S ∧ w ≠ v ∧ dist w v / 2 ≤ 1.26 := by
    intro w hw
    simp only [hNdef, Finset.mem_filter, Finset.mem_erase] at hw
    exact ⟨hw.1.2, hw.1.1, hw.2⟩
  let e := N.equivFin.symm
  let p : Fin N.card → V3 := fun i => (1 / 2 : ℝ) • ((e i : V3) - v)
  have hnorm : ∀ i, ‖p i‖ = dist (e i : V3) v / 2 := by
    intro i
    simp only [p, norm_smul, dist_eq_norm]
    norm_num
    ring
  have hp : IsLocal p := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · have := hmem _ (e i).2
      have := hS this.1 hv this.2.1
      rw [hnorm]; linarith
    · rw [hnorm]; exact (hmem _ (e i).2).2.2
    · have hne : (e i : V3) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
      have h2 := hS (hmem _ (e i).2).1 (hmem _ (e j).2).1 hne
      have : dist (p i) (p j) = dist (e i : V3) (e j : V3) / 2 := by
        simp only [p, dist_eq_norm, ← smul_sub, norm_smul, sub_sub_sub_cancel_right]
        norm_num
        ring
      rw [this]; linarith
  have key := hN _ p hp
  have hsum : ∑ w ∈ S.erase v, Lfun (dist w v / 2) = (N.card : ℝ) - U p / 0.26 := by
    have h1 : ∑ w ∈ S.erase v, Lfun (dist w v / 2) = ∑ w ∈ N, Lfun (dist w v / 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hw'
      have : ¬ dist w v / 2 ≤ 1.26 := fun h => hw' (Finset.mem_filter.2 ⟨hw, h⟩)
      push Not at this
      exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have h2 : ∀ i, Lfun (dist (e i : V3) v / 2) = 1 - lift p i / 0.26 := by
      intro i
      have := (hmem _ (e i).2).2.2
      rw [Lfun, max_eq_left (div_nonneg (by linarith) (by norm_num)), lift, hnorm]
      ring
    rw [h1, ← Finset.sum_coe_sort, ← e.sum_comp, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_sub_distrib, U, Finset.sum_div]
    simp
  rw [deficit, hsum]
  linarith

theorem Astar_lt_two_pi_div_five : Astar < 2 * Real.pi / 5 := by
  have hs : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hπ := Real.pi_pos
  rw [Astar, ← Real.arccos_cos (x := 2 * Real.pi / 5) (by positivity) (by linarith)]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc (by norm_num)

theorem lt_Astar : 7 * Real.pi / 18 < Astar := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hs : 1 / 3 < Real.cos (7 * Real.pi / 18) := by
    rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
    have h := Real.sin_gt_sub_cube (x := Real.pi / 9) (by positivity)
    have h3 : (Real.pi / 9) ^ 3 ≤ (0.35 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    norm_num at h3 ⊢
    linarith
  rw [Astar, ← Real.arccos_cos (x := 7 * Real.pi / 18) (by positivity) (by linarith)]
  exact Real.arccos_lt_arccos (by norm_num) hs (Real.cos_le_one _)

theorem k₂_pos : 0 < k₂ := by
  have h1 := Astar_lt_two_pi_div_five
  have h2 := lt_Astar
  have hπ := Real.pi_pos
  unfold Astar at h1 h2
  unfold k₂
  apply div_pos <;> apply mul_pos <;> first | positivity | linarith

theorem finiteUnion_of (hN : NeighborBound) (hV : VolumeDeficit) : FiniteUnion := by
  intro S hS
  have h := hV S hS
  have : 0 ≤ Real.pi * k₂ * ∑ v ∈ S, deficit S v :=
    mul_nonneg (mul_pos Real.pi_pos k₂_pos).le
      (Finset.sum_nonneg fun v hv => deficit_nonneg hN S hS v hv)
  linarith

/-- Everything below the final theorem, from the leaf contracts of `Statements.lean`. -/
theorem finiteUnion_of_contracts (h15 : HarmonicBound) (h14 : FourteenBound) (hc : CoverStep)
    (hh : HullTriExists) (h3 : ExcessGeThreeImpossible) (h2 : ExcessGeTwo)
    (he : ExcessTwoImpossible) (hV : VolumeDeficit) : FiniteUnion :=
  finiteUnion_of (neighborBound h15 h14 (thirteenBound h14 hc hh h3 h2 he)) hV

end KeplerHand
