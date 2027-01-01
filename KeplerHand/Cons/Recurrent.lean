/-
Corollary 24.3: "A packing of balls in `ℝ³` is weakly recurrent among packings of maximal density if and only if it
is a Barlow packing."

`recurrentTheorem` proves the contract `RecurrentTheorem` from Theorem 24.3 (c) (`EqualityC`), the last sentence of
Lemma 24.2 (`Compact3`) and the bound for the moving upper density (`MovingLe`), by the proof of the text.
Both readings of "density `π/√18`" are covered, the limit and the upper limit.
-/
module

public import KeplerHand.Cons.BarlowFacts

@[expose] public section

open Real MeasureTheory Metric Filter Topology

namespace KeplerHand.Cons

noncomputable section

theorem rec_frac_nonneg (V : Set V3) (x : V3) (R : ℝ) : 0 ≤ frac V x R := by
  unfold frac fracR; positivity

theorem rec_frac_le_one (V : Set V3) (x : V3) (R : ℝ) : frac V x R ≤ 1 :=
  div_le_one_of_le₀ (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right))
    ENNReal.toReal_nonneg

/-- The upper density is at most the moving upper density. -/
theorem upper_le_moving (V : Set V3) : upperDensity V ≤ movingUpperDensity V := by
  have bdd : ∀ R, BddAbove (Set.range fun x => frac V x R) := fun R =>
    ⟨1, by rintro _ ⟨x, rfl⟩; exact rec_frac_le_one V x R⟩
  refine limsup_le_limsup (Eventually.of_forall fun R => le_ciSup (bdd R) 0) ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun R => rec_frac_nonneg V 0 R
  · exact isBoundedUnder_of ⟨1, fun R => ciSup_le fun x => rec_frac_le_one V x R⟩

/-- "Let `V` be uniformly recurrent of density `π/√18`. By Theorem 24.3 (c) it has a limit `W` that is a Barlow
packing. Then `V` is a limit of `W`." Hence `V` is a Barlow packing. -/
theorem barlow_of_uniformly (hc : EqualityC) (h3 : Compact3) (hm : MovingLe) {V : Set V3} (hV : Separated V)
    (hu : UniformlyRecurrent V) (hd : upperDensity V = π / √18) : IsBarlow V := by
  have h1 : movingUpperDensity V = π / √18 := le_antisymm (hm V hV) (hd ▸ upper_le_moving V)
  obtain ⟨W, hW, hB⟩ := (hc V hV).1 h1
  obtain ⟨-, nV, cV, y, hy⟩ := hu W hW
  exact barlow_of_conv h3 _ (fun j => barlow_shift hB (y j)) nV cV (converges_iff_conv.1 hy)

/-- A periodic Barlow packing is uniformly recurrent: "The limits of a periodic packing are its translates". -/
theorem uniformly_of_periodic {V : Set V3} (cV : IsClosed V) (hp : IsPeriodic V) : UniformlyRecurrent V := by
  rintro W ⟨nV, nW, cW, y, hy⟩
  obtain ⟨u, hu, hp⟩ := hp
  obtain ⟨z, hz⟩ := recurrent_of_periodic nV cV nW cW hu hp ⟨y, converges_iff_conv.1 hy⟩
  exact ⟨nW, nV, cV, z, converges_iff_conv.2 hz⟩

/-- "So `W_j` is periodic." -/
theorem per_periodic (F : Frame) {j : ℕ} (hj : 0 < j) : IsPeriodic (F.per j hj).centers := by
  refine ⟨![F.a, F.b, F.perVec j], F.per_indep hj, fun i x => ?_⟩
  fin_cases i
  · exact (F.per j hj).per_a x
  · exact (F.per j hj).per_b x
  · exact F.per_c hj x

/-- **Corollary 24.3** -/
theorem recurrentTheorem (hc : EqualityC) (h3 : Compact3) (hm : MovingLe) : RecurrentTheorem := by
  intro V _
  have fwd : WeaklyRecurrentUpper V → IsBarlow V := by
    rintro ⟨nV, cV, Vs, hconv, h⟩
    exact barlow_of_conv h3 Vs (fun j => barlow_of_uniformly hc h3 hm (h j).2.1 (h j).2.2.1 (h j).2.2.2) nV cV
      (converges_iff_conv.1 hconv)
  have weaken : WeaklyRecurrent V → WeaklyRecurrentUpper V := by
    rintro ⟨nV, cV, Vs, hconv, h⟩
    exact ⟨nV, cV, Vs, hconv, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, (h j).2.2.2.limsup_eq⟩⟩
  have bwd : IsBarlow V → WeaklyRecurrent V := by
    intro hB
    obtain ⟨F, rfl⟩ := exists_frame hB
    refine ⟨barlow_nonempty hB, rec_closed_of_separated F.separated,
      fun j => (F.per (j + 1) j.succ_pos).centers, converges_iff_conv.2 F.per_conv, fun j => ?_⟩
    have hj := (F.per (j + 1) j.succ_pos).isBarlow
    exact ⟨barlow_nonempty hj, barlow_separated hj,
      uniformly_of_periodic (rec_closed_of_separated (barlow_separated hj)) (per_periodic F j.succ_pos),
      (barlowDensity _ hj).1⟩
  exact ⟨⟨fun h => fwd (weaken h), bwd⟩, ⟨fwd, fun h => weaken (bwd h)⟩⟩

end

end KeplerHand.Cons
