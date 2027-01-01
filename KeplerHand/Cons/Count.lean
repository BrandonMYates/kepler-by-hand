module

public import KeplerHand.Conclusion
public import KeplerHand.Density

/-! Section 24.7 ("Packings of maximal density"): counting centers in balls, for any packing.
`cnt V x R` is the number of centers of `V` in `B_R(x)`, `occ V x R` the volume of the part of `B_R(x)`
occupied by the unit balls.
* `cnt_shell`: the shell `B_{R+a} \ B_R` contains `O(R²)` centers, "because the unit balls are disjoint".
* `occ_cnt`: `occ = (4π/3) cnt + O(R²)`, with an absolute constant.
* `cnt_le`: `B_s` contains at most `(s+1)³` centers. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
namespace KeplerHand.Cons

theorem fin_ball {V : Set V3} (hV : Separated V) (x : V3) (R : ℝ) : (V ∩ ball x R).Finite := by
  refine (Density.finite_inter hV (R + dist x 0)).subset fun v hv => ⟨hv.1, ?_⟩
  have := dist_triangle v x 0
  have := mem_ball.1 hv.2
  rw [mem_ball]; linarith

/-- number of centers in `B_R(x)` -/
noncomputable def cnt (V : Set V3) (x : V3) (R : ℝ) : ℝ := (V ∩ ball x R).ncard
/-- occupied volume in `B_R(x)` -/
noncomputable def occ (V : Set V3) (x : V3) (R : ℝ) : ℝ :=
  (volume ((⋃ v ∈ V, ball v 1) ∩ ball x R)).toReal

/-- disjoint unit balls about finitely many centers -/
theorem vol_union {S : Finset V3} (hS : Separated (S : Set V3)) :
    (volume (⋃ v ∈ S, ball v 1)).toReal = S.card * (4 * Real.pi / 3) := by
  rw [measure_biUnion_finset (fun a ha b hb hab =>
      (Metric.ball_disjoint_ball (by have := hS ha hb hab; linarith))) fun _ _ => measurableSet_ball,
    ENNReal.toReal_sum fun v _ => (measure_ball_lt_top (x := v)).ne,
    Finset.sum_congr rfl fun v _ => Density.vol_ball v zero_le_one]
  simp

theorem occ_ne_top (V : Set V3) (x : V3) (R : ℝ) : volume ((⋃ v ∈ V, ball v 1) ∩ ball x R) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne

theorem occ_le (V : Set V3) (hV : Separated V) (x : V3) (R : ℝ) :
    occ V x R ≤ cnt V x (R + 1) * (4 * Real.pi / 3) := by
  have hf := fin_ball hV x (R + 1)
  have hs : Separated (hf.toFinset : Set V3) := hV.mono (by simp)
  rw [cnt, Set.ncard_eq_toFinset_card _ hf, ← vol_union hs]
  refine ENNReal.toReal_mono ?_ (measure_mono ?_)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun v _ => measure_ball_lt_top).ne
  · rintro y ⟨hy, hyR⟩
    obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.1 hy
    refine Set.mem_iUnion₂.2 ⟨v, hf.mem_toFinset.2 ⟨hv, ?_⟩, hvy⟩
    have := dist_triangle v y x
    rw [mem_ball] at *; rw [dist_comm] at hvy; linarith

theorem le_occ (V : Set V3) (hV : Separated V) (x : V3) (R : ℝ) :
    cnt V x (R - 1) * (4 * Real.pi / 3) ≤ occ V x R := by
  have hf := fin_ball hV x (R - 1)
  have hs : Separated (hf.toFinset : Set V3) := hV.mono (by simp)
  rw [cnt, Set.ncard_eq_toFinset_card _ hf, ← vol_union hs]
  refine ENNReal.toReal_mono (occ_ne_top V x R) (measure_mono ?_)
  refine Set.iUnion₂_subset fun v hv => ?_
  have hv := hf.mem_toFinset.1 hv
  refine Set.subset_inter (Set.subset_biUnion_of_mem (u := fun v => ball v 1) hv.1) ?_
  exact ball_subset_ball' (by have := mem_ball.1 hv.2; linarith)

theorem cnt_mono {V : Set V3} (hV : Separated V) (x : V3) {R R' : ℝ} (h : R ≤ R') :
    cnt V x R ≤ cnt V x R' := by
  unfold cnt
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ (ball_subset_ball h)) (fin_ball hV x R')

theorem cnt_nonneg (V : Set V3) (x : V3) (R : ℝ) : 0 ≤ cnt V x R := Nat.cast_nonneg _

/-- the unit balls about the centers in a shell are disjoint and lie in a slightly larger shell -/
theorem cnt_shell {V : Set V3} (hV : Separated V) (x : V3) {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    cnt V x (R + a) - cnt V x R ≤ (R + a + 1) ^ 3 - (R - 1) ^ 3 := by
  have hf := fin_ball hV x (R + a)
  have hfs : ((V ∩ ball x (R + a)) \ (V ∩ ball x R)).Finite := hf.subset Set.sdiff_subset
  have hsub : V ∩ ball x R ⊆ V ∩ ball x (R + a) :=
    Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have h1 : cnt V x (R + a) - cnt V x R = hfs.toFinset.card := by
    unfold cnt
    rw [← Set.ncard_eq_toFinset_card _ hfs, ← Set.ncard_sdiff_add_ncard_of_subset hsub hf]
    push_cast; ring
  have hs : Separated (hfs.toFinset : Set V3) := hV.mono (by
    intro v hv; rw [hfs.coe_toFinset] at hv; exact hv.1.1)
  have h2 := vol_union hs
  have hd : Disjoint (⋃ v ∈ hfs.toFinset, ball v 1) (ball x (R - 1)) := by
    rw [Set.disjoint_iUnion₂_left]
    intro v hv
    have hv := hfs.mem_toFinset.1 hv
    refine Metric.ball_disjoint_ball ?_
    have : R ≤ dist v x := by
      by_contra hcon; exact hv.2 ⟨hv.1.1, mem_ball.2 (not_le.1 hcon)⟩
    linarith
  have h3 : (volume (⋃ v ∈ hfs.toFinset, ball v 1)).toReal + (volume (ball x (R - 1))).toReal ≤
      (volume (ball x (R + a + 1))).toReal := by
    have ht : volume (⋃ v ∈ hfs.toFinset, ball v 1) ≠ ⊤ :=
      (measure_biUnion_lt_top (Finset.finite_toSet _) fun v _ => measure_ball_lt_top).ne
    rw [← ENNReal.toReal_add ht measure_ball_lt_top.ne, ← measure_union hd measurableSet_ball]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Set.union_subset ?_ ?_))
    · refine Set.iUnion₂_subset fun v hv => ball_subset_ball' ?_
      have := mem_ball.1 (hfs.mem_toFinset.1 hv).1.2; linarith
    · exact ball_subset_ball (by linarith)
  rw [h2, Density.vol_ball x (by linarith), Density.vol_ball x (by linarith)] at h3
  rw [h1]
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  linarith

/-- at most `(s+1)³` centers in a ball of radius `s` -/
theorem cnt_le {V : Set V3} (hV : Separated V) (x : V3) {s : ℝ} (hs : 0 ≤ s) :
    cnt V x s ≤ (s + 1) ^ 3 := by
  have h := le_occ V hV x (s + 1)
  rw [add_sub_cancel_right] at h
  have h2 : occ V x (s + 1) ≤ 4 * Real.pi / 3 * (s + 1) ^ 3 := by
    rw [← Density.vol_ball x (by linarith)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  linarith

/-- the occupied volume is `4π/3` times the number of centers, up to `O(R²)` -/
theorem occ_cnt {V : Set V3} (hV : Separated V) (x : V3) {R : ℝ} (hR : 2 ≤ R) :
    |occ V x R - 4 * Real.pi / 3 * cnt V x R| ≤ 4 * Real.pi / 3 * (27 * R ^ 2) := by
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  have h1 := occ_le V hV x R
  have h2 := le_occ V hV x R
  have h3 := cnt_shell hV x (R := R) (a := 1) (by linarith) zero_le_one
  have h4 := cnt_shell hV x (R := R - 1) (a := 1) (by linarith) zero_le_one
  rw [sub_add_cancel] at h4
  have h5 : cnt V x (R + 1) - cnt V x R ≤ 27 * R ^ 2 := h3.trans (by nlinarith)
  have h6 : cnt V x R - cnt V x (R - 1) ≤ 27 * R ^ 2 := h4.trans (by nlinarith)
  rw [abs_le]
  have := mul_le_mul_of_nonneg_left h5 hp.le
  have := mul_le_mul_of_nonneg_left h6 hp.le
  constructor <;> linarith

end KeplerHand.Cons
