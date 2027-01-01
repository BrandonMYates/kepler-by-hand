module

public import KeplerHand.Cons.CompactEq

/-! Section 24.6, **Lemma 24.2** (`lem:compact`), from Theorem B with its equality case, Theorem
24.2 and the elementary facts on Barlow packings.

* `compact1 : Compact1`: every sequence of packings containing the origin has a subsequence
  converging to a packing. No hypothesis.
* `compact2 : TheoremB → BarlowTheorem → Compact2`: if the deficits tend to `0` uniformly on every
  `B_L`, the limit is a Barlow packing.
* `compact3 : TheoremB → BarlowTheorem → BarlowFacts → Compact3`: a limit of Barlow packings
  containing the origin is a Barlow packing.

Also, for the parts that build on this:
* `converges_iff`: `Converges` with `ε`; `abs_infDist_le_dL`, `dL_le`, `dL_nonneg`, `dL_triangle`,
  `dL_comm`, `dL_mono`;
* `Converges.comp`, `Converges.unique`, `Converges.separated`, `Converges.exists_approx`,
  `Converges.mem_of_tendsto`, `Converges.tendsto_defi`;
* `defi_nonneg`, `touching_of_defi`, `defi_of_touching`;
* `infDist_shift`, `Converges.shift`: bounded translations.  -/

@[expose] public section

open Filter Topology Metric
namespace KeplerHand.Cons

/-! ### The number `d_L` -/

theorem dL_bdd (L : ℝ) (V W : Set V3) : BddAbove (Set.range fun z : closedBall (0 : V3) L =>
    |infDist (z : V3) V - infDist (z : V3) W|) := by
  have h : ContinuousOn (fun z : V3 => |infDist z V - infDist z W|) (closedBall 0 L) :=
    ((continuous_infDist_pt V).sub (continuous_infDist_pt W)).abs.continuousOn
  have := ((isCompact_closedBall (0 : V3) L).image_of_continuousOn h).bddAbove
  rwa [Set.image_eq_range] at this

theorem abs_infDist_le_dL {L : ℝ} (V W : Set V3) {z : V3} (hz : ‖z‖ ≤ L) :
    |infDist z V - infDist z W| ≤ dL L V W :=
  le_ciSup (dL_bdd L V W) ⟨z, by simpa using hz⟩

theorem dL_nonneg (L : ℝ) (V W : Set V3) : 0 ≤ dL L V W := Real.iSup_nonneg fun _ => abs_nonneg _

theorem dL_le {L ε : ℝ} (hε : 0 ≤ ε) {V W : Set V3}
    (h : ∀ z : V3, ‖z‖ ≤ L → |infDist z V - infDist z W| ≤ ε) : dL L V W ≤ ε :=
  Real.iSup_le (fun z => h z (mem_closedBall_zero_iff.1 z.2)) hε

theorem dL_comm (L : ℝ) (V W : Set V3) : dL L V W = dL L W V := by
  simp only [dL, abs_sub_comm]

theorem dL_triangle (L : ℝ) (V W X : Set V3) : dL L V X ≤ dL L V W + dL L W X :=
  dL_le (add_nonneg (dL_nonneg _ _ _) (dL_nonneg _ _ _)) fun _ hz =>
    (abs_sub_le _ _ _).trans (add_le_add (abs_infDist_le_dL _ _ hz) (abs_infDist_le_dL _ _ hz))

theorem dL_mono {L M : ℝ} (h : L ≤ M) (V W : Set V3) : dL L V W ≤ dL M V W :=
  dL_le (dL_nonneg _ _ _) fun _ hz => abs_infDist_le_dL _ _ (hz.trans h)

/-! ### Convergence -/

theorem conv_iff {Vs : ℕ → Set V3} {V : Set V3} : Converges Vs V ↔ Compact.Conv Vs V := by
  constructor
  · intro h L ε hε
    filter_upwards [(h (max L 1) (lt_max_of_lt_right one_pos)).eventually_lt_const hε]
      with j hj z hz
    exact (abs_infDist_le_dL _ _ (hz.trans (le_max_left _ _))).trans hj.le
  · intro h L _
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h L (ε / 2) (half_pos hε)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dL_nonneg _ _ _)]
    exact lt_of_le_of_lt (dL_le (half_pos hε).le hj) (half_lt_self hε)

theorem converges_iff {Vs : ℕ → Set V3} {V : Set V3} : Converges Vs V ↔ ∀ L : ℝ, ∀ ε > 0,
    ∀ᶠ j in atTop, ∀ z : V3, ‖z‖ ≤ L → |infDist z (Vs j) - infDist z V| ≤ ε := conv_iff

theorem separated_isClosed {V : Set V3} (h : Separated V) : IsClosed V :=
  Compact.isClosed_of_separated h

namespace Converges
variable {Vs : ℕ → Set V3} {V W : Set V3}

theorem comp (h : Converges Vs V) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Converges (fun j => Vs (φ j)) V := conv_iff.2 ((conv_iff.1 h).comp hφ)

theorem tendsto_infDist (h : Converges Vs V) {z : ℕ → V3} {x : V3} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => infDist (z j) (Vs j)) atTop (𝓝 (infDist x V)) :=
  (conv_iff.1 h).tendsto_infDist hz

/-- The limit is unique among nonempty closed sets. -/
theorem unique (h : Converges Vs V) (h' : Converges Vs W) (hV : IsClosed V) (hV0 : V.Nonempty)
    (hW : IsClosed W) (hW0 : W.Nonempty) : V = W := by
  ext x
  rw [hV.mem_iff_infDist_zero hV0, hW.mem_iff_infDist_zero hW0,
    tendsto_nhds_unique (h.tendsto_infDist (tendsto_const_nhds (x := x)))
      (h'.tendsto_infDist tendsto_const_nhds)]

theorem separated (h : Converges Vs V) (hV : ∀ j, Separated (Vs j))
    (hne : ∀ j, (Vs j).Nonempty) : Separated V := (conv_iff.1 h).separated hV hne

theorem exists_approx (h : Converges Vs V) (hV : ∀ j, Separated (Vs j))
    (hne : ∀ j, (Vs j).Nonempty) {v : V3} (hv : v ∈ V) :
    ∃ u : ℕ → V3, (∀ j, u j ∈ Vs j) ∧ Tendsto u atTop (𝓝 v) :=
  (conv_iff.1 h).exists_approx (fun j => separated_isClosed (hV j)) hne hv

theorem mem_of_tendsto (h : Converges Vs V) (hc : IsClosed V) (hne : V.Nonempty) {u : ℕ → V3}
    (hu : ∀ j, u j ∈ Vs j) {v : V3} (hv : Tendsto u atTop (𝓝 v)) : v ∈ V :=
  (conv_iff.1 h).mem_of_tendsto hc hne hu hv

/-- `D_v = lim D_{v_j}` for `v_j → v`. -/
theorem tendsto_defi (h : Converges Vs V) (hV : ∀ j, Separated (Vs j)) {v : V3} (hv : v ∈ V)
    {u : ℕ → V3} (hu : ∀ j, u j ∈ Vs j) (huv : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => defi (Vs j) (u j)) atTop (𝓝 (defi V v)) :=
  tendsto_const_nhds.sub ((conv_iff.1 h).tendsto_nbrSum hV hv hu huv)

end Converges

/-! ### Translations -/

theorem infDist_shift (V : Set V3) (y z : V3) : infDist z (shift V y) = infDist (z + y) V := by
  have h : shift V y = (IsometryEquiv.addRight y) ⁻¹' V := rfl
  rw [h, ← IsometryEquiv.image_symm]
  have := infDist_image (IsometryEquiv.addRight y).symm.isometry (x := z + y) (t := V)
  rw [← this]
  congr 1
  simp

theorem separated_shift {V : Set V3} (h : Separated V) (y : V3) : Separated (shift V y) := by
  intro a ha b hb hab
  have : 2 ≤ dist (a + y) (b + y) := h ha hb fun h' => hab (add_right_cancel h')
  rwa [dist_add_right] at this

/-- Convergence is preserved by convergent translations. -/
theorem Converges.shift {Vs : ℕ → Set V3} {V : Set V3} (h : Converges Vs V) {y : ℕ → V3} {x : V3}
    (hy : Tendsto y atTop (𝓝 x)) : Converges (fun j => shift (Vs j) (y j)) (shift V x) := by
  rw [converges_iff] at h ⊢
  intro L ε hε
  filter_upwards [h (L + (‖x‖ + 1)) (ε / 2) (half_pos hε),
    hy.norm.eventually_lt_const (show ‖x‖ < ‖x‖ + 1 by linarith),
    (tendsto_iff_dist_tendsto_zero.1 hy).eventually_lt_const (half_pos hε)] with j h1 h2 h3 z hz
  rw [infDist_shift, infDist_shift]
  have h4 := h1 (z + y j) ((norm_add_le _ _).trans (by linarith))
  have h5 : |infDist (z + y j) V - infDist (z + x) V| ≤ dist (z + y j) (z + x) := by
    simpa [Real.dist_eq] using (lipschitz_infDist_pt V).dist_le_mul (z + y j) (z + x)
  rw [dist_add_left] at h5
  have := abs_sub_le (infDist (z + y j) (Vs j)) (infDist (z + y j) V) (infDist (z + x) V)
  linarith

/-! ### Deficits -/

theorem defi_eq (V : Set V3) (v : V3) : defi V v = 12 - Compact.nbrSum V v := rfl

theorem defi_nonneg (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V) :
    0 ≤ defi V v := sub_nonneg.2 (Compact.nbrSum_le hB hV hv)

/-- The equality case of Theorem B: a ball without deficit touches twelve others. -/
theorem touching_of_defi (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V)
    (h : defi V v = 0) : (touching V v).ncard = 12 :=
  Compact.touching_of_nbrSum hB hV hv (sub_eq_zero.1 h).symm

/-- A ball touching twelve others has no deficit. -/
theorem defi_of_touching (hB : TheoremB) {V : Set V3} (hV : Separated V) {v : V3} (hv : v ∈ V)
    (h : (touching V v).ncard = 12) : defi V v = 0 := by
  rw [defi_eq, Compact.nbrSum_of_touching hB hV hv h, sub_self]

/-! ### Lemma 24.2 -/

/-- **Lemma 24.2**, first sentence. -/
theorem compact1 : Compact1 := by
  intro Vs h
  obtain ⟨V, φ, hφ, hV, h0, hc⟩ :=
    Compact.exists_subseq_conv Vs (fun j => (h j).1) fun j => (h j).2
  exact ⟨φ, hφ, V, hV, h0, conv_iff.2 hc⟩

/-- **Lemma 24.2**, second sentence. -/
theorem compact2 (hB : TheoremB) (hT : BarlowTheorem) : Compact2 := by
  intro Vs V h hne _ hc hD
  have hs := fun j => (h j).1
  have h0 : ∀ j, (Vs j).Nonempty := fun j => ⟨0, (h j).2⟩
  refine hT V hne (hc.separated hs h0) ((conv_iff.1 hc).touching_ncard hB hs h0 ?_)
  intro L ε hε
  filter_upwards [hD (max L 0 + 1) (by positivity) ε hε] with j hj v hv hvL
  refine (hj v ⟨hv, ?_⟩).le
  rw [mem_ball_zero_iff]
  linarith [le_max_left L 0]

/-- **Lemma 24.2**, third sentence. -/
theorem compact3 (hB : TheoremB) (hT : BarlowTheorem) (hF : BarlowFacts) : Compact3 := by
  intro Vs V h hne hcl hc
  refine compact2 hB hT Vs V (fun j => ⟨(hF _ (h j).1).1, (h j).2⟩) hne hcl hc ?_
  intro L _ ε hε
  refine Eventually.of_forall fun j v hv => ?_
  have hj := hF _ (h j).1
  rw [defi_of_touching hB hj.1 hv.1 (hj.2.1 v hv.1), abs_zero]
  exact hε

/-- The third sentence without the origin: a limit of Barlow packings is a Barlow packing. This is
"after bounded translations" in the proof of Corollary 24.3. -/
theorem barlow_of_converges (hB : TheoremB) (hT : BarlowTheorem) (hF : BarlowFacts)
    {Vs : ℕ → Set V3} {V : Set V3} (h : ∀ j, IsBarlow (Vs j)) (hne : V.Nonempty)
    (hc : Converges Vs V) : IsBarlow V := by
  have hs := fun j => (hF _ (h j)).1
  have h0 : ∀ j, (Vs j).Nonempty := fun j => (hF _ (h j)).2.2 0 |>.imp fun _ hv => hv.1
  refine hT V hne (hc.separated hs h0) ((conv_iff.1 hc).touching_ncard hB hs h0 ?_)
  intro L ε hε
  refine Eventually.of_forall fun j v hv _ => ?_
  have := defi_of_touching hB (hs j) hv ((hF _ (h j)).2.1 v hv)
  rw [defi_eq] at this
  rw [this, abs_zero]
  exact hε.le

end KeplerHand.Cons
