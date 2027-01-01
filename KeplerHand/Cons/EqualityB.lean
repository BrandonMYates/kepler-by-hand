module

public import KeplerHand.Cons.EqualityA

/-! Theorem 24.3 (b): in balls where the density tends to `π/√18`, all but `o(R³)` of the centers look
like a Barlow packing.
* `exists_threshold`: "there are `s, η > 0`, depending only on `L` and `ε`, such that ...", by compactness.
* `bad_le`: "each deficit enters the sums over the balls `B_s(v)` of at most `(s+1)³` centers", and the shell.
* `equalityB`, `corollaryF`. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
open scoped BigOperators
namespace KeplerHand.Cons.Equal

/-! ### The distance `d_L` -/

theorem dL_bdd (V W : Set V3) (L : ℝ) :
    BddAbove (Set.range fun z : closedBall (0 : V3) L => |infDist (z : V3) V - infDist (z : V3) W|) := by
  refine ⟨(infDist 0 V + L) + (infDist 0 W + L), ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz := mem_closedBall.1 z.2
  have h1 := infDist_le_infDist_add_dist (s := V) (x := (z : V3)) (y := 0)
  have h2 := infDist_le_infDist_add_dist (s := W) (x := (z : V3)) (y := 0)
  have h3 := infDist_nonneg (s := V) (x := (z : V3))
  have h4 := infDist_nonneg (s := W) (x := (z : V3))
  have h5 := infDist_nonneg (s := V) (x := (0 : V3))
  have h6 := infDist_nonneg (s := W) (x := (0 : V3))
  have h7 := dist_nonneg (x := (z : V3)) (y := 0)
  change |_| ≤ _
  rw [abs_le]; constructor <;> linarith

theorem le_dL (V W : Set V3) {L : ℝ} {z : V3} (hz : ‖z‖ ≤ L) :
    |infDist z V - infDist z W| ≤ dL L V W :=
  le_ciSup (dL_bdd V W L) ⟨z, mem_closedBall_zero_iff.2 hz⟩

theorem dL_nonneg (L : ℝ) (V W : Set V3) : 0 ≤ dL L V W := Real.iSup_nonneg fun _ => abs_nonneg _

theorem dL_le {V W : Set V3} {L c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : V3, ‖z‖ ≤ L → |infDist z V - infDist z W| ≤ c) : dL L V W ≤ c :=
  Real.iSup_le (fun z => h z (mem_closedBall_zero_iff.1 z.2)) hc

theorem dL_mono {V W : Set V3} {L L' : ℝ} (h : L ≤ L') : dL L V W ≤ dL L' V W :=
  dL_le (dL_nonneg _ _ _) fun _ hz => le_dL V W (hz.trans h)

theorem dL_triangle (V W X : Set V3) (L : ℝ) : dL L V X ≤ dL L V W + dL L W X :=
  dL_le (add_nonneg (dL_nonneg _ _ _) (dL_nonneg _ _ _)) fun z hz => by
    have h := abs_add_le (infDist z V - infDist z W) (infDist z W - infDist z X)
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add (le_dL V W hz) (le_dL W X hz))

theorem sep_closed {V : Set V3} (hV : Separated V) : IsClosed V :=
  Metric.isClosed_of_pairwise_le_dist two_pos hV

/-! ### The threshold -/

theorem defi_le_dsum (hA : TheoremA2) {V : Set V3} (hV : Separated V) {x v : V3} {R : ℝ}
    (hv : v ∈ V ∩ ball x R) : defi V v ≤ dsum V x R := by
  rw [dsum_eq hV]
  exact Finset.single_le_sum (f := defi V)
    (fun w hw => defi_nonneg hA hV ((fin_ball hV x R).mem_toFinset.1 hw).1)
    ((fin_ball hV x R).mem_toFinset.2 hv)

theorem dsum_mono (hA : TheoremA2) {V : Set V3} (hV : Separated V) (x : V3) {R R' : ℝ} (h : R ≤ R') :
    dsum V x R ≤ dsum V x R' := by
  rw [dsum_eq hV, dsum_eq hV]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w hw _ =>
    defi_nonneg hA hV ((fin_ball hV x R').mem_toFinset.1 hw).1
  intro w hw
  have := (fin_ball hV x R).mem_toFinset.1 hw
  exact (fin_ball hV x R').mem_toFinset.2 ⟨this.1, ball_subset_ball h this.2⟩

theorem exists_threshold (hA : TheoremA2) (h1 : Compact1) (h2 : Compact2) {L ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) : ∃ s > 0, ∃ η > 0, ∀ V, Separated V → (0 : V3) ∈ V → dsum V 0 s < η →
      ∃ W, IsBarlow W ∧ dL L V W < ε := by
  by_contra hcon
  push Not at hcon
  have pos : ∀ j : ℕ, (0 : ℝ) < j + 1 := fun j => by positivity
  choose Vs hsep h0 hsum hbad using
    fun j : ℕ => hcon (j + 1) (pos j) (1 / (j + 1)) (one_div_pos.2 (pos j))
  obtain ⟨φ, hφ, V, hV, hV0, hconv⟩ := h1 Vs fun j => ⟨hsep j, h0 j⟩
  have hB : IsBarlow V := by
    refine h2 (fun j => Vs (φ j)) V (fun j => ⟨hsep _, h0 _⟩) ⟨0, hV0⟩ (sep_closed hV) hconv ?_
    intro M _ δ hδ
    have t1 : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have t2 : Tendsto (fun j : ℕ => (φ j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    filter_upwards [t1.eventually_lt_const hδ, t2.eventually_ge_atTop M] with j a1 a2 v hv
    have hv' : v ∈ Vs (φ j) ∩ ball 0 ((φ j : ℝ) + 1) :=
      ⟨hv.1, ball_subset_ball (by linarith) hv.2⟩
    rw [abs_of_nonneg (defi_nonneg hA (hsep _) hv.1)]
    exact ((defi_le_dsum hA (hsep _) hv').trans_lt (hsum _)).trans a1
  obtain ⟨j, hj⟩ := ((hconv L hL).eventually_lt_const hε).exists
  exact absurd hj (not_lt.2 (hbad (φ j) V hB))

/-! ### Counting the bad centers -/

theorem dsum_shift {V : Set V3} (v : V3) (s : ℝ) : dsum (shift V v) 0 s = dsum V v s := by
  unfold dsum
  have : V ∩ ball v s = (fun w => w + v) '' (shift V v ∩ ball 0 s) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, shift, Set.mem_ofPred_eq, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w - v, ⟨by simpa using h1, by rwa [dist_eq_norm] at h2⟩, by simp⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, by simpa [dist_eq_norm] using h2⟩
  rw [this, finsum_mem_image (add_left_injective v).injOn]
  exact finsum_mem_congr rfl fun w _ => defi_shift V v w

/-- the centers `v ∈ B_R(x)` whose sum over `B_s(v)` is at least `η` -/
theorem bad_le (hA : TheoremA2) {V : Set V3} (hV : Separated V) (x : V3) {R s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hR : s + 1 ≤ R) : (({v ∈ V ∩ ball x R | η ≤ dsum V v s}).ncard : ℝ) ≤
      η⁻¹ * (s + 1) ^ 3 * dsum V x R + ((R + 1) ^ 3 - (R - (s + 1)) ^ 3) := by
  classical
  have hF := fin_ball hV x R
  have hF' := fin_ball hV x (R - s)
  set F := hF.toFinset with hFd
  set G := hF'.toFinset.filter fun v => η ≤ dsum V v s with hG
  have hD : ∀ u ∈ F, 0 ≤ defi V u := fun u hu => defi_nonneg hA hV (hF.mem_toFinset.1 hu).1
  -- the inner ball
  have h1 : ∀ v ∈ G, η ≤ ∑ u ∈ F, if dist v u < s then defi V u else 0 := by
    intro v hv
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
    have hv := hF'.mem_toFinset.1 hv
    refine hv'.trans (le_of_eq ?_)
    rw [dsum_eq hV, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hu, hu'⟩
      rw [mem_ball] at hu'
      have := dist_triangle u v x
      have := mem_ball.1 hv.2
      exact ⟨⟨hu, mem_ball.2 (by linarith)⟩, by rwa [dist_comm]⟩
    · rintro ⟨hu, hu'⟩
      exact ⟨hu.1, by rwa [mem_ball, dist_comm]⟩
  have h2 : (G.card : ℝ) * η ≤ (s + 1) ^ 3 * dsum V x R := by
    calc (G.card : ℝ) * η = ∑ v ∈ G, η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ G, ∑ u ∈ F, (if dist v u < s then defi V u else 0) := Finset.sum_le_sum h1
      _ = ∑ u ∈ F, ∑ v ∈ G, (if dist v u < s then defi V u else 0) := Finset.sum_comm
      _ ≤ ∑ u ∈ F, (s + 1) ^ 3 * defi V u := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hD u hu)
          refine le_trans ?_ (cnt_le hV u hs.le)
          unfold cnt
          rw [Set.ncard_eq_toFinset_card _ (fin_ball hV u s)]
          refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
          obtain ⟨hv, hvu⟩ := Finset.mem_filter.1 hv
          have := hF'.mem_toFinset.1 (Finset.mem_filter.1 hv).1
          exact (Set.Finite.mem_toFinset _).2 ⟨this.1, hvu⟩
      _ = _ := by rw [← Finset.mul_sum, dsum_eq hV]
  have h3 : (G.card : ℝ) ≤ η⁻¹ * (s + 1) ^ 3 * dsum V x R := by
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hη]; exact h2
  -- the shell
  have h4 := cnt_shell hV x (R := R - s) (a := s) (by linarith) hs.le
  rw [sub_add_cancel] at h4
  have h5 : (({v ∈ V ∩ ball x R | η ≤ dsum V v s}).ncard : ℝ) ≤
      G.card + (cnt V x R - cnt V x (R - s)) := by
    have hsub : V ∩ ball x (R - s) ⊆ V ∩ ball x R :=
      Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))
    have hc : cnt V x R - cnt V x (R - s) = ((V ∩ ball x R) \ (V ∩ ball x (R - s))).ncard := by
      unfold cnt
      rw [← Set.ncard_sdiff_add_ncard_of_subset hsub hF]; push_cast; ring
    rw [hc, ← Set.ncard_coe_finset G]
    have : {v ∈ V ∩ ball x R | η ≤ dsum V v s} ⊆
        (G : Set V3) ∪ ((V ∩ ball x R) \ (V ∩ ball x (R - s))) := by
      intro v hv
      by_cases hvs : v ∈ V ∩ ball x (R - s)
      · exact .inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hF'.mem_toFinset.2 hvs, hv.2⟩))
      · exact .inr ⟨hv.1, hvs⟩
    exact_mod_cast (Set.ncard_le_ncard this ((Finset.finite_toSet G).union
      (hF.subset Set.sdiff_subset))).trans (Set.ncard_union_le _ _)
  have h6 : R - s - 1 = R - (s + 1) := by ring
  rw [h6] at h4
  linarith

/-! ### Part (b) -/

theorem dsum_tendsto (hA : TheoremA2) {V : ℕ → Set V3} {x : ℕ → V3} {R : ℕ → ℝ}
    (hV : ∀ j, Separated (V j)) (hR : Tendsto R atTop atTop)
    (hf : Tendsto (fun j => frac (V j) (x j) (R j)) atTop (𝓝 (Real.pi / Real.sqrt 18))) :
    Tendsto (fun j => dsum (V j) (x j) (R j) / R j ^ 3) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := frac_defi hA
  have h1 : Tendsto (fun j => (Real.pi / Real.sqrt 18 + K / R j - frac (V j) (x j) (R j)) / cD) atTop
      (𝓝 ((Real.pi / Real.sqrt 18 + 0 - Real.pi / Real.sqrt 18) / cD)) :=
    ((tendsto_const_nhds.add (hR.const_div_atTop K)).sub hf).div_const cD
  rw [add_zero, sub_self, zero_div] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hR.eventually_ge_atTop 0] with j hj
    exact div_nonneg (dsum_nonneg hA (hV j) _ _) (by positivity)
  · filter_upwards [hR.eventually_ge_atTop 2] with j hj
    rw [le_div_iff₀ cD_pos]
    have := hK _ (hV j) (x j) _ hj
    linarith

/-- **Theorem 24.3 (b)** -/
theorem equalityB (hA : TheoremA2) (h1 : Compact1) (h2 : Compact2) : EqualityB := by
  intro V x R hV hR hf L hL ε hε
  obtain ⟨s, hs, η, hη, hW⟩ := exists_threshold hA h1 h2 hL hε
  have t1 := (dsum_tendsto hA hV hR hf).const_mul (η⁻¹ * (s + 1) ^ 3)
  have t2 := ((Density.tendsto_ratio 1 1).comp hR).sub ((Density.tendsto_ratio 1 (-(s + 1))).comp hR)
  have t3 := t1.add t2
  rw [mul_zero, sub_self, add_zero] at t3
  refine squeeze_zero' ?_ ?_ t3
  · filter_upwards [hR.eventually_ge_atTop 0] with j hj
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [hR.eventually_ge_atTop (s + 1)] with j hj
    have hj0 : 0 < R j := by linarith
    have h3 := bad_le hA (hV j) (x j) hs hη hj
    have h4 : (({v ∈ V j ∩ ball (x j) (R j) |
        ¬ ∃ W, IsBarlow W ∧ dL L (shift (V j) v) W < ε}).ncard : ℝ) ≤
        ({v ∈ V j ∩ ball (x j) (R j) | η ≤ dsum (V j) v s}).ncard := by
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun v hv => ⟨hv.1, ?_⟩)
        ((fin_ball (hV j) (x j) (R j)).subset fun v hv => hv.1))
      by_contra hlt
      refine hv.2 (hW (shift (V j) v) (shift_sep (hV j) v) ?_ ?_)
      · change 0 + v ∈ V j; rw [zero_add]; exact hv.1.1
      · rw [dsum_shift]; exact not_le.1 hlt
    refine (div_le_div_of_nonneg_right (h4.trans h3) (by positivity)).trans (le_of_eq ?_)
    simp only [Function.comp_apply, one_mul]
    rw [← sub_eq_add_neg, div_pow, div_pow]
    field_simp

/-- the number of centers divided by `R³` differs from the occupied fraction by `O(1/R)` -/
theorem frac_cnt {V : Set V3} (hV : Separated V) (x : V3) {R : ℝ} (hR : 2 ≤ R) :
    |frac V x R - cnt V x R / R ^ 3| ≤ 27 / R := by
  have hR0 : 0 < R := by linarith
  have hp : 0 < 4 * Real.pi / 3 := by positivity
  have h := occ_cnt hV x hR
  have e : frac V x R - cnt V x R / R ^ 3 =
      (occ V x R - 4 * Real.pi / 3 * cnt V x R) / (4 * Real.pi / 3 * R ^ 3) := by
    rw [frac_eq V x hR0]; field_simp
  rw [e, abs_div, abs_of_pos (show 0 < 4 * Real.pi / 3 * R ^ 3 by positivity), div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Corollary F** -/
theorem corollaryF (hEA : EqualityA) (hEB : EqualityB) : CorollaryF := by
  refine ⟨hEA, fun V x R hV hR hf L hL ε hε => ?_⟩
  have h1 := hEB V x R hV hR hf L hL ε hε
  have h2 : Tendsto (fun j => cnt (V j) (x j) (R j) / R j ^ 3) atTop (𝓝 (Real.pi / Real.sqrt 18)) := by
    have h3 : Tendsto (fun j => frac (V j) (x j) (R j) - cnt (V j) (x j) (R j) / R j ^ 3) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hR.const_div_atTop 27)
      filter_upwards [hR.eventually_ge_atTop 2] with j hj
      exact frac_cnt (hV j) (x j) hj
    simpa using hf.sub h3
  have h4 := h1.div h2 const_pos.ne'
  rw [zero_div] at h4
  refine h4.congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0] with j hj
  exact div_div_div_cancel_right₀ (pow_pos hj 3).ne' _ _

end KeplerHand.Cons.Equal
