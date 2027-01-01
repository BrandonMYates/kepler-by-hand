module

public import KeplerHand.Statements

/-! Section 24.4, convergence of packings and the proof of Lemma 24.2 (`lem:compact`), first
half: everything that does not mention Barlow packings.

* `Conv V W`: "`V_j` converges to `W`", i.e. `sup_{|z| ≤ L} |dist(z,V_j) - dist(z,W)| → 0` for
  every `L`, written with `ε`.
* `exists_subseq_conv`: every sequence of packings containing the origin has a subsequence
  converging to a packing (containing the origin).
* `Conv.exists_approx`, `Conv.mem_of_tendsto`: every point of the limit is a limit of centers,
  and limits of centers are points of the limit.
* `Conv.tendsto_nbrSum`: the sum in the deficit `D_v` is continuous along `v_j → v`. -/

@[expose] public section

open Filter Topology Metric
namespace KeplerHand.Cons.Compact

/-- `V_j` converges to `W`: uniformly for `|z| ≤ L`, for every `L`. -/
def Conv (V : ℕ → Set V3) (W : Set V3) : Prop :=
  ∀ L : ℝ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ z : V3, ‖z‖ ≤ L → |infDist z (V j) - infDist z W| ≤ ε

/-- A set with distances at least two meets a small ball in one point, so it is closed. -/
theorem isClosed_of_separated {V : Set V3} (h : Separated V) : IsClosed V := by
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨a, ha, hxa⟩ := hx 1 one_pos
  by_cases hax : a = x
  · exact hax ▸ ha
  · obtain ⟨b, hb, hxb⟩ := hx (min 1 (dist x a)) (lt_min one_pos (dist_pos.2 (Ne.symm hax)))
    have hab : a = b := by
      by_contra hne
      have h1 := h ha hb hne
      have h2 := dist_triangle_left a b x
      have h3 := lt_of_lt_of_le hxb (min_le_left _ _)
      linarith
    subst hab
    exact absurd (lt_of_lt_of_le hxb (min_le_right _ _)) (lt_irrefl _)

theorem finite_inter_closedBall {V : Set V3} (h : Separated V) (x : V3) (R : ℝ) :
    (V ∩ closedBall x R).Finite := by
  by_contra hinf
  have hinf : (V ∩ closedBall x R).Infinite := hinf
  obtain ⟨y, -, hy⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall x R)
    Set.inter_subset_right
  rw [accPt_iff_nhds] at hy
  obtain ⟨a, ⟨ha, haV, -⟩, hay⟩ := hy (ball y 1) (ball_mem_nhds y one_pos)
  obtain ⟨b, ⟨hb, hbV, -⟩, -⟩ := hy (ball y (dist a y)) (ball_mem_nhds y (dist_pos.2 hay))
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ (mem_ball.1 hb)
  have h1 := h haV hbV hne
  have h2 := dist_triangle_right a b y
  have h3 := mem_ball.1 ha
  have h4 := mem_ball.1 hb
  linarith

section
variable {V : ℕ → Set V3} {W : Set V3}

theorem Conv.tendsto_infDist (h : Conv V W) {z : ℕ → V3} {x : V3} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => infDist (z j) (V j)) atTop (𝓝 (infDist x W)) := by
  have h0 : Tendsto (fun j => infDist (z j) W) atTop (𝓝 (infDist x W)) :=
    ((continuous_infDist_pt W).tendsto x).comp hz
  rw [Metric.tendsto_atTop'] at h0 ⊢
  intro ε hε
  have h1 := h (‖x‖ + 1) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ j in atTop, ‖z j‖ < ‖x‖ + 1 := hz.norm.eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := h0 (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max N M, fun j hj => ?_⟩
  have h3 := hN j (lt_of_le_of_lt (le_max_left _ _) hj)
  obtain ⟨h4, h5⟩ := hM j (le_trans (le_max_right _ _) hj.le)
  have h6 := h4 (z j) h5.le
  rw [Real.dist_eq] at h3 ⊢
  have := abs_sub_le (infDist (z j) (V j)) (infDist (z j) W) (infDist x W)
  linarith

theorem Conv.comp (h : Conv V W) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Conv (V ∘ φ) W := fun L ε hε => hφ.eventually (h L ε hε)

/-- Every point of the limit is a limit of centers. -/
theorem Conv.exists_approx (h : Conv V W) (hV : ∀ j, IsClosed (V j)) (hne : ∀ j, (V j).Nonempty)
    {v : V3} (hv : v ∈ W) : ∃ u : ℕ → V3, (∀ j, u j ∈ V j) ∧ Tendsto u atTop (𝓝 v) := by
  choose u hu hd using fun j => (hV j).exists_infDist_eq_dist (hne j) v
  refine ⟨u, hu, ?_⟩
  have := h.tendsto_infDist (tendsto_const_nhds (x := v))
  rw [infDist_zero_of_mem hv] at this
  rw [tendsto_iff_dist_tendsto_zero]
  exact this.congr fun j => by rw [hd, dist_comm]

/-- Limits of centers are points of the limit. -/
theorem Conv.mem_of_tendsto (h : Conv V W) (hW : IsClosed W) (hne : W.Nonempty)
    {u : ℕ → V3} (hu : ∀ j, u j ∈ V j) {v : V3} (hv : Tendsto u atTop (𝓝 v)) : v ∈ W := by
  rw [hW.mem_iff_infDist_zero hne]
  refine tendsto_nhds_unique (h.tendsto_infDist hv) ?_
  exact tendsto_const_nhds.congr fun j => (infDist_zero_of_mem (hu j)).symm

/-- Distinct points of the limit are at least `2` apart. -/
theorem Conv.separated (h : Conv V W) (hV : ∀ j, Separated (V j)) (hne : ∀ j, (V j).Nonempty) :
    Separated W := by
  intro x hx y hy hxy
  have hc := fun j => isClosed_of_separated (hV j)
  obtain ⟨a, ha, hax⟩ := h.exists_approx hc hne hx
  obtain ⟨b, hb, hby⟩ := h.exists_approx hc hne hy
  have hd := hax.dist hby
  refine ge_of_tendsto hd ?_
  filter_upwards [hd.eventually_const_lt (dist_pos.2 hxy)] with j hj
  exact hV j (ha j) (hb j) (dist_pos.1 hj)

end

/-- Every sequence of packings `V_j` that contain the origin has a subsequence converging to a
packing `W`. -/
theorem exists_subseq_conv (V : ℕ → Set V3) (hV : ∀ j, Separated (V j)) (h0 : ∀ j, 0 ∈ V j) :
    ∃ (W : Set V3) (φ : ℕ → ℕ), StrictMono φ ∧ Separated W ∧ 0 ∈ W ∧ Conv (V ∘ φ) W := by
  have hc := fun j => isClosed_of_separated (hV j)
  have hne : ∀ j, (V j).Nonempty := fun j => ⟨0, h0 j⟩
  -- the distance functions have Lipschitz constant one and are at most `|z|`
  let S : Set C(V3, ℝ) := {f | LipschitzWith 1 f ∧ ∀ z, f z ∈ Set.Icc 0 ‖z‖}
  have hS : IsCompact S := by
    refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
    · have himg : ContinuousMap.toFun '' S =
          {f : V3 → ℝ | LipschitzWith 1 f} ∩ Set.pi Set.univ fun z => Set.Icc 0 ‖z‖ := by
        ext f
        constructor
        · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, fun z _ => h2 z⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨f, h1.continuous⟩, ⟨h1, fun z => h2 z trivial⟩, rfl⟩
      rw [himg]
      refine (isCompact_univ_pi fun z => isCompact_Icc).inter_left ?_
      have : {f : V3 → ℝ | LipschitzWith 1 f} =
          ⋂ x, ⋂ y, {f : V3 → ℝ | dist (f x) (f y) ≤ dist x y} := by
        ext f
        simp [lipschitzWith_iff_dist_le_mul]
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
    · exact (LipschitzWith.uniformEquicontinuous _ 1 fun f : S => f.2.1).equicontinuous
  let F : ℕ → C(V3, ℝ) := fun j => ⟨fun z => infDist z (V j), continuous_infDist_pt _⟩
  have hF : ∀ j, F j ∈ S := fun j => ⟨lipschitz_infDist_pt _, fun z =>
    ⟨infDist_nonneg, (infDist_le_dist_of_mem (h0 j)).trans (dist_zero_right z).le⟩⟩
  obtain ⟨f, hfS, φ, hφ, hlim⟩ := hS.tendsto_subseq hF
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at hlim
  have hunif : ∀ L : ℝ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ z : V3, ‖z‖ ≤ L →
      |infDist z (V (φ j)) - f z| ≤ ε := by
    intro L ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim _ (isCompact_closedBall 0 L)) ε hε]
      with j hj z hz
    have := hj z (by simpa using hz)
    rw [dist_comm, Real.dist_eq] at this
    exact this.le
  have hpt : ∀ z, Tendsto (fun j => infDist z (V (φ j))) atTop (𝓝 (f z)) := by
    intro z
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif ‖z‖ (ε / 2) (half_pos hε)] with j hj
    rw [Real.dist_eq]
    linarith [hj z le_rfl]
  -- the limit function is the distance to its zero set
  let W : Set V3 := {z | f z = 0}
  have h0W : (0 : V3) ∈ W := by
    have := hfS.2 0
    simp only [norm_zero, Set.mem_Icc] at this
    exact le_antisymm this.2 this.1
  have hdist : ∀ z, infDist z W = f z := by
    intro z
    refine le_antisymm ?_ ?_
    · choose u hu hd using fun j => (hc (φ j)).exists_infDist_eq_dist (hne (φ j)) z
      have hb : ∀ j, u j ∈ closedBall z ‖z‖ := fun j => by
        rw [mem_closedBall, dist_comm, ← hd]
        exact ((hF (φ j)).2 z).2
      obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_closedBall z ‖z‖).tendsto_subseq hb
      have h1 : Tendsto (fun j => dist z (u (ψ j))) atTop (𝓝 (dist z w)) :=
        tendsto_const_nhds.dist hw
      have h2 : Tendsto (fun j => dist z (u (ψ j))) atTop (𝓝 (f z)) :=
        ((hpt z).comp hψ.tendsto_atTop).congr fun j => hd (ψ j)
      have hwW : w ∈ W := by
        have h3 := (hpt w).comp hψ.tendsto_atTop
        refine tendsto_nhds_unique h3 ?_
        refine squeeze_zero (fun j => infDist_nonneg)
          (fun j => infDist_le_dist_of_mem (hu (ψ j))) ?_
        rw [← dist_self w]
        exact tendsto_const_nhds.dist hw
      rw [tendsto_nhds_unique h2 h1]
      exact infDist_le_dist_of_mem hwW
    · refine (le_infDist ⟨0, h0W⟩).2 fun {w} hw => ?_
      have h1 := hfS.1.dist_le_mul z w
      have h2 : f w = 0 := hw
      rw [h2, Real.dist_eq, sub_zero, abs_of_nonneg (hfS.2 z).1] at h1
      simpa using h1
  have hconv : Conv (V ∘ φ) W := by
    intro L ε hε
    filter_upwards [hunif L ε hε] with j hj z hz
    rw [hdist]
    exact hj z hz
  exact ⟨W, φ, hφ, hconv.separated (fun j => hV _) (fun j => hne _), h0W, hconv⟩

/-! ### The weight in the deficit -/

theorem Lfun_eq_zero {h : ℝ} (hh : 1.26 ≤ h) : Lfun h = 0 := by
  unfold Lfun
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
theorem Lfun_nonneg (h : ℝ) : 0 ≤ Lfun h := le_max_right _ _
theorem continuous_Lfun : Continuous Lfun := by unfold Lfun; fun_prop

/-- The sum in the deficit `D_v`, over all centers of the packing. -/
noncomputable def nbrSum (V : Set V3) (v : V3) : ℝ := ∑ᶠ w ∈ V \ {v}, Lfun (dist w v / 2)

theorem nbrSum_eq {V : Set V3} {v : V3} (F : Finset V3) (h1 : ∀ w ∈ F, w ∈ V ∧ w ≠ v)
    (h2 : ∀ w ∈ V, w ≠ v → dist w v < 2.52 → w ∈ F) :
    nbrSum V v = ∑ w ∈ F, Lfun (dist w v / 2) := by
  unfold nbrSum
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext w
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Function.mem_support,
    Finset.mem_coe]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨h2 w a b ?_, c⟩
    by_contra hge
    exact c (Lfun_eq_zero (by linarith))
  · rintro ⟨a, c⟩
    exact ⟨h1 w a, c⟩

/-- `D_v = lim D_{v_j}`: the centers near `v_j` are bounded in number and converge to centers of
the limit, and the weight is continuous and zero from distance `2.52` on. -/
theorem Conv.tendsto_nbrSum {V : ℕ → Set V3} {W : Set V3} (h : Conv V W)
    (hV : ∀ j, Separated (V j)) {v : V3} (hv : v ∈ W) {u : ℕ → V3} (hu : ∀ j, u j ∈ V j)
    (huv : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => nbrSum (V j) (u j)) atTop (𝓝 (nbrSum W v)) := by
  classical
  have hne : ∀ j, (V j).Nonempty := fun j => ⟨u j, hu j⟩
  have hc := fun j => isClosed_of_separated (hV j)
  have hW := h.separated hV hne
  let F : Finset V3 := (finite_inter_closedBall hW v 3).toFinset.erase v
  have hF : ∀ w, w ∈ F ↔ w ≠ v ∧ w ∈ W ∧ dist w v ≤ 3 := by simp [F]
  have hsum : nbrSum W v = ∑ w ∈ F, Lfun (dist w v / 2) :=
    nbrSum_eq F (fun w hw => ⟨((hF w).1 hw).2.1, ((hF w).1 hw).1⟩)
      fun w a b c => (hF w).2 ⟨b, a, by linarith⟩
  have hex : ∀ w : V3, ∃ a : ℕ → V3, w ∈ W → (∀ j, a j ∈ V j) ∧ Tendsto a atTop (𝓝 w) := by
    intro w
    by_cases hw : w ∈ W
    · obtain ⟨a, ha⟩ := h.exists_approx hc hne hw
      exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hw⟩
  choose a ha using hex
  have hdis : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ᶠ j in atTop, a x j ≠ a y j := fun x hx y hy hxy =>
    ((ha x hx).2.dist (ha y hy).2).eventually_const_lt (dist_pos.2 hxy) |>.mono
      fun j hj => dist_pos.1 hj
  have hdu : ∀ x ∈ W, x ≠ v → ∀ᶠ j in atTop, a x j ≠ u j := fun x hx hxv =>
    ((ha x hx).2.dist huv).eventually_const_lt (dist_pos.2 hxv) |>.mono fun j hj => dist_pos.1 hj
  -- eventually every center near `u j` is one of the `a w j`
  have hall : ∀ᶠ j in atTop, ∀ x ∈ V j, x ≠ u j → dist x (u j) < 2.52 → ∃ w ∈ F, a w j = x := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
    push Not at hbad
    choose x hxV hxu hxd hxa using hbad
    have huφ := huv.comp hφ.tendsto_atTop
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ huφ).subset_closedBall v
    have hxb : ∀ j, x j ∈ closedBall v (M + 3) := fun j => by
      have h1 := mem_closedBall.1 (hM ⟨j, rfl⟩)
      have h2 := dist_triangle (x j) (u (φ j)) v
      have h3 := hxd j
      rw [mem_closedBall]
      simp only [Function.comp] at h1
      linarith
    obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_closedBall v (M + 3)).tendsto_subseq hxb
    have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hwW : w ∈ W := (h.comp hφψ).mem_of_tendsto (isClosed_of_separated hW) ⟨v, hv⟩
      (fun j => hxV (ψ j)) hw
    have hd : Tendsto (fun j => dist (x (ψ j)) (u (φ (ψ j)))) atTop (𝓝 (dist w v)) :=
      hw.dist (huv.comp hφψ)
    have hd3 : dist w v ≤ 3 := le_of_tendsto' hd fun j => by linarith [hxd (ψ j)]
    have hd2 : 2 ≤ dist w v := ge_of_tendsto' hd fun j =>
      hV _ (hxV _) (hu _) (hxu _)
    have hwv : w ≠ v := by rintro rfl; rw [dist_self] at hd2; linarith
    have hz : Tendsto (fun j => dist (a w (φ (ψ j))) (x (ψ j))) atTop (𝓝 0) := by
      rw [← dist_self w]
      exact ((ha w hwW).2.comp hφψ).dist hw
    obtain ⟨j, hj⟩ := (hz.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)).exists
    refine hxa (ψ j) w ((hF w).2 ⟨hwv, hwW, hd3⟩) ?_
    by_contra hne'
    exact absurd (hV _ ((ha w hwW).1 _) (hxV _) hne') (not_le.2 hj)
  have hinj : ∀ᶠ j in atTop, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → a x j ≠ a y j := by
    simp only [eventually_all_finset]
    intro x hx y hy
    by_cases hxy : x = y
    · exact Eventually.of_forall fun j h' => absurd hxy h'
    · exact (hdis x ((hF x).1 hx).2.1 y ((hF y).1 hy).2.1 hxy).mono fun j hj _ => hj
  have hnu : ∀ᶠ j in atTop, ∀ x ∈ F, a x j ≠ u j := by
    rw [eventually_all_finset]
    exact fun x hx => hdu x ((hF x).1 hx).2.1 ((hF x).1 hx).1
  have hev : ∀ᶠ j in atTop,
      ∑ w ∈ F, Lfun (dist (a w j) (u j) / 2) = nbrSum (V j) (u j) := by
    filter_upwards [hall, hinj, hnu] with j h1 h2 h3
    rw [nbrSum_eq (F.image fun w => a w j)]
    · rw [Finset.sum_image fun x hx y hy hxy => by_contra fun hne' => h2 x hx y hy hne' hxy]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨(ha w ((hF w).1 hw).2.1).1 j, h3 w hw⟩
    · intro y y1 y2 y3
      obtain ⟨w, hw, rfl⟩ := h1 y y1 y2 y3
      exact Finset.mem_image_of_mem _ hw
  rw [hsum]
  refine Tendsto.congr' hev (tendsto_finsetSum _ fun w hw => ?_)
  exact (continuous_Lfun.tendsto _).comp (((ha w ((hF w).1 hw).2.1).2.dist huv).div_const 2)

end KeplerHand.Cons.Compact
