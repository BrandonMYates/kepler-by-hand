module

public import KeplerHand.Cons.EqualityB

/-! Theorem 24.3 (c): a packing has moving upper density `π/√18` if and only if one of its limits is a
Barlow packing.
* `moving_le`: the moving upper density is at most `π/√18`.
* `exists_good`: "part (b) gives centers `v_j` and Barlow packings `W_j` with `d_j(V - v_j, W_j) < 1/j`".
* `limit_of_moving`, `cnt_of_near`, `equalityC`. -/

@[expose] public section

open MeasureTheory Metric Filter Topology
open scoped BigOperators
namespace KeplerHand.Cons.Equal

theorem shift_shift (V : Set V3) (a b : V3) : shift (shift V a) b = shift V (b + a) := by
  ext x; simp only [shift, Set.mem_ofPred_eq, add_assoc]

/-- a translate of a Barlow packing is a Barlow packing -/
theorem barlow_shift {W : Set V3} (h : IsBarlow W) (y : V3) : IsBarlow (shift W y) := by
  obtain ⟨o, a, b, n, s, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨o - y, a, b, n, s, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  ext x
  simp only [shift, h8, Set.mem_ofPred_eq]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => ?_
  rw [← eq_sub_iff_add_eq]
  constructor <;> rintro rfl <;> abel

theorem infDist_shift (V : Set V3) (y z : V3) : infDist z (shift V y) = infDist (z + y) V := by
  have : V = (fun w => w + y) '' shift V y := by
    ext w
    constructor
    · intro h; exact ⟨w - y, by simpa [shift] using h, by simp⟩
    · rintro ⟨x, h, rfl⟩; exact h
  conv_rhs => rw [this]
  exact (infDist_image (isometry_add_right y)).symm

/-- a small translation moves a set by a small amount -/
theorem dL_shift (W : Set V3) (y : V3) (L : ℝ) : dL L W (shift W y) ≤ ‖y‖ := by
  refine dL_le (norm_nonneg y) fun z _ => ?_
  rw [infDist_shift]
  have h1 := infDist_le_infDist_add_dist (s := W) (x := z) (y := z + y)
  have h2 := infDist_le_infDist_add_dist (s := W) (x := z + y) (y := z)
  rw [dist_eq_norm] at h1 h2
  rw [sub_add_cancel_left, norm_neg] at h1
  rw [add_sub_cancel_left] at h2
  rw [abs_le]; constructor <;> linarith

/-! ### The moving upper density -/

theorem sup_bdd (hA : TheoremA2) {V : Set V3} (hV : Separated V) {R : ℝ} (hR : 2 ≤ R) :
    BddAbove (Set.range fun x => frac V x R) := by
  obtain ⟨K, -, hK⟩ := frac_le hA
  exact ⟨_, by rintro _ ⟨x, rfl⟩; exact hK V hV x R hR⟩

theorem sup_nonneg (V : Set V3) (R : ℝ) : 0 ≤ ⨆ x, frac V x R :=
  Real.iSup_nonneg fun x => frac_nonneg V x R

theorem sup_le (hA : TheoremA2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ V, Separated V → ∀ R : ℝ, 2 ≤ R →
    ⨆ x, frac V x R ≤ Real.pi / Real.sqrt 18 + K / R := by
  obtain ⟨K, h0, hK⟩ := frac_le hA
  exact ⟨K, h0, fun V hV R hR => ciSup_le fun x => hK V hV x R hR⟩

theorem tendsto_bound (K : ℝ) :
    Tendsto (fun R : ℝ => Real.pi / Real.sqrt 18 + K / R) atTop (𝓝 (Real.pi / Real.sqrt 18)) := by
  simpa using (tendsto_const_nhds (x := Real.pi / Real.sqrt 18)).add (tendsto_id.const_div_atTop K)

theorem sup_isBdd (hA : TheoremA2) {V : Set V3} (hV : Separated V) :
    IsBoundedUnder (· ≤ ·) atTop fun R => ⨆ x, frac V x R := by
  obtain ⟨K, -, hK⟩ := sup_le hA
  exact (tendsto_bound K).isBoundedUnder_le.mono_le
    ((eventually_ge_atTop 2).mono fun R hR => hK V hV R hR)

theorem moving_le (hA : TheoremA2) {V : Set V3} (hV : Separated V) :
    movingUpperDensity V ≤ Real.pi / Real.sqrt 18 := by
  obtain ⟨K, -, hK⟩ := sup_le hA
  rw [← (tendsto_bound K).limsup_eq]
  exact limsup_le_limsup ((eventually_ge_atTop 2).mono fun R hR => hK V hV R hR)
    (isCoboundedUnder_le_of_le atTop (x := 0) fun R => sup_nonneg V R) (tendsto_bound K).isBoundedUnder_le

/-! ### From the density to a limit -/

/-- balls of radius `R_j → ∞` in which the occupied fraction tends to `π/√18` -/
theorem exists_balls (hA : TheoremA2) {V : Set V3} (hV : Separated V)
    (hd : movingUpperDensity V = Real.pi / Real.sqrt 18) : ∃ (x : ℕ → V3) (R : ℕ → ℝ),
      Tendsto R atTop atTop ∧ Tendsto (fun j => frac V (x j) (R j)) atTop (𝓝 (Real.pi / Real.sqrt 18)) := by
  have key : ∀ j : ℕ, ∃ (x : V3) (R : ℝ), (j : ℝ) + 2 ≤ R ∧
      Real.pi / Real.sqrt 18 - 1 / ((j : ℝ) + 1) < frac V x R := by
    intro j
    have h1 : Real.pi / Real.sqrt 18 - 1 / ((j : ℝ) + 1) < movingUpperDensity V := by
      rw [hd]; have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have h2 := frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop (x := 0) fun R => sup_nonneg V R) h1
    obtain ⟨R, h3, h4⟩ := (h2.and_eventually (eventually_ge_atTop ((j : ℝ) + 2))).exists
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup h3
    exact ⟨x, R, h4, hx⟩
  choose x R hR hf using key
  obtain ⟨K, -, hK⟩ := frac_le hA
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono (fun j => by linarith [hR j])
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨x, R, hRt, ?_⟩
  have t1 : Tendsto (fun j : ℕ => Real.pi / Real.sqrt 18 - 1 / ((j : ℝ) + 1)) atTop
      (𝓝 (Real.pi / Real.sqrt 18)) := by
    simpa using (tendsto_const_nhds (x := Real.pi / Real.sqrt 18)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t1 ((tendsto_bound K).comp hRt) (fun j => (hf j).le)
    fun j => hK V hV (x j) (R j) (by have := hR j; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)

/-- a center whose surroundings agree with a Barlow packing, for given `L` and `ε` -/
theorem exists_good (hA : TheoremA2) (hEB : EqualityB) {V : Set V3} (hV : Separated V)
    (hd : movingUpperDensity V = Real.pi / Real.sqrt 18) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ v ∈ V, ∃ W, IsBarlow W ∧ dL L (shift V v) W < ε := by
  obtain ⟨x, R, hR, hf⟩ := exists_balls hA hV hd
  have h1 := hEB (fun _ => V) x R (fun _ => hV) hR hf L hL ε hε
  have h2 : Tendsto (fun j => cnt V (x j) (R j) / R j ^ 3) atTop (𝓝 (Real.pi / Real.sqrt 18)) := by
    have h3 : Tendsto (fun j => frac V (x j) (R j) - cnt V (x j) (R j) / R j ^ 3) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hR.const_div_atTop 27)
      filter_upwards [hR.eventually_ge_atTop 2] with j hj
      exact frac_cnt hV (x j) hj
    simpa using hf.sub h3
  obtain ⟨j, hj, hj0⟩ := ((h1.eventually_lt h2 const_pos).and (hR.eventually_gt_atTop 0)).exists
  by_contra hcon
  push Not at hcon
  rw [div_lt_div_iff_of_pos_right (pow_pos hj0 3)] at hj
  refine absurd hj (not_lt.2 (Nat.cast_le.2 (Set.ncard_le_ncard (fun v hv => ⟨hv, ?_⟩)
    ((fin_ball hV (x j) (R j)).subset fun v hv => hv.1))))
  rintro ⟨W, hW, hlt⟩
  exact absurd hlt (not_lt.2 (hcon v hv.1 W hW))

theorem limit_of_moving (hA : TheoremA2) (hEB : EqualityB) (hBF : BarlowFacts) (h1 : Compact1)
    (h3 : Compact3) {V : Set V3} (hV : Separated V)
    (hd : movingUpperDensity V = Real.pi / Real.sqrt 18) : ∃ W, IsLimit V W ∧ IsBarlow W := by
  have pos : ∀ j : ℕ, (0 : ℝ) < j + 1 := fun j => by positivity
  choose v hv W hW hd' using
    fun j : ℕ => exists_good hA hEB hV hd (pos j) (one_div_pos.2 (pos j))
  -- the nearest center of `W_j` to the origin
  have near : ∀ j, ∃ w ∈ W j, ‖w‖ < 1 / ((j : ℝ) + 1) := by
    intro j
    have h0 : (0 : V3) ∈ shift V (v j) := by change 0 + v j ∈ V; rw [zero_add]; exact hv j
    have h := (le_dL (shift V (v j)) (W j) (z := 0) (by rw [norm_zero]; exact (pos j).le)).trans_lt (hd' j)
    rw [infDist_zero_of_mem h0, zero_sub, abs_neg, abs_of_nonneg infDist_nonneg] at h
    obtain ⟨x, hx, -⟩ := (hBF _ (hW j)).2.2 0
    obtain ⟨w, hw, hlt⟩ := (infDist_lt_iff ⟨x, hx⟩).1 h
    exact ⟨w, hw, by rwa [dist_zero_left] at hlt⟩
  choose w hw hwn using near
  have hB : ∀ j, IsBarlow (shift (W j) (w j)) := fun j => barlow_shift (hW j) _
  have h0 : ∀ j, (0 : V3) ∈ shift (W j) (w j) := fun j => by
    change 0 + w j ∈ W j; rw [zero_add]; exact hw j
  obtain ⟨φ, hφ, X, hX, hX0, hconv⟩ := h1 _ fun j => ⟨(hBF _ (hB j)).1, h0 j⟩
  have hXB : IsBarlow X := h3 _ X (fun j => ⟨hB (φ j), h0 (φ j)⟩) ⟨0, hX0⟩ (sep_closed hX) hconv
  refine ⟨X, ⟨⟨v 0, hv 0⟩, ⟨0, hX0⟩, sep_closed hX, fun j => v (φ j), fun L hL => ?_⟩, hXB⟩
  have t1 : Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have t2 : Tendsto (fun j : ℕ => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have t3 := (t1.add t1).add (hconv L hL)
  rw [add_zero, add_zero] at t3
  refine squeeze_zero' (Eventually.of_forall fun j => dL_nonneg _ _ _) ?_ t3
  filter_upwards [t2.eventually_ge_atTop L] with j hj
  have a1 := dL_triangle (shift V (v (φ j))) (W (φ j)) X L
  have a2 := dL_triangle (W (φ j)) (shift (W (φ j)) (w (φ j))) X L
  have a3 := (dL_mono (V := shift V (v (φ j))) (W := W (φ j)) (show L ≤ (φ j : ℝ) + 1 by linarith)).trans
    (hd' (φ j)).le
  have a4 := (dL_shift (W (φ j)) (w (φ j)) L).trans (hwn (φ j)).le
  linarith

/-! ### From a limit to the density -/

/-- "the centers of `W` in `B_{R-1}` have distinct partners in `(V - y_j) ∩ B_R`" -/
theorem cnt_of_near {V W : Set V3} (hV : Separated V) (hW : Separated W) (hne : V.Nonempty) {R : ℝ}
    (h : dL R V W < 1) : cnt W 0 (R - 1) ≤ cnt V 0 R := by
  have hf := fin_ball hW 0 (R - 1)
  have key : ∀ w ∈ W ∩ ball 0 (R - 1), ∃ v ∈ V, dist w v < 1 := by
    rintro w ⟨hw, hwR⟩
    have hwn : ‖w‖ ≤ R := by have := mem_ball_zero_iff.1 hwR; linarith
    have h2 := (le_dL V W hwn).trans_lt h
    rw [infDist_zero_of_mem hw, sub_zero, abs_of_nonneg infDist_nonneg] at h2
    exact (infDist_lt_iff hne).1 h2
  choose! g hg hgd using key
  unfold cnt
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn g (fun w hw => ⟨hg w hw, ?_⟩) ?_ (fin_ball hV 0 R))
  · have h1 := hgd w hw
    have h2 := mem_ball.1 hw.2
    have h3 := dist_triangle (g w) w 0
    rw [dist_comm] at h1
    exact mem_ball.2 (by linarith)
  · intro a ha b hb hab
    by_contra hne
    have h1 := hgd a ha
    have h2 := hgd b hb
    have h3 := hW ha.1 hb.1 hne
    have h4 := dist_triangle a (g a) b
    change g a = g b at hab
    rw [← hab, dist_comm] at h2
    linarith

theorem cnt_shift (V : Set V3) (y : V3) (R : ℝ) : cnt (shift V y) 0 R = cnt V y R := by
  unfold cnt
  congr 1
  have : V ∩ ball y R = (fun w => w + y) '' (shift V y ∩ ball 0 R) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, shift, Set.mem_ofPred_eq, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w - y, ⟨by simpa using h1, by rwa [dist_eq_norm] at h2⟩, by simp⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, by simpa [dist_eq_norm] using h2⟩
  rw [this, Set.ncard_image_of_injective _ (add_left_injective y)]

theorem moving_of_limit (hA : TheoremA2) (hBF : BarlowFacts) (hBC : BarlowCount) {V W : Set V3}
    (hV : Separated V) (hl : IsLimit V W) (hW : IsBarlow W) :
    Real.pi / Real.sqrt 18 ≤ movingUpperDensity V := by
  obtain ⟨⟨v, hv⟩, -, -, y, hy⟩ := hl
  obtain ⟨K, hK⟩ := hBC
  have hWs := (hBF W hW).1
  have hs : 0 < 4 * Real.sqrt 2 := by positivity
  -- `V` has at least `|B_R|/(4√2) - O(R²)` centers in some ball of radius `R`
  have key : ∀ R : ℝ, 2 ≤ R →
      Real.pi / Real.sqrt 18 * ((R + -1) / R) ^ 3 - (|K| + 27) / R ≤ ⨆ x, frac V x R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    obtain ⟨j, hj⟩ := ((hy R hR0).eventually_lt_const one_pos).exists
    have h1 := cnt_of_near (shift_sep hV (y j)) hWs ⟨v - y j, by change v - y j + y j ∈ V; simpa using hv⟩ hj
    rw [cnt_shift] at h1
    have h2 := (abs_le.1 (hK W hW 0 (R - 1) (by linarith))).1
    change _ ≤ cnt W 0 (R - 1) - _ at h2
    rw [Density.vol_ball 0 (by linarith)] at h2
    have h3 := (abs_le.1 (frac_cnt hV (y j) hR)).1
    refine le_trans ?_ (le_ciSup (sup_bdd hA hV hR) (y j))
    have hR3 : 0 < R ^ 3 := by positivity
    have h4 : K * (R - 1) ^ 2 ≤ |K| * R ^ 2 :=
      mul_le_mul (le_abs_self K) (by nlinarith) (by positivity) (abs_nonneg K)
    have h5 : 4 * Real.pi / 3 * (R - 1) ^ 3 / (4 * Real.sqrt 2) - |K| * R ^ 2 ≤ cnt V (y j) R := by linarith
    have h6 := div_le_div_of_nonneg_right h5 hR3.le
    have h7 : (4 * Real.pi / 3 * (R - 1) ^ 3 / (4 * Real.sqrt 2) - |K| * R ^ 2) / R ^ 3 =
        (4 * Real.pi / 3) / (4 * Real.sqrt 2) * ((R + -1) / R) ^ 3 - |K| / R := by
      field_simp; ring
    rw [h7, Density.const_eq] at h6
    rw [add_div |K|]
    linarith
  have t : Tendsto (fun R : ℝ => Real.pi / Real.sqrt 18 * ((R + -1) / R) ^ 3 - (|K| + 27) / R) atTop
      (𝓝 (Real.pi / Real.sqrt 18)) := by
    simpa using (Density.tendsto_ratio (Real.pi / Real.sqrt 18) (-1)).sub
      (tendsto_id.const_div_atTop (|K| + 27))
  rw [← t.limsup_eq]
  exact limsup_le_limsup ((eventually_ge_atTop 2).mono fun R hR => key R hR)
    t.isCoboundedUnder_le (sup_isBdd hA hV)

/-- **Theorem 24.3 (c)** -/
theorem equalityC (hA : TheoremA2) (hEB : EqualityB) (hBF : BarlowFacts) (hBC : BarlowCount)
    (h1 : Compact1) (h3 : Compact3) : EqualityC := fun _ hV =>
  ⟨limit_of_moving hA hEB hBF h1 h3 hV, fun ⟨_, hl, hW⟩ =>
    le_antisymm (moving_le hA hV) (moving_of_limit hA hBF hBC hV hl hW)⟩

end KeplerHand.Cons.Equal
