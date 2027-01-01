/-
Facts on Barlow packings used in Section 24, for the contracts of `Contracts/Cons.lean`.

* `barlowFacts`   : a Barlow packing is a packing, every ball touches twelve others (six in its layer, three in each
                    neighboring layer), and every point of space is within `√2` of a center;
* `barlowCount`   : `B_R(x)` contains `|B_R|/(4√2) + O(R²)` centers, uniformly in `x` and in the packing;
* `barlowDensity` : "Barlow packings have density `π/√18`", also as moving upper density.
-/
module

public import KeplerHand.Cons.RecurrentGeom
public import KeplerHand.Density

@[expose] public section

open Real MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace

namespace KeplerHand.Cons

noncomputable section

namespace Frame

variable (F : Frame)

/-- The index differences of the twelve contacts, where `s`, `r` are the offsets of the layers above and below. -/
def twelveIdx (s r : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (1, -1, 0), (-1, 1, 0),
    (0, 0, 1), (-s, 0, 1), (0, -s, 1), (0, 0, -1), (-r, 0, -1), (0, -r, -1)}

theorem card_twelveIdx {s r : ℤ} (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) : (twelveIdx s r).card = 12 := by
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> decide

theorem norm_pt_sub (m l k u v w : ℤ) : ‖F.pt (m, l, k) - F.pt (m + u, l + v, k + w)‖ ^ 2 =
    4 * ((u + (F.t (k + w) - F.t k : ℤ) / 3) ^ 2 + (u + (F.t (k + w) - F.t k : ℤ) / 3) *
      (v + (F.t (k + w) - F.t k : ℤ) / 3) + (v + (F.t (k + w) - F.t k : ℤ) / 3) ^ 2) + 8 / 3 * (w : ℝ) ^ 2 := by
  have e : F.pt (m, l, k) - F.pt (m + u, l + v, k + w) =
      F.T ((m + F.t k / 3) - ((m + u : ℤ) + F.t (k + w) / 3)) ((l + F.t k / 3) - ((l + v : ℤ) + F.t (k + w) / 3))
        (k - (k + w : ℤ)) := by
    rw [← T_sub]; simp only [pt]; abel
  rw [e, norm_T_sq]
  push_cast; ring

theorem same_layer {u v : ℤ} : u ^ 2 + u * v + v ^ 2 = 1 ↔
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = -1) ∨ (u = 1 ∧ v = -1) ∨
      (u = -1 ∧ v = 1) := by
  constructor
  · intro h
    have h1 : v ≤ 1 := by nlinarith [sq_nonneg (2 * u + v)]
    have h2 : -1 ≤ v := by nlinarith [sq_nonneg (2 * u + v)]
    have h3 : u ≤ 1 := by nlinarith [sq_nonneg (2 * v + u)]
    have h4 : -1 ≤ u := by nlinarith [sq_nonneg (2 * v + u)]
    interval_cases u <;> interval_cases v <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem next_layer {u v s : ℤ} (hs : s = 1 ∨ s = -1) : u ^ 2 + u * v + v ^ 2 + s * (u + v) = 0 ↔
    (u = 0 ∧ v = 0) ∨ (u = -s ∧ v = 0) ∨ (u = 0 ∧ v = -s) := by
  constructor
  · intro h
    rcases hs with rfl | rfl
    · have h1 : v ≤ 0 := by nlinarith [sq_nonneg (2 * u + v + 1)]
      have h2 : -1 ≤ v := by nlinarith [sq_nonneg (2 * u + v + 1)]
      have h3 : u ≤ 0 := by nlinarith [sq_nonneg (2 * v + u + 1)]
      have h4 : -1 ≤ u := by nlinarith [sq_nonneg (2 * v + u + 1)]
      interval_cases u <;> interval_cases v <;> simp_all
    · have h1 : v ≤ 1 := by nlinarith [sq_nonneg (2 * u + v - 1)]
      have h2 : 0 ≤ v := by nlinarith [sq_nonneg (2 * u + v - 1)]
      have h3 : u ≤ 1 := by nlinarith [sq_nonneg (2 * v + u - 1)]
      have h4 : 0 ≤ u := by nlinarith [sq_nonneg (2 * v + u - 1)]
      interval_cases u <;> interval_cases v <;> simp_all
  · rcases hs with rfl | rfl <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem t_diff' (k : ℤ) : F.t (k + -1) - F.t k = 1 ∨ F.t (k + -1) - F.t k = -1 := by
  have := F.t_diff (k + -1)
  rw [neg_add_cancel_right] at this
  omega

theorem dist_two_iff (m l k u v w : ℤ) : dist (F.pt (m, l, k)) (F.pt (m + u, l + v, k + w)) = 2 ↔
    (u, v, w) ∈ twelveIdx (F.t (k + 1) - F.t k) (F.t (k + -1) - F.t k) := by
  have h0 : dist (F.pt (m, l, k)) (F.pt (m + u, l + v, k + w)) = 2 ↔
      ‖F.pt (m, l, k) - F.pt (m + u, l + v, k + w)‖ ^ 2 = 4 := by
    rw [dist_eq_norm]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg (F.pt (m, l, k) - F.pt (m + u, l + v, k + w))]
  rw [h0, norm_pt_sub]
  simp only [twelveIdx, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have step : ∀ s : ℤ, s = 1 ∨ s = -1 →
      (4 * ((u + (s : ℝ) / 3) ^ 2 + (u + (s : ℝ) / 3) * (v + (s : ℝ) / 3) + (v + (s : ℝ) / 3) ^ 2) + 8 / 3 = 4 ↔
        u ^ 2 + u * v + v ^ 2 + s * (u + v) = 0) := by
    intro s hs
    have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    constructor
    · intro h; linear_combination h / 4 - hs2 / 3
    · intro h; linear_combination 4 * h + 4 * hs2 / 3
  have hcase : w = 0 ∨ w = 1 ∨ w = -1 ∨ 2 ≤ w ∨ w ≤ -2 := by omega
  rcases hcase with rfl | rfl | rfl | hw
  · have : (4 * ((u + ((F.t (k + 0) - F.t k : ℤ) : ℝ) / 3) ^ 2 + (u + ((F.t (k + 0) - F.t k : ℤ) : ℝ) / 3) *
      (v + ((F.t (k + 0) - F.t k : ℤ) : ℝ) / 3) + (v + ((F.t (k + 0) - F.t k : ℤ) : ℝ) / 3) ^ 2) +
        8 / 3 * ((0 : ℤ) : ℝ) ^ 2 = 4) ↔ u ^ 2 + u * v + v ^ 2 = 1 := by
      rw [← Int.cast_inj (α := ℝ)]
      simp only [add_zero, sub_self]
      push_cast
      constructor <;> intro h <;> linarith
    rw [this, same_layer]
    simp
  · have h := (step _ (F.t_diff k)).trans (next_layer (F.t_diff k))
    simp only [Int.cast_one, one_pow, mul_one]
    rw [h]; simp
  · have h := (step _ (F.t_diff' k)).trans (next_layer (F.t_diff' k))
    simp only [Int.cast_neg, Int.cast_one, neg_sq, one_pow, mul_one]
    rw [h]; simp
  · have hw2 : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by
      have : 4 ≤ w ^ 2 := by rcases hw with h | h <;> nlinarith
      exact_mod_cast this
    constructor
    · intro h
      exfalso
      generalize ((F.t (k + w) - F.t k : ℤ) : ℝ) / 3 = e at h
      nlinarith [sq_nonneg (2 * ((u : ℝ) + e) + (v + e)), sq_nonneg ((v : ℝ) + e)]
    · intro h
      exfalso; omega

/-- In a Barlow packing every ball touches twelve others. -/
theorem touching_ncard {v : V3} (hv : v ∈ F.centers) : (touching F.centers v).ncard = 12 := by
  obtain ⟨⟨m, l, k⟩, rfl⟩ := hv
  have key := fun u v w => F.dist_two_iff m l k u v w
  have hcard := card_twelveIdx (F.t_diff k) (F.t_diff' k)
  generalize twelveIdx (F.t (k + 1) - F.t k) (F.t (k + -1) - F.t k) = I at key hcard
  have e : touching F.centers (F.pt (m, l, k)) =
      (fun d : ℤ × ℤ × ℤ => F.pt (m + d.1, l + d.2.1, k + d.2.2)) '' (I : Set (ℤ × ℤ × ℤ)) := by
    ext x
    constructor
    · rintro ⟨⟨⟨m', l', k'⟩, rfl⟩, h⟩
      have e1 : (m + (m' - m), l + (l' - l), k + (k' - k)) = (m', l', k') := by
        simp only [add_sub_cancel]
      refine ⟨(m' - m, l' - l, k' - k), Finset.mem_coe.2 ((key _ _ _).1 ?_), congrArg F.pt e1⟩
      rw [e1]; exact h
    · rintro ⟨⟨u, v, w⟩, h, rfl⟩
      exact ⟨⟨_, rfl⟩, (key u v w).2 (Finset.mem_coe.1 h)⟩
  rw [e, Set.ncard_image_of_injective, Set.ncard_coe_finset, hcard]
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
  have := F.pt_injective h
  simp only [Prod.mk.injEq, add_right_inj] at this ⊢
  exact this

end Frame

theorem barlowFacts : BarlowFacts := by
  intro V hV
  obtain ⟨F, rfl⟩ := exists_frame hV
  exact ⟨F.separated, fun v hv => F.touching_ncard hv, F.exists_near⟩

theorem barlow_separated {V : Set V3} (h : IsBarlow V) : Separated V := (barlowFacts V h).1

theorem barlow_nonempty {V : Set V3} (h : IsBarlow V) : V.Nonempty :=
  let ⟨v, hv, _⟩ := (barlowFacts V h).2.2 0
  ⟨v, hv⟩

theorem barlowCount : BarlowCount := by
  refine ⟨Frame.countConst, fun V hV x R hR => ?_⟩
  obtain ⟨F, rfl⟩ := exists_frame hV
  have h := F.count x R hR (ball x R) subset_rfl ball_subset_closedBall
  rw [(Frame.volume_ball3 x (by linarith)).2, ENNReal.toReal_ofReal (by positivity)]
  exact h

/-- The occupied fraction of `B_R(x)`, two-sided and uniform in `x` and in the packing. -/
theorem barlow_frac {V : Set V3} (hV : IsBarlow V) (x : V3) {R : ℝ} (hR : 4 < R) :
    π / √18 * ((R + -4) / R) ^ 3 ≤ frac V x R ∧ frac V x R ≤ π / √18 * ((R + 4) / R) ^ 3 := by
  obtain ⟨F, rfl⟩ := exists_frame hV
  have hRp : 0 < R := by linarith
  have fin : ∀ r, (F.centers ∩ ball x r).Finite := fun r =>
    (F.finite_inter x r).subset (Set.inter_subset_inter_right _ ball_subset_closedBall)
  have vb : ∀ (y : V3) (r : ℝ), 0 ≤ r → (volume (ball y r)).toReal = 4 / 3 * π * r ^ 3 := fun y r hr => by
    rw [(Frame.volume_ball3 y hr).2, ENNReal.toReal_ofReal (by positivity)]
  have ntop : volume ((⋃ v ∈ F.centers, ball v 1) ∩ ball x R) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- the unit balls about the centers in `B_{R-1}(x)` lie in `B_R(x)` and are disjoint
  have lo : ((F.centers ∩ ball x (R - 1)).ncard : ℝ) * (4 / 3 * π) ≤
      (volume ((⋃ v ∈ F.centers, ball v 1) ∩ ball x R)).toReal := by
    have hs : (⋃ v ∈ (fin (R - 1)).toFinset, ball v 1) ⊆ (⋃ v ∈ F.centers, ball v 1) ∩ ball x R := by
      intro y hy
      obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.1 hy
      have hv' := (fin (R - 1)).mem_toFinset.1 hv
      refine ⟨Set.mem_iUnion₂.2 ⟨v, hv'.1, hvy⟩, ?_⟩
      have h1 := mem_ball.1 hv'.2
      rw [mem_ball] at hvy ⊢
      linarith [dist_triangle y v x]
    have h1 := ENNReal.toReal_mono ntop (measure_mono hs)
    rw [measure_biUnion_finset, ENNReal.toReal_sum fun v _ => measure_ball_lt_top.ne,
      Finset.sum_congr rfl fun v _ => vb v 1 zero_le_one] at h1
    · rw [Set.ncard_eq_toFinset_card _ (fin (R - 1))]
      simpa using h1
    · intro u hu v hv hne
      have hu' := (fin (R - 1)).mem_toFinset.1 hu
      have hv' := (fin (R - 1)).mem_toFinset.1 hv
      exact ball_disjoint_ball (by linarith [F.separated hu'.1 hv'.1 hne])
    · exact fun v _ => measurableSet_ball
  -- the unit balls that meet `B_R(x)` have their centers in `B_{R+1}(x)`
  have hi : (volume ((⋃ v ∈ F.centers, ball v 1) ∩ ball x R)).toReal ≤
      ((F.centers ∩ ball x (R + 1)).ncard : ℝ) * (4 / 3 * π) := by
    have hs : (⋃ v ∈ F.centers, ball v 1) ∩ ball x R ⊆ ⋃ v ∈ (fin (R + 1)).toFinset, ball v 1 := by
      rintro y ⟨hy, hyR⟩
      obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.1 hy
      refine Set.mem_iUnion₂.2 ⟨v, (fin (R + 1)).mem_toFinset.2 ⟨hv, ?_⟩, hvy⟩
      rw [mem_ball] at hyR hvy ⊢
      rw [dist_comm] at hvy
      linarith [dist_triangle v y x]
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun v _ => measure_ball_lt_top.ne)
      ((measure_mono hs).trans (measure_biUnion_finset_le (μ := volume) _ _))
    rw [ENNReal.toReal_sum fun v _ => measure_ball_lt_top.ne,
      Finset.sum_congr rfl fun v _ => vb v 1 zero_le_one] at h1
    rw [Set.ncard_eq_toFinset_card _ (fin (R + 1))]
    simpa using h1
  have c1 := (F.count_bounds x (R - 1) _ subset_rfl ball_subset_closedBall (by linarith)).2 (R + -4)
    (by linarith) (by linarith)
  have c2 := (F.count_bounds x (R + 1) _ subset_rfl ball_subset_closedBall (by linarith)).1
  rw [show R + 1 + 3 = R + 4 by ring] at c2
  have hπ : 0 < 4 / 3 * π := by positivity
  have hd : (0 : ℝ) < 4 * √2 := by positivity
  have k : ∀ y : ℝ, π / √18 * (y / R) ^ 3 = 4 / 3 * π * y ^ 3 / (4 * √2) * (4 / 3 * π) / (4 / 3 * π * R ^ 3) := by
    intro y
    rw [← Density.const_eq]; field_simp
  unfold frac fracR
  rw [vb x R hRp.le, k, k]
  constructor
  · refine div_le_div_of_nonneg_right (le_trans ?_ lo) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hπ.le
    rw [div_le_iff₀ hd]; linarith
  · refine div_le_div_of_nonneg_right (hi.trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hπ.le
    rw [le_div_iff₀ hd]; linarith

/-- "Barlow packings have density `π/√18`." -/
theorem barlowDensity : BarlowDensity := by
  intro V hV
  have t1 := Density.tendsto_ratio (π / √18) (-4)
  have t2 := Density.tendsto_ratio (π / √18) 4
  have hd : HasDensity V (π / √18) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 4] with R hR
    · exact (barlow_frac hV 0 hR).1
    · exact (barlow_frac hV 0 hR).2
  refine ⟨hd, hd.limsup_eq, ?_⟩
  have hm : Tendsto (fun R => ⨆ x, frac V x R) atTop (𝓝 (π / √18)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 4] with R hR
    · exact (barlow_frac hV 0 hR).1.trans
        (le_ciSup (f := fun x => frac V x R) ⟨_, by rintro _ ⟨x, rfl⟩; exact (barlow_frac hV x hR).2⟩ 0)
    · exact ciSup_le fun x => (barlow_frac hV x hR).2
  exact hm.limsup_eq

end

end KeplerHand.Cons
