module

public import KeplerHand.Cons.Density

/-! Corollary D (truncated density), Corollary 24.2 (finite packings in a convex region), and
Corollary E for balls of any radius from the case of unit balls. -/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators Pointwise
namespace KeplerHand
namespace Cons
open Density

theorem const_pos : 0 < Real.pi / Real.sqrt 18 := by positivity

/-! ### Corollary D -/

/-- The centers between the radii `R - √2` and `R + 1` number `O(R²)`, since the unit balls are
disjoint. -/
theorem shell_count {V : Set V3} (hV : Separated V) {R : ℝ} (hR : 3 ≤ R) :
    ((V ∩ ball 0 (R + 1)).ncard : ℝ) ≤ (V ∩ ball 0 (R - Real.sqrt 2)).ncard + 14 * R ^ 2 := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hfin := finite_inter' hV 0 (R + 1)
  set T := (V ∩ ball 0 (R + 1)) \ ball 0 (R - Real.sqrt 2) with hT
  have hTf : T.Finite := hfin.subset diff_subset
  have hsub : V ∩ ball 0 (R + 1) ⊆ (V ∩ ball 0 (R - Real.sqrt 2)) ∪ T := by
    intro v hv
    by_cases h : v ∈ ball (0 : V3) (R - Real.sqrt 2)
    · exact Or.inl ⟨hv.1, h⟩
    · exact Or.inr ⟨hv, h⟩
  have h1 : ((V ∩ ball 0 (R + 1)).ncard : ℝ) ≤ (V ∩ ball 0 (R - Real.sqrt 2)).ncard + T.ncard := by
    exact_mod_cast (Set.ncard_le_ncard hsub ((finite_inter' hV 0 _).union hTf)).trans
      (Set.ncard_union_le _ _)
  have hmem : ∀ v ∈ T, dist v 0 < R + 1 ∧ R - Real.sqrt 2 ≤ dist v 0 := fun v hv =>
    ⟨hv.1.2, not_lt.1 hv.2⟩
  have hin : (⋃ v ∈ hTf.toFinset, ball v 1) ∪ ball (0 : V3) (R - Real.sqrt 2 - 1) ⊆
      ball (0 : V3) (R + 2) := by
    refine union_subset (iUnion₂_subset fun v hv => ball_subset_ball' ?_) (ball_subset_ball ?_)
    · linarith [(hmem v (hTf.mem_toFinset.1 hv)).1]
    · linarith
  have hdis : Disjoint (⋃ v ∈ hTf.toFinset, ball v 1) (ball (0 : V3) (R - Real.sqrt 2 - 1)) := by
    refine disjoint_iUnion₂_left.2 fun v hv => ball_disjoint_ball ?_
    linarith [(hmem v (hTf.mem_toFinset.1 hv)).2]
  have hpd : (hTf.toFinset : Set V3).PairwiseDisjoint fun v => ball v (1 : ℝ) := by
    intro x hx y hy h
    refine ball_disjoint_ball ?_
    have := hV (hTf.mem_toFinset.1 hx).1.1 (hTf.mem_toFinset.1 hy).1.1 h
    linarith
  have h2 := ENNReal.toReal_mono (vol_ball_ne_top _ _) (measure_mono (μ := volume) hin)
  rw [measure_union hdis measurableSet_ball, measure_biUnion_finset hpd fun v _ => measurableSet_ball,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun v _ => vol_ball_ne_top v 1) (vol_ball_ne_top _ _),
    ENNReal.toReal_sum fun v _ => vol_ball_ne_top v 1,
    Finset.sum_congr rfl fun v _ => vol_ball v zero_le_one, vol_ball _ (by linarith),
    vol_ball _ (by linarith)] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one] at h2
  rw [← Set.ncard_eq_toFinset_card _ hTf] at h2
  have hc : 0 < 4 * Real.pi / 3 := by positivity
  have h3 : (T.ncard : ℝ) + (R - Real.sqrt 2 - 1) ^ 3 ≤ (R + 2) ^ 3 := by
    have : 4 * Real.pi / 3 * (T.ncard + (R - Real.sqrt 2 - 1) ^ 3) ≤
        4 * Real.pi / 3 * (R + 2) ^ 3 := by linarith
    exact le_of_mul_le_mul_left this hc
  have h4 : (R - 5 / 2) ^ 3 ≤ (R - Real.sqrt 2 - 1) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  nlinarith

/-- The quotient in the definition of the truncated density is at most
`(4π/3)(N + O(R²))/(4√2 N)`, where `N` counts the centers in `B_{R-√2}`. -/
theorem truncated_quot (hA : TheoremA1) {C : Set V3} (hC : Separated C) {lam : ℝ}
    (hl : Real.sqrt 2 - 1 ≤ lam) {R : ℝ} (hR : 3 ≤ R)
    (hN : 0 < ((C ∩ ball 0 (R - Real.sqrt 2)).ncard : ℝ)) :
    (volume ((⋃ v ∈ C, ball v 1) ∩ ball 0 R)).toReal / (volume (outer C lam ∩ ball 0 R)).toReal ≤
      4 * Real.pi / 3 * ((C ∩ ball 0 (R - Real.sqrt 2)).ncard + 14 * R ^ 2) /
        (4 * Real.sqrt 2 * (C ∩ ball 0 (R - Real.sqrt 2)).ncard) := by
  have hfin := finite_inter' hC 0 (R - Real.sqrt 2)
  have h1 := (covered_le_count hC 0 R).trans
    (mul_le_mul_of_nonneg_right (shell_count hC hR) (by positivity))
  have h2 : 4 * Real.sqrt 2 * (C ∩ ball 0 (R - Real.sqrt 2)).ncard ≤
      (volume (outer C lam ∩ ball 0 R)).toReal := by
    have h := hA hfin.toFinset fun a ha b hb hab => hC (hfin.mem_toFinset.1 ha).1
      (hfin.mem_toFinset.1 hb).1 hab
    rw [← Set.ncard_eq_toFinset_card _ hfin] at h
    refine h.trans (ENNReal.toReal_mono
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne (measure_mono ?_))
    refine iUnion₂_subset fun v hv => ?_
    have hv' := hfin.mem_toFinset.1 hv
    refine subset_inter ?_ (ball_subset_ball' ?_)
    · exact (ball_subset_ball (by linarith)).trans
        (subset_biUnion_of_mem (u := fun v : V3 => ball v (1 + lam)) hv'.1)
    · linarith [mem_ball.1 hv'.2]
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) h2

theorem truncated_le (hA : TheoremA1) {C : Set V3} (hC : Separated C) (hp : PosLowerDensity C)
    {lam : ℝ} (hl : Real.sqrt 2 - 1 ≤ lam) :
    truncatedDensity C lam ≤ Real.pi / Real.sqrt 18 := by
  obtain ⟨c, hc0, hc⟩ := exists_between hp
  have hev := eventually_lt_of_lt_liminf hc
    (isBoundedUnder_of_eventually_ge (a := 0) (by
      filter_upwards [eventually_gt_atTop 0] with R hR using by positivity))
  have hsh : Tendsto (fun R : ℝ => R - Real.sqrt 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  -- the bound `N ≥ c (R - √2)³` turns the quotient into `π/√18 (1 + O(1/R))`
  have ht : Tendsto (fun R : ℝ => Real.pi / Real.sqrt 18 *
      (1 + 14 / c * ((R / (R - Real.sqrt 2)) ^ 2 * (R - Real.sqrt 2)⁻¹))) atTop
      (𝓝 (Real.pi / Real.sqrt 18 * (1 + 14 / c * (1 ^ 2 * 0)))) := by
    have h1 : Tendsto (fun R : ℝ => R / (R - Real.sqrt 2)) atTop (𝓝 1) := by
      have : Tendsto (fun R : ℝ => 1 + Real.sqrt 2 * (R - Real.sqrt 2)⁻¹) atTop
          (𝓝 (1 + Real.sqrt 2 * 0)) :=
        ((tendsto_inv_atTop_zero.comp hsh).const_mul _).const_add 1
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.sqrt 2)] with R hR
      have : R - Real.sqrt 2 ≠ 0 := (sub_pos.2 hR).ne'
      field_simp; ring
    exact ((((h1.pow 2).mul (tendsto_inv_atTop_zero.comp hsh)).const_mul _).const_add 1).const_mul _
  simp only [mul_zero, add_zero, mul_one] at ht
  unfold truncatedDensity
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le
  · filter_upwards [eventually_ge_atTop 3, hsh.eventually hev] with R hR hN
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hR' : 0 < R - Real.sqrt 2 := by linarith
    rw [lt_div_iff₀ (by positivity)] at hN
    have hN0 : 0 < ((C ∩ ball 0 (R - Real.sqrt 2)).ncard : ℝ) := lt_trans (by positivity) hN
    refine (truncated_quot hA hC hl hR hN0).trans ?_
    rw [← const_eq, mul_div_mul_comm, add_div, div_self hN0.ne']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 14 * R ^ 2 / ((C ∩ ball 0 (R - Real.sqrt 2)).ncard : ℝ) ≤
        14 * R ^ 2 / (c * (R - Real.sqrt 2) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hN.le
    refine add_le_add_right (this.trans (le_of_eq ?_)) _
    field_simp
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun R => by positivity

/-! The face-centered cubic lattice. -/

theorem fcc_pos (hA : TheoremA1) : PosLowerDensity fccSet := by
  have hd := fccSet_hasDensity hA
  have hsh : Tendsto (fun R : ℝ => R - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have ht : Tendsto (fun R : ℝ => frac fccSet 0 (R - 1) * (1 * ((R + (-1)) / R) ^ 3)) atTop
      (𝓝 (Real.pi / Real.sqrt 18 * 1)) := (hd.comp hsh).mul (tendsto_ratio 1 (-1))
  rw [mul_one] at ht
  have hlow : ∀ᶠ R : ℝ in atTop, Real.pi / Real.sqrt 18 / 2 ≤
      ((fccSet ∩ ball 0 R).ncard : ℝ) / R ^ 3 := by
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self const_pos)), eventually_gt_atTop 1]
      with R hR hR1
    refine hR.le.trans ?_
    have hR0 : 0 < R - 1 := by linarith
    have h := covered_le_count fccSet_separated 0 (R - 1)
    rw [sub_add_cancel] at h
    have hf : frac fccSet 0 (R - 1) ≤ (fccSet ∩ ball 0 R).ncard / (R - 1) ^ 3 := by
      unfold frac fracR
      rw [vol_ball _ hR0.le, div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ (R - 1) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h h0]
    refine (mul_le_mul_of_nonneg_right hf (by
      rw [← sub_eq_add_neg]; positivity)).trans (le_of_eq ?_)
    rw [← sub_eq_add_neg, div_pow]
    have : (R - 1) ^ 3 ≠ 0 := by positivity
    field_simp
  have hup : ∀ᶠ R : ℝ in atTop, ((fccSet ∩ ball 0 R).ncard : ℝ) / R ^ 3 ≤ 27 := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    have h := count_le hA fccSet_separated 0 (R := R) (by linarith)
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h3 : (R + Real.sqrt 2) ^ 3 ≤ (3 * R) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 * Real.pi / 3 * (R + Real.sqrt 2) ^ 3 ≤ 4 * Real.pi / 3 * (3 * R) ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hs14 : 1.4 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h5 : 4 * Real.pi / 3 ≤ 4 * Real.sqrt 2 := by linarith [Real.pi_lt_d2]
    have h6 : 4 * Real.pi / 3 * (3 * R) ^ 3 ≤ 4 * Real.sqrt 2 * (3 * R) ^ 3 :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 := le_of_mul_le_mul_left (h.trans (h4.trans h6)) (by positivity)
    calc _ ≤ _ := h7
      _ = _ := by ring
  refine lt_of_lt_of_le (half_pos const_pos) (le_liminf_of_le ?_ hlow)
  exact IsBoundedUnder.isCoboundedUnder_ge ⟨27, eventually_map.2 hup⟩

/-- the balls of radius `√2` cover space (deep holes are at distance exactly `√2`) -/
theorem fcc_cover (y : V3) : ∃ v ∈ fccSet, dist y v ≤ Real.sqrt 2 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  obtain ⟨x, rfl⟩ : ∃ x : V3, y = Real.sqrt 2 • x :=
    ⟨(Real.sqrt 2)⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ h2.ne', one_smul]⟩
  suffices h : ∃ i j k : ℤ, Even (i + j + k) ∧
      (x 0 - i) ^ 2 + (x 1 - j) ^ 2 + (x 2 - k) ^ 2 ≤ 1 by
    obtain ⟨i, j, k, he, h⟩ := h
    refine ⟨_, ⟨i, j, k, he, rfl⟩, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos h2]
    refine mul_le_of_le_one_right h2.le ?_
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_one]
    simpa [Fin.sum_univ_three, Real.dist_eq, sq_abs] using h
  -- the nearest integers; if their sum is odd, change the coordinate with the largest error
  have hr : ∀ t : ℝ, ∃ i i' : ℤ, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 / 2 ∧ (t - i) ^ 2 = d ^ 2 ∧
      (t - i') ^ 2 = (1 - d) ^ 2 ∧ (i' = i + 1 ∨ i' = i - 1) := by
    intro t
    have hd := abs_sub_round t
    rcases le_total 0 (t - round t) with h | h
    · rw [abs_of_nonneg h] at hd
      exact ⟨round t, round t + 1, t - round t, h, hd, rfl, by push_cast; ring, Or.inl rfl⟩
    · rw [abs_of_nonpos h] at hd
      exact ⟨round t, round t - 1, -(t - round t), by linarith, hd, by ring, by push_cast; ring,
        Or.inr rfl⟩
  obtain ⟨i, i', a, ha0, ha, hi, hi', hii⟩ := hr (x 0)
  obtain ⟨j, j', b, hb0, hb, hj, hj', hjj⟩ := hr (x 1)
  obtain ⟨k, k', c, hc0, hc, hk, hk', hkk⟩ := hr (x 2)
  rcases Int.even_or_odd (i + j + k) with he | ho
  · exact ⟨i, j, k, he, by rw [hi, hj, hk]; nlinarith⟩
  · have hm : (b ≤ a ∧ c ≤ a) ∨ (a ≤ b ∧ c ≤ b) ∨ (a ≤ c ∧ b ≤ c) := by
      rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;>
        rcases le_total a c with h'' | h'' <;>
          first
            | exact Or.inl ⟨by linarith, by linarith⟩
            | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
            | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨i', j, k, ?_, by rw [hi', hj, hk]; nlinarith⟩
      rw [Int.even_iff]; rw [Int.odd_iff] at ho; omega
    · refine ⟨i, j', k, ?_, by rw [hi, hj', hk]; nlinarith⟩
      rw [Int.even_iff]; rw [Int.odd_iff] at ho; omega
    · refine ⟨i, j, k', ?_, by rw [hi, hj, hk']; nlinarith⟩
      rw [Int.even_iff]; rw [Int.odd_iff] at ho; omega

theorem fccSet_countable : fccSet.Countable := by
  rw [fccSet_eq]; exact countable_range _

/-- `P_λ` is all of space up to a set of measure zero (the deep holes, if `λ = √2 - 1`) -/
theorem fcc_outer_ae {lam : ℝ} (hl : Real.sqrt 2 - 1 ≤ lam) (R : ℝ) :
    volume (outer fccSet lam ∩ ball 0 R) = volume (ball (0 : V3) R) := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  have hz : volume (⋃ v ∈ fccSet, sphere v (Real.sqrt 2)) = 0 :=
    (measure_biUnion_null_iff fccSet_countable).2 fun v _ =>
      Measure.addHaar_sphere_of_ne_zero _ v (by positivity)
  have hsub : ball (0 : V3) R ⊆
      (outer fccSet lam ∩ ball 0 R) ∪ ⋃ v ∈ fccSet, sphere v (Real.sqrt 2) := by
    intro y hy
    obtain ⟨v, hv, hd⟩ := fcc_cover y
    rcases hd.lt_or_eq with h | h
    · exact Or.inl ⟨mem_iUnion₂.2 ⟨v, hv, by rw [mem_ball]; linarith⟩, hy⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨v, hv, h⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hz, add_zero]))

theorem corollaryD (hA : TheoremA1) : CorollaryD := fun lam hl =>
  ⟨fun _ hC hp => truncated_le hA hC hp hl, fccSet_separated, fcc_pos hA, by
    rw [← (fccSet_hasDensity hA).limsup_eq]
    unfold truncatedDensity
    simp only [fcc_outer_ae hl]
    rfl⟩

/-! ### Corollary 24.2 -/

theorem cor2 (hA : TheoremA1) : Cor2 := by
  intro C hC ρ hρ
  have h := hA C hC
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hle : (volume (⋃ v ∈ C, ball v (Real.sqrt 2))).toReal ≤
      (volume (convexHull ℝ (C : Set V3) + ball (0 : V3) ρ)).toReal := by
    have hb : Bornology.IsBounded (convexHull ℝ (C : Set V3) + ball (0 : V3) ρ) :=
      ((isBounded_convexHull.2 C.finite_toSet.isBounded)).add isBounded_ball
    refine ENNReal.toReal_mono hb.measure_lt_top.ne (measure_mono ?_)
    refine iUnion₂_subset fun v hv y hy => ?_
    refine Set.mem_add.2 ⟨v, subset_convexHull ℝ _ hv, y - v, ?_, by abel⟩
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact (mem_ball.1 hy).trans_le hρ
  rw [vol_ball _ zero_le_one, ← const_eq]
  refine div_le_of_le_mul₀ ENNReal.toReal_nonneg (by positivity) ?_
  have := h.trans hle
  calc (C.card : ℝ) * (4 * Real.pi / 3 * 1 ^ 3)
      = 4 * Real.pi / 3 / (4 * Real.sqrt 2) * (4 * Real.sqrt 2 * C.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-! ### Corollary E for balls of any radius -/

theorem corollaryE (h1 : CorollaryE1) : CorollaryE := by
  classical
  intro r hr S hS hV
  have hr' : r⁻¹ ≠ 0 := (inv_pos.2 hr).ne'
  let f : V3 ↪ V3 := ⟨fun x => r⁻¹ • x, smul_right_injective _ hr'⟩
  have hd : ∀ x y, dist (f x) (f y) = dist x y / r := fun x y => by
    change dist (r⁻¹ • x) (r⁻¹ • y) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
  have hsep : Separated ((S.map f : Finset V3) : Set V3) := by
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have := hV hx hy fun h => hne (by rw [h])
    change 2 ≤ dist (f x) (f y)
    rwa [hd, le_div_iff₀ hr]
  have h := h1 (S.map f) (hS.map) hsep
  rw [Finset.card_map] at h
  have hp : touchingPairsR r S ≤ touchingPairs (S.map f) := by
    unfold touchingPairs touchingPairsR
    refine Finset.card_le_card_of_injOn (fun e => e.map f) ?_
      ((Finset.map_injective f).injOn)
    intro e he
    simp only [Finset.coe_filter, Finset.mem_powersetCard, mem_setOf_eq] at he ⊢
    obtain ⟨⟨hs, hc⟩, v, w, rfl, hvw⟩ := he
    refine ⟨⟨Finset.map_subset_map.2 hs, by rw [Finset.card_map, hc]⟩, f v, f w, ?_, ?_⟩
    · simp [Finset.map_insert]
    · rw [hd, hvw]; field_simp
  calc (touchingPairsR r S : ℝ) ≤ touchingPairs (S.map f) := by exact_mod_cast hp
    _ < _ := h

end Cons
end KeplerHand
