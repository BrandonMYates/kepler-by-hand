module

public import KeplerHand.Cons.Equality

/-! The remark after Theorem 24.3: "Removing one ball from a Barlow packing does not change its density, so in (b)
and (c) exceptional centers cannot be avoided." -/

@[expose] public section

open MeasureTheory Metric Filter Topology
namespace KeplerHand.Cons.Equal

/-- the density is the limit of `cnt / R³` -/
theorem hasDensity_iff {V : Set V3} (hV : Separated V) (δ : ℝ) :
    HasDensity V δ ↔ Tendsto (fun R => cnt V 0 R / R ^ 3) atTop (𝓝 δ) := by
  have h : Tendsto (fun R => frac V 0 R - cnt V 0 R / R ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop 27)
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact frac_cnt hV 0 hR
  constructor
  · intro hd; simpa using Tendsto.sub hd h
  · intro hc
    have := h.add hc
    simp only [sub_add_cancel, zero_add] at this
    exact this

theorem cnt_remove {V : Set V3} (hV : Separated V) (v x : V3) (R : ℝ) :
    cnt V x R - 1 ≤ cnt (V \ {v}) x R ∧ cnt (V \ {v}) x R ≤ cnt V x R := by
  have hf := fin_ball hV x R
  have e : (V \ {v}) ∩ ball x R = (V ∩ ball x R) \ {v} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  unfold cnt
  rw [e]
  refine ⟨?_, Nat.cast_le.2 (Set.ncard_le_ncard Set.sdiff_subset hf)⟩
  have := Set.ncard_le_ncard_sdiff_add_ncard (V ∩ ball x R) {v}
  rw [Set.ncard_singleton] at this
  have : ((V ∩ ball x R).ncard : ℝ) ≤ ((V ∩ ball x R) \ {v}).ncard + 1 := by exact_mod_cast this
  linarith

/-- removing one ball does not change the density of any packing -/
theorem density_remove {V : Set V3} (hV : Separated V) (v : V3) {δ : ℝ} (hd : HasDensity V δ) :
    HasDensity (V \ {v}) δ := by
  rw [hasDensity_iff (hV.mono Set.sdiff_subset)]
  rw [hasDensity_iff hV] at hd
  have t : Tendsto (fun R : ℝ => 1 / R ^ 3) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num)).const_div_atTop 1
  have h1 := hd.sub t
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hd ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with R hR
  · rw [← sub_div]; exact div_le_div_of_nonneg_right (cnt_remove hV v 0 R).1 (by positivity)
  · exact div_le_div_of_nonneg_right (cnt_remove hV v 0 R).2 (by positivity)

/-- the packing without one ball has density `π/√18` and is no longer a Barlow packing -/
theorem barlow_remove {V : Set V3} (hB : IsBarlow V) {v : V3} (hv : v ∈ V) :
    HasDensity (V \ {v}) (Real.pi / Real.sqrt 18) ∧ ¬ IsBarlow (V \ {v}) := by
  obtain ⟨hV, h12, -⟩ := barlowFacts V hB
  refine ⟨density_remove hV v (barlowDensity V hB).1, fun h => ?_⟩
  obtain ⟨w, hw, hvw⟩ : (touching V v).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [h12 v hv]; norm_num
  have hwv : w ≠ v := fun e => by rw [e, dist_self] at hvw; norm_num at hvw
  have h1 := (barlowFacts _ h).2.1 w ⟨hw, hwv⟩
  have h2 : touching V w = insert v (touching (V \ {v}) w) := by
    ext u
    by_cases e : u = v
    · subst e
      exact ⟨fun _ => .inl rfl, fun _ => ⟨hv, by rw [dist_comm]; exact hvw⟩⟩
    · constructor
      · rintro ⟨a, c⟩; exact .inr ⟨⟨a, e⟩, c⟩
      · rintro (a | ⟨a, c⟩)
        · exact absurd a e
        · exact ⟨a.1, c⟩
  have h3 := h12 w hw
  rw [h2, Set.ncard_insert_of_notMem (fun a : v ∈ touching (V \ {v}) w => a.1.2 rfl)
    (Set.finite_of_ncard_ne_zero (by rw [h1]; norm_num)), h1] at h3
  norm_num at h3

end KeplerHand.Cons.Equal
