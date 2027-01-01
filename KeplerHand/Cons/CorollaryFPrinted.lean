module

public import KeplerHand.Cons.IntroMain

/-! Corollary F in the wording of the paper, with `δ` and `R₀` for given `L` and `ε`. It is deduced from the
statement `CorollaryF` for sequences of packings, by the contradiction argument printed in Section 24.6. -/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
namespace KeplerHand
namespace Cons

/-- The first sentence of Corollary F, as printed. The balls of the packing fill at least the fraction
`π/√18 - δ` of the ball `B = B_R(x)`; the exceptional centers `v` in `B` are those whose surroundings `V - v`
are not within `ε` of a Barlow packing in the distance `d_L`. -/
def CorollaryFNear : Prop := ∀ L > 0, ∀ ε > 0, ∃ δ > 0, ∃ R₀ : ℝ, ∀ V : Set V3, Separated V →
  ∀ (x : V3) (R : ℝ), R₀ ≤ R → Real.pi / Real.sqrt 18 - δ ≤ frac V x R →
  (({v ∈ V ∩ ball x R | ¬ ∃ W, IsBarlow W ∧ dL L (shift V v) W < ε}).ncard : ℝ) ≤
    ε * ((V ∩ ball x R).ncard : ℝ)
/-- **Corollary F**, both sentences, as printed. -/
def CorollaryFPrinted : Prop := CorollaryFNear ∧ EqualityA

theorem corollaryF_near (hA : TheoremA1) (hF : CorollaryF) : CorollaryFNear := by
  intro L hL ε hε
  have hseq := fun V x R hV hR hf => hF.2 V x R hV hR hf L hL ε hε
  -- a name for the number of exceptional centers
  obtain ⟨N, hN⟩ : ∃ N : Set V3 → V3 → ℝ → ℝ, ∀ V x R, N V x R =
      ({v ∈ V ∩ ball x R | ¬ ∃ W, IsBarlow W ∧ dL L (shift V v) W < ε}).ncard := ⟨_, fun _ _ _ => rfl⟩
  have hN0 : ∀ V x R, V ∩ ball x R = ∅ → N V x R = 0 := fun V x R h => by rw [hN, h]; simp
  simp only [← hN] at hseq ⊢
  by_contra hc
  push Not at hc
  have hj : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose V hV x R hR hf hbad using fun j : ℕ => hc _ (hj j) ((j : ℝ) + 1)
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans (hR j))
      tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun j : ℕ => Real.pi / Real.sqrt 18 - 1 / ((j : ℝ) + 1)) atTop
      (𝓝 (Real.pi / Real.sqrt 18)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (Real.pi / Real.sqrt 18)
  have hup := (Density.tendsto_ratio (Real.pi / Real.sqrt 18) (1 + Real.sqrt 2)).comp hRt
  have hfr : Tendsto (fun j => frac (V j) (x j) (R j)) atTop (𝓝 (Real.pi / Real.sqrt 18)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup hf fun j => ?_
    have : (0 : ℝ) < R j := lt_of_lt_of_le (by positivity) (hR j)
    exact frac_le hA (hV j) (x j) this
  obtain ⟨j, hlt⟩ := ((hseq V x R hV hRt hfr).eventually_lt_const hε).exists
  have hb := hbad j
  rcases (Nat.cast_nonneg (α := ℝ) (V j ∩ ball (x j) (R j)).ncard).eq_or_lt with h0 | h0
  · have hz : (V j ∩ ball (x j) (R j)) = ∅ :=
      (Set.ncard_eq_zero (fin_ball (hV j) (x j) (R j))).1 (by exact_mod_cast h0.symm)
    rw [hN0 _ _ _ hz, ← h0, mul_zero] at hb
    exact lt_irrefl _ hb
  · rw [div_lt_iff₀ h0] at hlt
    exact absurd hlt (not_lt.2 hb.le)

theorem corollaryF_printed : CorollaryFPrinted :=
  ⟨corollaryF_near allStatements_main.theoremA1 allStatements_main.corollaryF,
    allStatements_main.corollaryF.1⟩

end Cons
end KeplerHand
