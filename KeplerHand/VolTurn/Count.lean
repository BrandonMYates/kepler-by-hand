module

public import Mathlib

/-! Chapter 23, section 5: the case split of the proof of Theorem signs (b), by the numbers
`q h s a₂ a₃` of full sectors of the five kinds. `δ` is the total angle of the gaps, `G` the sum of
all charges, `ρ = 0.00815`. The hypotheses are the rows of the tables, summed over the turn. -/

@[expose] public section

namespace KeplerHand.Vol

theorem count_cases (q h s a₂ a₃ : ℕ) (δ G : ℝ) (gap : Prop)
    (hδ : 0 ≤ δ) (hgap : gap → 0.67 < δ)
    -- a single `A` among the full sectors needs a gap (or is the only full sector)
    (hA : a₂ + a₃ = 1 → gap ∨ q + h + s = 0)
    -- first row of the table
    (R1 : -0.00556 * q + 0.00343 * h + 0.0172 * s + 0.0069 * a₂ + 0.0178 * a₃ + 0.00815 * δ ≤ G)
    -- second row
    (R2 : 0.029415 * q + 0.0504 * h + 0.0422 * s + 0.03729 * a₂ + 0.03455 * a₃
      + (0.025 + 0.00815) * δ ≤ G + 0.025 * (2 * Real.pi))
    -- `g + 0.05 θ` for `Q`
    (R3 : 0.06439 * q + (0.05 + 0.00815) * δ ≤ G + 0.05 * (2 * Real.pi))
    -- only `Q` and `H`, at most three
    (few : s = 0 → a₂ = 0 → a₃ = 0 → q + h ≤ 3 →
      0.00815 * (2 * Real.pi) - 0.017 * (q + h) ≤ G)
    -- four `Q` without a gap
    (four : q = 4 → h = 0 → s = 0 → a₂ = 0 → a₃ = 0 → ¬ gap → 0 ≤ G)
    -- the two cases of (tightest)
    (tight₁ : q = 4 → h = 0 → s = 0 → a₂ = 0 → a₃ = 0 → gap → 0.974 < δ)
    (tight₂ : q = 3 → h = 0 → s = 0 → a₂ = 1 → a₃ = 0 → gap →
      0.952 < δ ∨ -0.00556 * 3 + 0.0138 + 0.00815 * δ ≤ G)
    -- three `Q` and one `H` without a gap
    (last : q = 3 → h = 1 → s = 0 → a₂ = 0 → a₃ = 0 → ¬ gap → 0 ≤ G) : 0 ≤ G := by
  have pl := Real.pi_gt_d6
  have pu := Real.pi_lt_d6
  norm_num at pl pu
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have b0 : (0:ℝ) ≤ a₂ := Nat.cast_nonneg a₂
  have c0 : (0:ℝ) ≤ a₃ := Nat.cast_nonneg a₃
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  -- five or more `Q`
  by_cases q5 : 5 ≤ q
  · have : (5:ℝ) ≤ q := by exact_mod_cast q5
    linarith
  push Not at q5
  by_cases N5 : 5 ≤ q + h + s + a₂ + a₃
  · -- five or more full sectors
    have n5 : (5:ℝ) ≤ q + h + s + a₂ + a₃ := by exact_mod_cast N5
    by_cases q3 : q ≤ 3
    · have : (q:ℝ) ≤ 3 := by exact_mod_cast q3
      linarith
    obtain rfl : q = 4 := by omega
    push_cast at *
    by_cases hs : 1 ≤ h + s
    · have : (1:ℝ) ≤ h + s := by exact_mod_cast hs
      linarith
    by_cases ha : 2 ≤ a₂ + a₃
    · have : (2:ℝ) ≤ a₂ + a₃ := by exact_mod_cast ha
      linarith
    have a1 : (1:ℝ) ≤ a₂ + a₃ := by exact_mod_cast (by omega : 1 ≤ a₂ + a₃)
    have := hgap ((hA (by omega)).resolve_right (by omega))
    linarith
  by_cases N4 : q + h + s + a₂ + a₃ = 4
  · have n4 : (q:ℝ) + h + s + a₂ + a₃ = 4 := by exact_mod_cast N4
    by_cases q4 : q = 4
    · -- four `Q`
      have e : h = 0 ∧ s = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by omega
      by_cases g : gap
      · have := tight₁ q4 e.1 e.2.1 e.2.2.1 e.2.2.2 g
        rw [q4] at R3; push_cast at R3; linarith
      · exact four q4 e.1 e.2.1 e.2.2.1 e.2.2.2 g
    by_cases q3 : q = 3
    · have q3' : (q:ℝ) = 3 := by exact_mod_cast q3
      by_cases s1 : s = 1
      · have : (s:ℝ) = 1 := by exact_mod_cast s1
        linarith
      by_cases c1 : a₃ = 1
      · have : (a₃:ℝ) = 1 := by exact_mod_cast c1
        linarith
      by_cases h1 : h = 1
      · have h1' : (h:ℝ) = 1 := by exact_mod_cast h1
        by_cases g : gap
        · have := hgap g
          linarith
        · exact last q3 h1 (by omega) (by omega) (by omega) g
      have b1 : a₂ = 1 := by omega
      have b1' : (a₂:ℝ) = 1 := by exact_mod_cast b1
      have g : gap := (hA (by omega)).resolve_right (by omega)
      have := hgap g
      rcases tight₂ q3 (by omega) (by omega) b1 (by omega) g with t | t <;> linarith
    have q2 : (q:ℝ) ≤ 2 := by exact_mod_cast (by omega : q ≤ 2)
    by_cases g : gap
    · have := hgap g
      linarith
    by_cases q1 : q ≤ 1
    · have : (q:ℝ) ≤ 1 := by exact_mod_cast q1
      linarith
    by_cases ha : 2 ≤ a₂ + a₃
    · have : (2:ℝ) ≤ a₂ + a₃ := by exact_mod_cast ha
      linarith
    have : a₂ + a₃ = 0 := by
      by_contra hne
      rcases hA (by omega) with h' | h'
      · exact g h'
      · omega
    by_cases s1 : 1 ≤ s
    · have : (1:ℝ) ≤ s := by exact_mod_cast s1
      linarith
    have : (2:ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
    have : (q:ℝ) = 2 := by exact_mod_cast (by omega : q = 2)
    linarith
  -- at most three full sectors
  have N3 : q + h + s + a₂ + a₃ ≤ 3 := by omega
  by_cases s1 : 1 ≤ s
  · have : (1:ℝ) ≤ s := by exact_mod_cast s1
    have : (q:ℝ) ≤ 2 := by exact_mod_cast (by omega : q ≤ 2)
    linarith
  by_cases ha : a₂ + a₃ = 0
  · have := few (by omega) (by omega) (by omega) (by omega)
    have : (q:ℝ) + h ≤ 3 := by exact_mod_cast (by omega : q + h ≤ 3)
    linarith
  have a1 : (1:ℝ) ≤ a₂ + a₃ := by exact_mod_cast (by omega : 1 ≤ a₂ + a₃)
  by_cases ha2 : 2 ≤ a₂ + a₃
  · have : (q:ℝ) ≤ 1 := by exact_mod_cast (by omega : q ≤ 1)
    linarith
  rcases hA (by omega) with g | e
  · have := hgap g
    have : (q:ℝ) ≤ 2 := by exact_mod_cast (by omega : q ≤ 2)
    linarith
  · have : (q:ℝ) = 0 := by exact_mod_cast (by omega : q = 0)
    linarith

end KeplerHand.Vol
