module

public import KeplerHand.Contracts.VolDefs

/-! Contract of part VolGap (Chapter 23, Section 2, "A gap costs volume"). Scalar statements.
Lengths are half-lengths (`k₁` and full lengths: `VolDefs`; `HCrit h` is `Crit (2h)`). Everything is proved in `KeplerHand/VolGap.lean`. -/

@[expose] public section

namespace KeplerHand
namespace Vol

/-- a critical half-length -/
def HCrit (h : ℝ) : Prop := 1.23175 ≤ h ∧ h ≤ 1.3254

/-- Type 2: score per unit of angle around the bond of half-length `x`. -/
noncomputable def scoreTwo (x : ℝ) : ℝ :=
  x * (2 - x ^ 2) / 3 - k₁ * (1 - x / Real.sqrt 2) + k₂ * Lfun x

/-- Type 3: the dihedral angle `θ` at the side of half-length `x`, when the base has
circumradius `r`. -/
noncomputable def gapAng (r x : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (2 - r ^ 2) / Real.sqrt (r ^ 2 - x ^ 2))
/-- Type 3: the solid angle `ω` of either piece at the side, at its base corner. -/
noncomputable def gapOmega (r x : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (2 - r ^ 2) / ((r + x) * (Real.sqrt 2 + r)))
/-- Type 3: the contribution `H p_x(r)` of one side to the score. -/
noncomputable def scoreSide (r x : ℝ) : ℝ :=
  x * Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (2 - r ^ 2) / 3 - k₁ * gapOmega r x
    + k₂ * Lfun x * gapAng r x

/-- Type 1, per unit of solid angle. -/
def GapOne : Prop := 0 < 2 * Real.sqrt 2 / 3 - k₁ / 2

/-- Type 2, per unit of angle. -/
def GapTwo : Prop := ∀ x, 1 ≤ x → x ≤ Real.sqrt 2 →
  0 ≤ scoreTwo x ∧ (HCrit x → 0.00815 ≤ scoreTwo x)

open Classical in
/-- Type 3. The base is an acute triangle with circumradius `r < √2`, angles `α, β, γ` and
half-sides `r sin α` etc., all at least `1`. The critical side is listed first;
the sum is symmetric. -/
def GapThree : Prop := ∀ r α β γ : ℝ, 0 < r → r < Real.sqrt 2 →
  0 < α → α < Real.pi / 2 → 0 < β → β < Real.pi / 2 → 0 < γ → γ < Real.pi / 2 →
  α + β + γ = Real.pi →
  1 ≤ r * Real.sin α → 1 ≤ r * Real.sin β → 1 ≤ r * Real.sin γ →
  let G := scoreSide r (r * Real.sin α) + scoreSide r (r * Real.sin β)
    + scoreSide r (r * Real.sin γ)
  (¬ HCrit (r * Real.sin α) → ¬ HCrit (r * Real.sin β) → ¬ HCrit (r * Real.sin γ) → 0 ≤ G) ∧
  (HCrit (r * Real.sin α) →
    0.00815 * gapAng r (r * Real.sin α) *
      (1 + (if HCrit (r * Real.sin β) then 1 else 0) + (if HCrit (r * Real.sin γ) then 1 else 0))
      ≤ G)

/-- Lemma "gap" of Chapter 23. -/
def GapLemma : Prop := GapOne ∧ GapTwo ∧ GapThree

end Vol
end KeplerHand
