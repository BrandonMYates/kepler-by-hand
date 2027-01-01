module

public import KeplerHand.Defs

/-! Section 24, proof of Corollary E: "the isoperimetric inequality". What part Iso exports.
The set is a finite union of equal balls. Its boundary area enters as the right derivative of the
volume in the radius (the outer Minkowski content of the union). -/

@[expose] public section

namespace KeplerHand.Iso
open MeasureTheory Real

/-- volume of the union of the closed balls of radius `ρ` about the points of `X` -/
noncomputable def ballsVol (X : Finset V3) (ρ : ℝ) : ℝ := volume.real (⋃ x ∈ X, Metric.closedBall x ρ)

/-- `36 π |W|² ≤ |∂W|³` -/
def IsoBalls : Prop := ∀ X : Finset V3, X.Nonempty → ∀ r : ℝ, 0 < r → ∀ S : ℝ,
  HasDerivWithinAt (ballsVol X) S (Set.Ici r) r → 36 * π * ballsVol X r ^ 2 ≤ S ^ 3

/-- `(36 π)^{1/3} |W|^{2/3} ≤ |∂W|`, as in the text -/
def IsoBalls' : Prop := ∀ X : Finset V3, X.Nonempty → ∀ r : ℝ, 0 < r → ∀ S : ℝ,
  HasDerivWithinAt (ballsVol X) S (Set.Ici r) r →
    (36 * π) ^ (1 / 3 : ℝ) * ballsVol X r ^ (2 / 3 : ℝ) ≤ S

end KeplerHand.Iso
