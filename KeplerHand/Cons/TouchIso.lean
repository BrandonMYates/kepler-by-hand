module

public import KeplerHand.Cons.Touch
public import KeplerHand.Cons.Isoperimetric

/-! Corollary E with the isoperimetric inequality put in. -/

@[expose] public section

namespace KeplerHand.Cons

/-- `36 π |W|² ≤ |∂W|³` for the boundary area of Contracts/ConsArea.lean, in the root form -/
theorem iso_boundaryArea {S : Finset V3} (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    (36 * Real.pi) ^ (1 / 3 : ℝ) * MeasureTheory.volume.real (ballUnion S r) ^ (2 / 3 : ℝ)
      ≤ boundaryArea S r :=
  Iso.isoBalls' S hS r hr _ (hasDerivWithinAt_volume S hr)

theorem corollaryE1_of_exposed (h13 : ThirteenBound) (hF : FiniteUnion) (hE : ExposedArea) :
    CorollaryE1 := corollaryE1_of h13 hF hE Iso.isoBalls'

end KeplerHand.Cons
