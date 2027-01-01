module

public import KeplerHand.Statements

/-! Area and boundary area for Section 24, "Touching pairs", and the statement that part Touch
takes from part Exposed. The isoperimetric inequality is in Contracts/Iso.lean. Owned by part Touch. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace KeplerHand
namespace Cons

/-- the area on the unit sphere of `ℝ³` (total mass `4π`), as Mathlib defines it by cones -/
noncomputable def sphereArea : Measure (sphere (0 : V3) 1) := (volume : Measure V3).toSphere

/-- the union of the closed balls of radius `r` about the points of `S` -/
noncomputable def ballUnion (S : Finset V3) (r : ℝ) : Set V3 := ⋃ v ∈ S, closedBall v r

/-- the directions `u` in which the point `v + r u` lies outside every other ball -/
noncomputable def exposed (S : Finset V3) (r : ℝ) (v : V3) : Set (sphere (0 : V3) 1) :=
  {u | ∀ w ∈ S, w ≠ v → r < dist (v + r • (u : V3)) w}

/-- the area of the boundary of the union of the balls: the sum of the areas of the exposed parts
of the spheres -/
noncomputable def boundaryArea (S : Finset V3) (r : ℝ) : ℝ :=
  r ^ 2 * ∑ v ∈ S, sphereArea.real (exposed S r v)

/-- Lemma 24.1, second half (part Exposed) -/
def ExposedArea : Prop := ∀ (d : ℕ) (w : Fin d → V3), d ≤ 11 → (∀ i, ‖w i‖ = 1) →
  (∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2) →
  sphereArea.real {u : sphere (0 : V3) 1 | ∀ i, ⟪(u : V3), w i⟫ < 0.63} < 2.2026 * (12 - d)

end Cons
end KeplerHand
