module

public import KeplerHand.Main

/-! The opening theorem of Section 4, in one statement and without hypotheses beyond the printed
ones. "The triangulation of the projected directions" is any triangulation `T` with `IsHullTri p T`;
the covering argument gives one. -/

@[expose] public section

namespace KeplerHand
namespace Ch4A

/-- "The covering argument there applies by adding a fourteenth point": with `U ≤ .26` on thirteen
points the directions cover the sphere, and their hull has a triangulation. -/
theorem hull_exists (p : Fin 13 → V3) (hp : IsLocal p) (hU : U p ≤ 0.26) :
    Covers p ∧ ∃ T : SphereTri 13, IsHullTri p T := by
  have hc : Covers p := coverStep 13 p hp fun q hq => by
    have := main_fourteenBound q hq; linarith
  exact ⟨hc, hullTriExists 13 p hp hc⟩

/-- **The theorem of Section 4.** Let `1 ≤ |pᵢ| ≤ 1.26`, `|pᵢ - pⱼ| ≥ 1` for `i ≠ j`, and
`U = ∑ (|pᵢ| - 1) ≤ .26`. Then the directions have a triangulation, any such triangulation has
`∑ [dᵢ - 5]₊ ≤ 4`, and at equality only the two hexagons (F9) can occur. -/
theorem large_excess (p : Fin 13 → V3) (h1 : ∀ i, 1 ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1.26)
    (h2 : ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) (hU : ∑ i, (‖p i‖ - 1) ≤ 0.26) :
    (∃ T : SphereTri 13, IsHullTri p T) ∧ ∀ T : SphereTri 13, IsHullTri p T →
      ∑ i, (T.deg i - 5) ≤ 4 ∧
      (∑ i, (T.deg i - 5) = 4 → T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces) := by
  have hp : IsLocal p := ⟨fun i => (h1 i).1, fun i => (h1 i).2, fun i j h => by
    rw [dist_eq_norm]; exact h2 i j h⟩
  exact ⟨(hull_exists p hp hU).2, fun T hT =>
    ⟨main_excessLeFour p T hp hT hU, main_excessFour p T hp hT hU⟩⟩

end Ch4A
end KeplerHand
