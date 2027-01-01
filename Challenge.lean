module

public import Mathlib

/-!
# The Kepler conjecture: the statements

Two forms of the theorem that no packing of equal balls in space is denser than the face-centered cubic
packing.

* `KeplerStatement.integer_packings_in_a_box` is about natural numbers only. It is Statement 2.1 of
  "Linchpin Theorems" (hexagon:2610.00289v1, 2026), which explains why it is equivalent to the Kepler
  conjecture. It mentions no density, volume, limit or real number.
* `kepler_conjecture` is the usual statement: the supremum of the densities of all packings of unit balls
  in ℝ³ is `π / √18`. Its definitions are those of the lean-eval problem `kepler_conjecture`.

Everything needed to read the two statements is in this file and in Mathlib.
-/

@[expose] public section

/-! ## Points with natural number coordinates -/

namespace KeplerStatement

/-- The distance `|a - b|` of two natural numbers. Subtraction of natural numbers stops at zero, so one
of the two terms is zero and the other is the distance. -/
def adiff (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The square of the Euclidean distance of two points of `ℕ³`. -/
def d (x y : Fin 3 → ℕ) : ℕ := ∑ i, adiff (x i) (y i) ^ 2

/-- **Integer packings in a box.** Let `m ≥ 1` and `n ≥ 0` be integers and let `S` be a set of points of
`{0, …, mn}³` such that two points of `S` with `d x y < 4m²` are always equal. Then
`32 (#S)² ≤ (n + 2)⁶`.

In other words, if the points of `S` are at distance at least `2m` from each other, there are at most
`(n + 2)³ / (4√2)` of them. A subset of the box is finite, so nothing is lost by taking `S` to be a
`Finset`. -/
theorem integer_packings_in_a_box (m n : ℕ) (hm : 1 ≤ m) (S : Finset (Fin 3 → ℕ))
    (hbox : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, d x y < 4 * m ^ 2 → x = y) :
    32 * S.card ^ 2 ≤ (n + 2) ^ 6 := by
  sorry

end KeplerStatement

/-! ## The density of packings of unit balls -/

namespace LeanEval
namespace Geometry
namespace KeplerConjectureProblem

open scoped ENNReal
open MeasureTheory Filter

/-- The model space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `X ⊆ ℝ^d` is the centre set of a **unit sphere packing**: the open
unit balls centred at the points of `X` are pairwise disjoint. -/
def IsPacking {d : ℕ} (X : Set (E d)) : Prop :=
  X.Pairwise (fun x y => Disjoint (Metric.ball x 1) (Metric.ball y 1))

/-- Fraction of the ball `B_R(0)` covered by the union of the unit
balls of the packing `X`. -/
noncomputable def coveredFraction {d : ℕ} (X : Set (E d)) (R : ℝ) : ℝ :=
  (volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R)).toReal /
    (volume (Metric.ball (0 : E d) R)).toReal

/-- Density of the packing `X`: `limsup_{R → ∞}` of the covered
fraction. -/
noncomputable def density {d : ℕ} (X : Set (E d)) : ℝ :=
  Filter.limsup (coveredFraction X) Filter.atTop

/-- Optimal unit-sphere-packing density in dimension `d`: the supremum
over all packings. -/
noncomputable def Δ (d : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ}

/-- **The Kepler conjecture.** The optimal density of a packing of unit balls in `ℝ³` is `π / √18`. The
face-centered cubic packing attains it. -/
theorem _root_.kepler_conjecture : Δ 3 = Real.pi / Real.sqrt 18 := by
  sorry

end KeplerConjectureProblem
end Geometry
end LeanEval
