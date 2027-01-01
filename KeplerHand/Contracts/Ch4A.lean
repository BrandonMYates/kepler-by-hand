module

public import KeplerHand.Contracts.Ch3A
public import KeplerHand.Contracts.Ch5
public import KeplerHand.Tri.Flag

/-! Contracts of part Ch4A: Chapter 4 through "Five units of excess".
Proved in `KeplerHand/Ch4A/`. -/

@[expose] public section

namespace KeplerHand

/-- "Immediate cases": `H ≥ 6` is excluded. -/
def ExcessLeFive : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → T.excess ≤ 5
/-- "Immediate cases": no independent set has excess three or more. -/
def NoIndepThreeHull : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → T.NoIndepThree
/-- The case of one vertex in the previous statement. -/
def DegLeSeven : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → ∀ v, T.deg v ≤ 7
/-- "Two sevens are impossible", adjacent or not. -/
def NoTwoSevens : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w

/-- A whole-number condition that is sufficient for the first two rows of the table for `Z(S)`; it
is not the rows themselves (those are `NewS`). The first alternative gives `Z(S) ≥ 4Y₆ + 5Y₅`, the
second `Z(S) ≥ 4Y₆ + 6Y₅`, see `Ch4A.noGoodSet`. Vertices of any degree may lie in `S`. -/
def SphereTri.GoodSum (T : SphereTri 13) (S : Finset (Fin 13)) : Prop :=
  5 * S.card + 4 ≤ ∑ v ∈ S, T.deg v ∧
    (46 * S.card + 27 ≤ 9 * ∑ v ∈ S, T.deg v ∨
      (S.card ≤ 10 ∧ (∀ v, T.deg v ≤ 6) ∧ ∀ v, 5 ≤ T.deg v → v ∈ S))
/-- No supported set of vertices has a large sum: the first two rows of the table for `Z(S)`.
The third row, with one defect, is `Ch4A.oneDefect`. -/
def NoGoodSet : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → ∀ S, IsSupported T S → ¬ T.GoodSum S

/-- Purely about graphs: the marking rule succeeds, at excess four or less, and at excess five
if some vertex has degree three. If no independent
set has excess three, there are not two sevens, and no high edge has two low opposites, there is
a supported set with all vertices of degree at least six and none of degree at most four. -/
def MarkedSet : Prop := ∀ T : SphereTri 13, T.excess ≤ 5 →
  (T.excess = 5 → ∃ v, T.deg v = 3) → T.NoIndepThree →
  (∀ v, T.deg v ≤ 7) → (∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) →
  (∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces → ({a, b, d} : Finset (Fin 13)) ∈ T.faces →
    c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b → 5 ≤ T.deg c ∨ 5 ≤ T.deg d) →
  ∃ S, IsSupported T S ∧ (∀ v, 6 ≤ T.deg v → v ∈ S) ∧ ∀ v ∈ S, 5 ≤ T.deg v

/-- "Small disks" at excess four: a separating triangle cuts off one vertex of degree three. -/
def ExcessFourSepThree : Prop := ∀ T : SphereTri 13, T.excess = 4 → T.SepThree

/-- "Five units of excess": the first half of the theorem of Chapter 4. -/
def ExcessLeFour : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → T.excess ≤ 4

end KeplerHand
