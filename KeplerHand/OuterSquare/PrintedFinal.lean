module

public import KeplerHand.OuterSquare.Printed
public import KeplerHand.Ch13
public import KeplerHand.MixedSquare
public import KeplerHand.Trig

/-! Section 15: the statements of `OuterSquare/Printed.lean` which quote Sections 12, 13 and 14, with
these sections' theorems inserted, so that no hypothesis is left. -/

@[expose] public section

namespace KeplerHand
namespace OuterSquarePrinted
open Ch9 OuterSq

/-- `Q_u` is below the value at the origin -/
theorem Qu_le' (p : SqP ℝ) (h : Nn p) (e : Bool) : Qu p e ≤ Rstar p (uu e) 0 0 :=
  Qu_le ch13_axisStart p h e
/-- "Their binomial mean bounds the increment below." -/
theorem X_mean_le' (p : SqP ℝ) (h : Nn p) (e : Bool) (i : Fin 2) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ q ∈ Finset.range 3, bin x q * X p e i q ≤ inc p (uu e) i (mm * x) :=
  X_mean_le (ch13_axisTable angDeriv) p h e i x x0 x1
/-- "Section 12 already bounds the mixed increment." -/
theorem mixed_bound' (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    (1 - l) * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p false i j)
      + l * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p true i j)
      ≤ mixInc p (hh * l) (mm * x) (mm * y) :=
  mixed_bound (MixedSquare.mixedSquareBound angDeriv) p h x y l x0 x1 y0 y1 l0 l1
/-- the mean of the cost bounds the three normalized chord errors -/
theorem cost_bounds_full (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 < l) (l1 : l < 1) :
    chordJ (fun u => Rstar p u 0 0) l + chordJ (fun u => inc p u 0 (mm * x)) l
      + chordJ (fun u => inc p u 1 (mm * y)) l
      ≤ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * epq p i j :=
  cost_bounds (ch14_liftTable angDeriv) p h x y l x0 x1 y0 y1 l0 l1
/-- "Thus the score dominates the mean of `(1-λ)a + λb - λ(1-λ)e`", for each of the 33 orders. -/
theorem score_dominates' (a b c : Lab) (hf : IsFace a b c) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j *
      ((1 - l) * Z (nums a b c).toReal false i j + l * Z (nums a b c).toReal true i j
        - l * (1 - l) * epq (nums a b c).toReal i j) ≤
      score (face a b c) (sqDots (mm * x + kk) (mm * y + kk) (hh * l)) (sqLift (hh * l)) :=
  score_dominates (ch13_axisTable angDeriv) ch13_axisStart (ch14_liftTable angDeriv)
    (MixedSquare.mixedSquareBound angDeriv) a b c hf x y l x0 x1 y0 y1 l0 l1
/-- "The estimates of Sections 12 to 14 now combine to the inequality on the outer square." -/
theorem outer_square : OuterSquareNonneg :=
  outerSquareNonneg (ch13_axisTable angDeriv) ch13_axisStart (ch14_liftTable angDeriv)
    (MixedSquare.mixedSquareBound angDeriv) ggapBounds

end OuterSquarePrinted
end KeplerHand
