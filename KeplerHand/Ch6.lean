module

public import KeplerHand.Ch6.Local
public import KeplerHand.Ch6.Hex

/-! Chapter 6 (Belt13.tex): neither hexagon of (F9) occurs with `U ≤ .26`. -/

@[expose] public section

namespace KeplerHand.Ch6

/-- **Chapter 6**, from the contracts of Chapters 2 and 3 and the Trig and Numerics parts. -/
theorem belt (hSum : Ch2.SphereSum) (hTri : Ch2.TriangleIneq) (hS1 : Supported.S1)
    (hTC : Supported.TwoContactsSuffice) (hF : Supported.FreeSideHHH6)
    (hdot : DotLeContact) (H : TrigFacts) : BeltImpossible :=
  beltImpossible hSum (beltLocal hTri hS1 hTC hF H) hdot H.dots H.astar

/-- With the classification of Chapter 4: excess four is impossible. -/
theorem excess_ne_four (hB : BeltImpossible) (h4 : ExcessFourHexagon) (p : Fin 13 → V3)
    (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) :
    T.excess ≠ 4 := fun h => hB p T hp hT hU (h4 p T hp hT hU h)

end KeplerHand.Ch6
