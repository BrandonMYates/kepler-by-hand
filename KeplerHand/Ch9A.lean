module

public import KeplerHand.Ch9A.Sum
public import KeplerHand.Ch9A.Split
public import KeplerHand.Ch9A.Pentagon
public import KeplerHand.ThreeRows
public import KeplerHand.Ch18Mixed

/-! Chapter 9: `ExcessTwoImpossible` from the graph lemma of Appendix A of Chapter 2 and the
regional estimates of sections 7, 8 and 9. -/

@[expose] public section

namespace KeplerHand.Ch9

/-- The graph comes from the ring construction of section 1 (`Ch9A/Pentagon.lean`). -/
theorem excessTwoImpossible_of_scores (hG : TwoGapsNonneg) (hS : ShortScore)
    (hN : NearScore) (hL : LongScore) : ExcessTwoImpossible :=
  summation excessTwoIso_of_ring (score3 shortFaces hG hS hN hL KeplerHand.Ch18.longRange)

/-- The same with the graph lemma as an argument, which is proved and no longer needed. -/
theorem excessTwoImpossible_of_regions (_ : AppA13) (hG : TwoGapsNonneg) (hS : ShortScore)
    (hN : NearScore) (hL : LongScore) : ExcessTwoImpossible :=
  excessTwoImpossible_of_scores hG hS hN hL

end KeplerHand.Ch9
