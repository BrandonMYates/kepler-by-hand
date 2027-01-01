module

public import KeplerHand.LegendreInt

/-! Chapter 1: the Legendre matrices are positive semidefinite. The proof is the integral argument
of the paper, for every degree, in `LegendreInt1.lean`, `LegendreInt2.lean`, `LegendreInt.lean`
(`LegendreInt.legendrePSD_all`). -/

@[expose] public section

namespace KeplerHand

/-- The contract with the harmonic bound. -/
theorem legendrePSD : LegendrePSD := LegendreInt.legendrePSD_int

end KeplerHand
