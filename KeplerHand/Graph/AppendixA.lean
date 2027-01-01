module

public import KeplerHand.Graph.Four14
public import KeplerHand.Graph.NoSep
public import KeplerHand.Graph.Degrees
public import KeplerHand.Graph.Three
public import KeplerHand.Ch5.AdjFour
public import KeplerHand.Ch9A.Pentagon

/-! Appendix A of Chapter 2, without hypotheses. -/

@[expose] public section

namespace KeplerHand
open SphereTri

theorem noAdj4 : SphereTri.Four14.NoAdj4 := fun T h4 hz =>
  noAdjFour 13 (.inr rfl) noSepTriangle (fun T hT _ _ _ _ hac hbd h1 h2 h3 h5 h6 h7 =>
    fourCycle_two T (.inr rfl) hT.1 hT.2 h1 h2 h3 h5 hac hbd h6 h7) T ⟨h4, hz⟩

theorem appA14Four' : AppA14Four := appA14Four appA13 sevenDisk noSepTriangle noAdj4
theorem excessGeTwo : ExcessGeTwo := fun T => (appA13 T).1
theorem excessTwoIso : ExcessTwoIso := excessTwoIso_of_ring

end KeplerHand
