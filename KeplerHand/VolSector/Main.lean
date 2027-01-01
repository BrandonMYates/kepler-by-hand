module

public import KeplerHand.VolSector.Assembly
public import KeplerHand.VolSector.Flat

/-! VolSector: Chapter 23, sections 3 and 4. -/

@[expose] public section

namespace KeplerHand.Vol

theorem volSector : VolSectorThm :=
  volSector_of_flat signFlat qFlat hFlat sFlat g₀Concave ttConvex

end KeplerHand.Vol
