module

public import KeplerHand.VolSigns.Deficit
public import KeplerHand.VolSigns.Bridge
public import KeplerHand.VolSigns.Schlafli
public import KeplerHand.VolSigns.Score

/-! Chapter 23, Section 1, assembled: formula (V) from the two signs (`SignA4`, `TurnSign`), Lemma gap and the cells. -/

@[expose] public section

namespace KeplerHand.Vol

theorem volumeDeficit_of_signs (hA : SignA4) (hG : GapLemma) (hT : TurnSign) (hC : CellsExist) :
    VolumeDeficit :=
  deficitOfSigns hA (gapBounds_of_gapLemma hG) hT hC

end KeplerHand.Vol
