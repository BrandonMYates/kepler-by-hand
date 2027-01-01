module

public import KeplerHand.Ch4A.HighEdge
public import KeplerHand.Ch4A.Immediate
public import KeplerHand.Ch4A.TwoSevens
public import KeplerHand.Ch4A.OneDefect
public import KeplerHand.Ch4A.FourFours
public import KeplerHand.Ch4A.Pentagon
public import KeplerHand.Ch4A.SmallDisksFive

/-! Chapter 4 through "Five units of excess", assembled. -/

@[expose] public section

namespace KeplerHand
open Ch4A

theorem Ch4A.noTwoSevens' (hA : AstarBounds) (hP : PiBounds) (hT : Ch2.TriangleIneq)
    (hS : Supported.S1) (hG : SuppAngle) : NoTwoSevens := noTwoSevens hA hP hT hS hG

/-- The degree excess is at most four. -/
theorem excessLeFour (hA : AstarBounds) (hP : PiBounds) (h5 : Ch2.Sum5)
    (hT : Ch2.TriangleIneq) (hS : Supported.S1) (hG : SuppAngle) (h2 : ExcessGeTwo)
    (hE : ExcessTwoIso) (hR : ExcessThreeRings) : ExcessLeFour := by
  intro p T hp hH hu
  have h1 := excessLeFive hA hP h5 p T hp hH hu
  have hI := noIndepThreeHull hA hP h5
  have h7 := degLeSeven hI
  by_contra hc
  have h7' := h7 p T hp hH hu
  rcases excessFive_cases h2 hE hR (excessFiveNoThree excessFiveFlag pentagonGood) (T := T)
      (by omega) h7' (noTwoSevens hA hP hT hS hG p T hp hH hu) (hI p T hp hH hu) with
    ⟨S, hs, hg⟩ | ⟨S, a, b, hs, hZ⟩
  · exact noGoodSet hA hP (newS hS) h7 p T hp hH hu S hs hg
  · exact absurd hZ (not_le.2 (oneDefect hA hP hS hp hH hu h7' hs))

end KeplerHand
