module

public import KeplerHand.ThreeRows.Faces
public import KeplerHand.Trig

/-! Part Ch10, complete: the motion of Chapter 10 and Section 6 of Chapter 9. -/

@[expose] public section

namespace KeplerHand

theorem ThreeRows.motion : ThreeRows.Motion :=
  ThreeRows.motion_of_trig height63 gramThreeRows sgnArctan

theorem Ch9.shortFaces : Ch9.ShortFaces :=
  Ch9.shortFaces_of_trig height63 gramThreeRows sgnArctan

end KeplerHand
