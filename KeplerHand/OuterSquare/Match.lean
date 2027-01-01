module

public import KeplerHand.OuterSquare.Match1
public import KeplerHand.OuterSquare.Match2
public import KeplerHand.OuterSquare.Match3

/-! Chapter 15: the numbers in `par` are those of `Ch9.face`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

theorem match_par (x y z : Lab) (h : IsFace x y z) :
    Match (face x y z) (par x y z).scale.toReal := by
  cases x <;> cases y <;> cases z <;> first
    | exact absurd h (by decide)
    | exact match_ACX
    | exact match_AXC
    | exact match_CAX
    | exact match_CXA
    | exact match_XAC
    | exact match_XCA
    | exact match_ABC
    | exact match_ACB
    | exact match_BAC
    | exact match_BCA
    | exact match_CAB
    | exact match_CBA
    | exact match_ABE
    | exact match_AEB
    | exact match_BAE
    | exact match_BEA
    | exact match_EAB
    | exact match_EBA
    | exact match_BBC
    | exact match_BCB
    | exact match_CBB
    | exact match_BDE
    | exact match_BED
    | exact match_DBE
    | exact match_DEB
    | exact match_EBD
    | exact match_EDB
    | exact match_BBD
    | exact match_BDB
    | exact match_DBB
    | exact match_DDE
    | exact match_DED
    | exact match_EDD

end OuterSq
end KeplerHand
