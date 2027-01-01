module

public import KeplerHand.OuterSquare.Data

/-! Chapter 15: the numbers in `par` are those of `Ch9.face`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

theorem match_ACX : Match (face .A .C .X) (par .A .C .X).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_AXC : Match (face .A .X .C) (par .A .X .C).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_CAX : Match (face .C .A .X) (par .C .A .X).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_CXA : Match (face .C .X .A) (par .C .X .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_XAC : Match (face .X .A .C) (par .X .A .C).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_XCA : Match (face .X .C .A) (par .X .C .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_ABC : Match (face .A .B .C) (par .A .B .C).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_ACB : Match (face .A .C .B) (par .A .C .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BAC : Match (face .B .A .C) (par .B .A .C).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BCA : Match (face .B .C .A) (par .B .C .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_CAB : Match (face .C .A .B) (par .C .A .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]

end OuterSq
end KeplerHand
