module

public import KeplerHand.OuterSquare.Data

/-! Chapter 15: the numbers in `par` are those of `Ch9.face`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

theorem match_CBA : Match (face .C .B .A) (par .C .B .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_ABE : Match (face .A .B .E) (par .A .B .E).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_AEB : Match (face .A .E .B) (par .A .E .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BAE : Match (face .B .A .E) (par .B .A .E).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BEA : Match (face .B .E .A) (par .B .E .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_EAB : Match (face .E .A .B) (par .E .A .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_EBA : Match (face .E .B .A) (par .E .B .A).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BBC : Match (face .B .B .C) (par .B .B .C).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BCB : Match (face .B .C .B) (par .B .C .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_CBB : Match (face .C .B .B) (par .C .B .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BDE : Match (face .B .D .E) (par .B .D .E).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]

end OuterSq
end KeplerHand
