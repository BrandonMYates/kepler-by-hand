module

public import KeplerHand.OuterSquare.Data

/-! Chapter 15: the numbers in `par` are those of `Ch9.face`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

theorem match_BED : Match (face .B .E .D) (par .B .E .D).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_DBE : Match (face .D .B .E) (par .D .B .E).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_DEB : Match (face .D .E .B) (par .D .E .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_EBD : Match (face .E .B .D) (par .E .B .D).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_EDB : Match (face .E .D .B) (par .E .D .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BBD : Match (face .B .B .D) (par .B .B .D).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_BDB : Match (face .B .D .B) (par .B .D .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_DBB : Match (face .D .B .B) (par .D .B .B).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_DDE : Match (face .D .D .E) (par .D .D .E).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_DED : Match (face .D .E .D) (par .D .E .D).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]
theorem match_EDD : Match (face .E .D .D) (par .E .D .D).scale.toReal := by
  constructor <;> norm_num [face, par, SqP.scale, SqP.toReal, vert, cT, price, price₀, edge, edge₀]

end OuterSq
end KeplerHand
