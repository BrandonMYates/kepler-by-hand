module

public import KeplerHand.Ch9Long.Deriv
public import KeplerHand.Numerics.Tactic

/-! Chapter 9, section 9: the common table of angle and edge data, blocks for the edge. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long
set_option linter.unusedSimpArgs false

theorem low03 : Low (edgeU 0 0) ![0 / 1000000, (-7909) / 1000000, (-60608) / 1000000, 89786 / 1000000] := by
  refine ⟨_, edgeU_deriv _ _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem low13 : Low (fun f => √(1 - (0.13 / 0.87) ^ 2) * edgeU 1 0 f + 0.13 ^ 2 / 2 * edgeU 0 0 f) ![0 / 1000000, (-5349) / 1000000, (-34680) / 1000000, 103376 / 1000000] := by
  refine ⟨_, ((edgeU_deriv _ _ _ ?_).const_mul _).add ((edgeU_deriv _ _ _ ?_).const_mul _), ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem low23 : Low (edgeU 0 1) ![0 / 1000000, (-3271) / 1000000, (-12555) / 1000000, 109750 / 1000000] := by
  refine ⟨_, edgeU_deriv _ _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem low33 : Low (edgeMix 0.065) ![0 / 1000000, (-6435) / 1000000, (-46233) / 1000000, 97539 / 1000000] := by
  refine ⟨_, edgeMix_deriv _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

theorem low43 : Low (edgeMix 0.13) ![0 / 1000000, (-4961) / 1000000, (-31858) / 1000000, 105292 / 1000000] := by
  refine ⟨_, edgeMix_deriv _ _ ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals first | num_bound | norm_num

end KeplerHand.Ch9.LongCheck
