module

public import KeplerHand.Ch9Long.Deriv
public import KeplerHand.Numerics.Tactic

/-! Chapter 9, section 9: the common table of angle and edge data, blocks OA, OB. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long
set_option linter.unusedSimpArgs false

theorem low30 : Low (fun f => dev 0 0 0 f + mixInc 0 0.065 0 0 f) ![163406 / 1000000, 430409 / 1000000, 670250 / 1000000, 991988 / 1000000] := by
  refine ⟨_, (dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix0_deriv _ _ _ _ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low31 : Low (fun f => dev 1 0 0 f + mixInc 1 0.065 1.5 0 f) ![(-132807) / 1000000, (-222063) / 1000000, (-315577) / 1000000, (-505381) / 1000000] := by
  refine ⟨_, (dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low32 : Low (fun f => dev 2 0 0 f + mixInc 1 0.065 (-0.5) 1 f) ![(-25562) / 1000000, (-144009) / 1000000, (-253398) / 1000000, (-461379) / 1000000] := by
  refine ⟨_, (dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low40 : Low (fun f => dev 0 0 0 f + mixInc 0 0.13 0 0 f) ![198425 / 1000000, 457802 / 1000000, 693662 / 1000000, 1012929 / 1000000] := by
  refine ⟨_, (dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix0_deriv _ _ _ _ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low41 : Low (fun f => dev 1 0 0 f + mixInc 1 0.13 0.5 0.5 f) ![(-114203) / 1000000, (-221395) / 1000000, (-327495) / 1000000, (-528844) / 1000000] := by
  refine ⟨_, (dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low42 : Low (fun f => dev 2 0 0 f + mixInc 1 0.13 0.5 0.5 f) ![(-114203) / 1000000, (-221395) / 1000000, (-327495) / 1000000, (-528844) / 1000000] := by
  refine ⟨_, (dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_)).add (mix1_deriv _ _ _ _ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

end KeplerHand.Ch9.LongCheck
