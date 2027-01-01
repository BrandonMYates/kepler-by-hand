module

public import KeplerHand.Ch9Long.Deriv
public import KeplerHand.Numerics.Tactic

/-! Chapter 9, section 9: the common table of angle and edge data, blocks O, A, B. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long
set_option linter.unusedSimpArgs false

theorem low00 : Low (dev 0 0 0) ![128388 / 1000000, 403015 / 1000000, 646838 / 1000000, 971048 / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low01 : Low (dev 1 0 0) ![(-44166) / 1000000, (-144677) / 1000000, (-241480) / 1000000, (-437916) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low02 : Low (dev 2 0 0) ![(-44166) / 1000000, (-144677) / 1000000, (-241480) / 1000000, (-437916) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low10 : Low (dev 0 1 0) ![202002 / 1000000, 466023 / 1000000, 704313 / 1000000, 1032710 / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low11 : Low (dev 1 1 0) ![(-229419) / 1000000, (-309750) / 1000000, (-399015) / 1000000, (-585601) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low12 : Low (dev 2 1 0) ![(-10377) / 1000000, (-147123) / 1000000, (-270012) / 1000000, (-495740) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low20 : Low (dev 0 0 1) ![322413 / 1000000, 572443 / 1000000, 801139 / 1000000, 1141874 / 1000000] := by
  refine ⟨_, dev0_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low21 : Low (dev 1 0 1) ![(-214522) / 1000000, (-328818) / 1000000, (-440211) / 1000000, (-660184) / 1000000] := by
  refine ⟨_, dev1_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

theorem low22 : Low (dev 2 0 1) ![(-214522) / 1000000, (-328818) / 1000000, (-440211) / 1000000, (-660184) / 1000000] := by
  refine ⟨_, dev2_deriv (triDotsOfLe _ _ _ ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_⟩ <;>
    simp only [dev, lt, lX, lY, mixInc, edgeU, edgeMix, Matrix.cons_val, Fin.isValue]
  all_goals num_bound

end KeplerHand.Ch9.LongCheck
