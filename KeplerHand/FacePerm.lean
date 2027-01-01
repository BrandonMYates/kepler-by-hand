module

public import KeplerHand.Contracts.Ch9Data
public import KeplerHand.Contracts.Trig

/-! The score (3) does not depend on the order in which the corners are listed. -/

@[expose] public section

namespace KeplerHand.Ch9

theorem price_swap (x y z : Lab) : price x z y = price x y z := max_comm _ _
theorem cT_rot (x y z : Lab) : cT y z x = cT x y z := by
  cases x <;> cases y <;> cases z <;> simp [cT]
theorem cT_swap (x y z : Lab) : cT y x z = cT x y z := by
  cases x <;> cases y <;> cases z <;> simp [cT]
theorem edge_swap0 (x y o : Lab) : edge y x o 0 = edge x y o 0 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap1 (x y o : Lab) : edge y x o 1 = edge x y o 1 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap2 (x y o : Lab) : edge y x o 2 = edge x y o 2 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap3 (x y o : Lab) : edge y x o 3 = edge x y o 3 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap4 (x y o : Lab) : edge y x o 4 = edge x y o 4 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap5 (x y o : Lab) : edge y x o 5 = edge x y o 6 := by
  cases x <;> cases y <;> first | rfl | (cases o <;> rfl)
theorem edge_swap6 (x y o : Lab) : edge y x o 6 = edge x y o 5 := (edge_swap5 y x o).symm

theorem isFace_rot {x y z : Lab} (h : IsFace x y z) : IsFace y z x := by
  revert h; cases x <;> cases y <;> cases z <;> decide
theorem isFace_swap {x y z : Lab} (h : IsFace x y z) : IsFace y x z := by
  revert h; cases x <;> cases y <;> cases z <;> decide

theorem score_rot (x y z : Lab) (t₀ t₁ t₂ u₀ u₁ u₂ : ℝ) :
    score (face y z x) ![t₁, t₂, t₀] ![u₁, u₂, u₀] = score (face x y z) ![t₀, t₁, t₂] ![u₀, u₁, u₂] := by
  have e : 2 * ((1 - t₁) * (1 - t₂) * (1 - t₀)) = 2 * ((1 - t₀) * (1 - t₁) * (1 - t₂)) := by ring
  simp only [score, scoreWith, Fin.sum_univ_three, face, del, edgeT, trans, cT_rot, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e]
  ring

theorem score_swap (x y z : Lab) (t₀ t₁ t₂ u₀ u₁ u₂ : ℝ) :
    score (face y x z) ![t₁, t₀, t₂] ![u₁, u₀, u₂] = score (face x y z) ![t₀, t₁, t₂] ![u₀, u₁, u₂] := by
  have e : 2 * ((1 - t₁) * (1 - t₀) * (1 - t₂)) = 2 * ((1 - t₀) * (1 - t₁) * (1 - t₂)) := by ring
  simp only [score, scoreWith, Fin.sum_univ_three, face, del, edgeT, trans, cT_swap, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e,
    ang_swap t₁ t₂ t₀, ang_swap t₀ t₁ t₂, ang_swap t₂ t₀ t₁, price_swap y z x, price_swap x y z,
    price_swap z x y, edge_swap0 z x y, edge_swap0 y z x, edge_swap0 x y z,
    edge_swap1 z x y, edge_swap1 y z x, edge_swap1 x y z, edge_swap2 z x y, edge_swap2 y z x,
    edge_swap2 x y z, edge_swap3 z x y, edge_swap3 y z x, edge_swap3 x y z, edge_swap4 z x y,
    edge_swap4 y z x, edge_swap4 x y z, edge_swap5 z x y, edge_swap5 y z x, edge_swap5 x y z,
    edge_swap6 z x y, edge_swap6 y z x, edge_swap6 x y z]
  ring

end KeplerHand.Ch9
