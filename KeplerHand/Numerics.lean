module

public import KeplerHand.Contracts.Numerics
public import KeplerHand.Numerics.Tactic

/-! Enclosures of the constants of the paper. For anything else use `num_bound`. -/

@[expose] public section

namespace KeplerHand

lemma Astar_gt : 1.23095941734077 < Astar := by num_bound
lemma Astar_lt : Astar < 1.23095941734078 := by num_bound
lemma pi_gt : 3.14159265358979 < Real.pi := by num_bound
lemma pi_lt : Real.pi < 3.14159265358980 := by num_bound
lemma sqrt_two_gt : 1.41421356237309 < Real.sqrt 2 := by num_bound
lemma sqrt_two_lt : Real.sqrt 2 < 1.41421356237310 := by num_bound

lemma cos_Astar : Real.cos Astar = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
lemma sin_Astar : Real.sin Astar = 2 * Real.sqrt 2 / 3 := by
  rw [Astar, Real.sin_arccos, show (1 : ℝ) - (1 / 3) ^ 2 = 2 * (2 / 3) ^ 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

lemma Ggap_gt : 0.128388220475 < Ggap := by num_bound
lemma Ggap_lt : Ggap < 0.128388220476 := by num_bound
lemma Y3_gt : (-2.590307055158) < Y 3 := by num_bound
lemma Y3_lt : Y 3 < (-2.590307055157) := by num_bound
lemma Y4_gt : (-1.359347637817) < Y 4 := by num_bound
lemma Y4_lt : Y 4 < (-1.359347637816) := by num_bound
lemma Y5_gt : (-0.128388220476) < Y 5 := by num_bound
lemma Y5_lt : Y 5 < (-0.128388220475) := by num_bound
lemma Y6_gt : 1.102571196865 < Y 6 := by num_bound
lemma Y6_lt : Y 6 < 1.102571196866 := by num_bound
lemma Y7_gt : 2.333530614205 < Y 7 := by num_bound
lemma Y7_lt : Y 7 < 2.333530614206 := by num_bound
lemma Y8_gt : 3.564490031546 < Y 8 := by num_bound
lemma Y8_lt : Y 8 < 3.564490031547 := by num_bound
lemma B12_gt : (-1.540658645709) < B 12 := by num_bound
lemma B12_lt : B 12 < (-1.540658645708) := by num_bound
lemma B13_gt : (-0.438087448844) < B 13 := by num_bound
lemma B13_lt : B 13 < (-0.438087448843) := by num_bound
lemma B14_gt : 0.664483748021 < B 14 := by num_bound
lemma B14_lt : B 14 < 0.664483748022 := by num_bound
lemma B15_gt : 1.767054944886 < B 15 := by num_bound
lemma B15_lt : B 15 < 1.767054944887 := by num_bound

theorem astarBounds : AstarBounds := ⟨Astar_gt, Astar_lt⟩
theorem piBounds : PiBounds := ⟨pi_gt, pi_lt⟩
theorem sqrtTwoBounds : SqrtTwoBounds := ⟨sqrt_two_gt, sqrt_two_lt⟩
theorem ggapBounds : GgapBounds := ⟨Ggap_gt, Ggap_lt⟩

end KeplerHand
