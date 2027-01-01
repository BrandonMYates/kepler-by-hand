module

public import KeplerHand.Defs

/-! Contracts of the `Numerics` part. All are proved in `KeplerHand/Numerics.lean`
under the names in the comments, so import that file as soon as it is there. -/

@[expose] public section

namespace KeplerHand

/-- `Astar_gt`, `Astar_lt` -/
def AstarBounds : Prop := 1.23095941734077 < Astar ∧ Astar < 1.23095941734078
/-- `pi_gt`, `pi_lt` -/
def PiBounds : Prop := 3.14159265358979 < Real.pi ∧ Real.pi < 3.14159265358980
/-- `sqrt_two_gt`, `sqrt_two_lt` -/
def SqrtTwoBounds : Prop :=
  1.41421356237309 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421356237310
/-- `Ggap_gt`, `Ggap_lt` -/
def GgapBounds : Prop := 0.128388220475 < Ggap ∧ Ggap < 0.128388220476

end KeplerHand
