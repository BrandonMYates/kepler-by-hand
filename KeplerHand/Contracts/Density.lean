module

public import KeplerHand.Statements
public import ChallengeDeps

/-! Exported by `Density.lean`. `ChallengeDeps` is the unmodified lean-eval file. -/

@[expose] public section

namespace KeplerHand
open LeanEval.Geometry.KeplerConjectureProblem

/-- The official lean-eval statement. -/
def KeplerDensity : Prop := Δ 3 = Real.pi / Real.sqrt 18
/-- The final step: the finite union theorem gives the density statement. -/
def DensityOfFiniteUnion : Prop := FiniteUnion → KeplerDensity
/-- Some packing (the face-centered cubic one) attains the bound, given the finite theorem. -/
def FccAttains : Prop := FiniteUnion →
  ∃ X : Set (E 3), IsPacking X ∧ density X = Real.pi / Real.sqrt 18

end KeplerHand
