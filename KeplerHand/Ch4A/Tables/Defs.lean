module

public import KeplerHand.Ch4B.Table

/-! Chapter 4, "Five units of excess": what the table of inverse flips for the three rings
states about one explicit graph. -/

@[expose] public section

namespace KeplerHand
namespace Ch4A
open Ch4B

/-- `S` is supported and its sum is large, read off a face list. -/
def GoodL (L : Finset (Finset (Fin 13))) (S : Finset (Fin 13)) : Prop :=
  5 * S.card + 4 ≤ ∑ v ∈ S, degF L v ∧ 46 * S.card + 27 ≤ 9 * ∑ v ∈ S, degF L v ∧
  ∀ a ∈ S, ∀ b ∈ S, a < b → adjF L a b → ∃ c ∈ S, {a, b, c} ∈ L
instance (L : Finset (Finset (Fin 13))) (S : Finset (Fin 13)) : Decidable (GoodL L S) := by
  unfold GoodL; infer_instance

/-- What is excluded in the original graph: two sevens, or an independent set of excess three. -/
def Viol' (L : Finset (Finset (Fin 13))) : Prop :=
  (∃ a, degF L a = 7 ∧ ∃ b, a ≠ b ∧ degF L b = 7) ∨
  (∃ a, 6 ≤ degF L a ∧ ∃ b, 6 ≤ degF L b ∧ ¬ adjF L a b ∧ ∃ c, 6 ≤ degF L c ∧ ¬ adjF L a c ∧
    ¬ adjF L b c ∧ 3 ≤ ∑ v ∈ {a, b, c}, (degF L v - 5))
instance (L : Finset (Finset (Fin 13))) : Decidable (Viol' L) := by unfold Viol'; infer_instance

end Ch4A
end KeplerHand
