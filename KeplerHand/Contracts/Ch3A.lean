module

public import KeplerHand.Contracts.SupportedDefs

/-! Contracts of part Ch3A, beyond `Supported.EasyCases`, `Supported.ThreeContacts` and
`Supported.TwoContactsSuffice`, which are stated in `Contracts/SupportedDefs.lean`
with (S1) itself (`Supported.S1`). -/

@[expose] public section

namespace KeplerHand

/-- Every angle of an admissible face exceeds `.55`. Rotate `Adm` for the other corners. -/
def SuppAngle : Prop := ∀ u₁ u₂ u₃ t₁ t₂ t₃ : ℝ, Supported.Adm u₁ u₂ u₃ t₁ t₂ t₃ →
  0.55 < ang t₁ t₂ t₃

/-- Every edge with both ends in `S` is on a face inside `S`. -/
def IsSupported {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧ f ⊆ S
/-- `Z(S)`. -/
noncomputable def Zsum {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ S, Y (T.deg v)

/-- Lemma `newS` of Chapter 3, both alternatives. Proved from `Supported.S1`. -/
def NewS : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13), IsLocal p → IsHullTri p T →
  U p ≤ 0.26 → ∀ S : Finset (Fin 13), IsSupported T S →
  ((∀ v, T.deg v ≤ 7) → Zsum T S < 4 * Y 6 + 5 * Y 5) ∧
  ((∀ v, T.deg v ≤ 6) → (∀ v, 5 ≤ T.deg v → v ∈ S) → Zsum T S < 4 * Y 6 + 6 * Y 5)

end KeplerHand
