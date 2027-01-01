module

public import KeplerHand.Contracts.VolSector

@[expose] public section

/- Paper (Ch 23): `SignFlat` = Section 3, "No critical edge"; `QFlat.cost` = (Qcost) without `0.05(t-θ)`;
`QFlat.line`, `QFlat.sector` = (Qline); `QFlat.G₁P, t₁P` = its last sentence; `HFlat`, `SFlat` = "Sectors H", "Sectors S". -/

/-! The statements about `G₀` and `tt` (four contacts) proved in `VolSector/Flat*.lean` and used by
`VolSector/Geom.lean` and `VolSector/Assembly.lean`. -/
namespace KeplerHand.Vol

theorem G₀_comm (x z : ℝ) : G₀ x z = G₀ z x := by
  unfold G₀ hh
  rw [show 16 - z ^ 2 - x ^ 2 = 16 - x ^ 2 - z ^ 2 by ring]
  ring_nf

/-- "No critical edge". -/
def SignFlat : Prop := ∀ x z : ℝ, 2 ≤ x → x < Real.sqrt 8 → 2 ≤ z → z ≤ x →
  (z < 2.4635 ∨ 2.6508 < z) → (x < 2.4635 ∨ 2.6508 < x) → 0 ≤ G₀ x z

/-- Sectors `Q` with short spokes at contact. -/
structure QFlat : Prop where
  /-- (Qcost) without the angle correction -/
  cost : ∀ x z : ℝ, 2.4635 ≤ x → x ≤ 2.6508 → 2 ≤ z → z ≤ 2.4635 →
    G₁ x + min (0.09 * (tt x z - t₁ x)) 0.017 ≤ G₀ x z ∧ t₁ x ≤ tt x z ∧ tt x z - t₁ x < 0.47
  /-- second inequality of (Qline) -/
  line : ∀ x j : ℝ, 2.4635 ≤ x → x ≤ 2.6508 → -1 / 30 ≤ j → j ≤ 0.05 →
    G₁ 2.52 + j * t₁ 2.52 ≤ G₁ x + j * t₁ x
  /-- (Qline) in the form needed for a sector: `θ` is its angle -/
  sector : ∀ x z θ j : ℝ, 2.4635 ≤ x → x ≤ 2.6508 → 2 ≤ z → z ≤ 2.4635 → θ ≤ tt x z →
    -1 / 30 ≤ j → j ≤ 0.05 →
    G₁ 2.52 + j * t₁ 2.52 ≤ G₀ x z + 0.05 * (tt x z - θ) + j * θ
  G₁P : -0.00556 < G₁ 2.52
  t₁P : 1.399 < t₁ 2.52 ∧ t₁ 2.52 < 1.39901

/-- Sectors `H`. -/
def HFlat : Prop := ∀ x z : ℝ, 2.4635 ≤ x → x ≤ 2.6508 → 2.4635 ≤ z → z ≤ 2.6508 →
  0.00343 ≤ fH x z ∧ 0.0504 ≤ fH x z + 0.025 * tt x z ∧ tt x z < 2.174

/-- Sectors `S`. -/
def SFlat : Prop := ∀ x z : ℝ, 2.4635 ≤ x → x ≤ 2.6508 → 2.6508 < z → z < Real.sqrt 8 →
  0.0172 ≤ G₀ x z

end KeplerHand.Vol
