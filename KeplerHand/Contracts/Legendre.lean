module

public import KeplerHand.Defs

/-! Contract between the Harmonic and Legendre parts (Chapter 1). -/

@[expose] public section

namespace KeplerHand

/-- Legendre polynomials, normalized by `P_j(1) = 1`. -/
noncomputable def legP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | j + 2, t => ((2 * (j : ℝ) + 3) * t * legP (j + 1) t - ((j : ℝ) + 1) * legP j t) / ((j : ℝ) + 2)

/-- The Legendre kernels of degree at most nine (all that Chapter 1 uses) are positive semidefinite on the unit sphere. -/
def LegendrePSD : Prop := ∀ (j n : ℕ) (v : Fin n → V3) (w : Fin n → ℝ), j ≤ 9 →
  (∀ i, ‖v i‖ = 1) → 0 ≤ ∑ i, ∑ k, w i * w k * legP j (inner ℝ (v i) (v k))

end KeplerHand
