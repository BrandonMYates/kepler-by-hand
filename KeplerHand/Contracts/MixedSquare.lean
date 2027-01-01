module

public import KeplerHand.Defs

/-! Contract of Chapter 12 (the mixed increment), used by Chapter 15. No face data: the
weights are arbitrary reals. Positions are `t = K - s`, `v = K - r`, `T = (1+u)/2`; the lift
`u = 0.26 * l` sits at corner 1. -/

@[expose] public section

namespace KeplerHand.MixedSquare

/-- `m = K + .207` with `K = 11/27`. -/
noncomputable def mm : ℝ := 11 / 27 + 0.207
/-- `M = √(2a(c+s)(c+r))`, `c = 1 - K = 16/27`, `a = (1-u)/2`. -/
noncomputable def MM (u s r : ℝ) : ℝ := Real.sqrt ((1 - u) * (16 / 27 + s) * (16 / 27 + r))

/-- The part of `R_*` with a mixed increment: the three angles and the two edge terms. -/
noncomputable def mixR (w₁ w₂ w₃ s₁ A₁ A₂ u s r : ℝ) : ℝ :=
  (w₁ + s₁ * u) * ang (11 / 27 - s) (11 / 27 - r) ((1 + u) / 2)
    + w₂ * ang (11 / 27 - r) ((1 + u) / 2) (11 / 27 - s)
    + w₃ * ang ((1 + u) / 2) (11 / 27 - s) (11 / 27 - r)
    - A₁ * s ^ 2 * ((1 - u) / 2 + r - s) / MM u s r
    - A₂ * r ^ 2 * ((1 - u) / 2 + s - r) / MM u s r

/-- `C`, and the reduced `L`, `N` (the paper's `L`, `N` less the `.062` deductions). -/
noncomputable def mC (w₁ w₂ w₃ s₁ u : ℝ) : ℝ :=
  (1 + (1 + u) / 2) * w₃ - 11 / 27 * (w₁ + s₁ * u + w₂)
noncomputable def mL (w₁ w₂ s₁ s₂ u : ℝ) : ℝ :=
  (w₂ - (1 + u) / 2 * (w₁ + s₁ * u)) / ((1 - u) / 2) - 0.062 * max (w₂ + s₂ - w₁) 0
noncomputable def mN (w₁ w₂ s₁ u : ℝ) : ℝ :=
  (w₁ + s₁ * u - (1 + u) / 2 * w₂) / ((1 - u) / 2) - 0.062 * max (w₁ + s₁ - w₂) 0

/-- The endpoint bound `B(s,r,u)` with the numbers `J`, `I` as arguments:
`(J,I) = (1.30,.65)` at `u = 0` and `(1.66,.86)` at `u = .26`. -/
noncomputable def mB (w₁ w₂ w₃ s₁ s₂ A₁ A₂ J I u s r : ℝ) : ℝ :=
  0.85 * (mC w₁ w₂ w₃ s₁ u + (mL w₁ w₂ s₁ s₂ u * s + mN w₁ w₂ s₁ u * r) / 2)
    + 0.95 * min 0 (mC w₁ w₂ w₃ s₁ u
        - mm * (max (-mL w₁ w₂ s₁ s₂ u) 0 + max (-mN w₁ w₂ s₁ u) 0))
    - A₁ * s * (J - I * r) - A₂ * r * (J - I * s)

/-- Chapter 12: the mixed increment is at least `s r` times the chord in `u` of `B`. -/
def MixedSquareBound : Prop :=
  ∀ w₁ w₂ w₃ s₁ s₂ A₁ A₂ s r l : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ s₁ + s₂ →
    0 ≤ s → s ≤ mm → 0 ≤ r → r ≤ mm → 0 ≤ l → l ≤ 1 →
    s * r * ((1 - l) * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ 1.30 0.65 0 s r
        + l * mB w₁ w₂ w₃ s₁ s₂ A₁ A₂ 1.66 0.86 0.26 s r) ≤
      mixR w₁ w₂ w₃ s₁ A₁ A₂ (0.26 * l) s r - mixR w₁ w₂ w₃ s₁ A₁ A₂ (0.26 * l) s 0
        - mixR w₁ w₂ w₃ s₁ A₁ A₂ (0.26 * l) 0 r + mixR w₁ w₂ w₃ s₁ A₁ A₂ (0.26 * l) 0 0

end KeplerHand.MixedSquare
