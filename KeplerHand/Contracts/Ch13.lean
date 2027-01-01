module

public import KeplerHand.Defs

/-! Contracts of Chapters 13 (SquareAxes) and 14 (SquareLift), used by Chapter 15.

Dots on the first axis: `(t₁,t₂,t₃) = (11/27 - s, 11/27, (1+u)/2)`, with `s = m x`, `m = 11/27 + .207`.
`axA1, axA2, axA3` are the three angles there. The second axis has the first two letters
interchanged; `ang_swap` in `Contracts/Trig.lean` moves between them.
All statements about `fᵢ` are multiplied by `s`, so that nothing has to be extended to `s = 0`:
`s f₁ = axA1 u s - axA1 u 0`, and so on, and `s f₄ = axE u s = -s² r₁/M`. -/

@[expose] public section

namespace KeplerHand

/-- `m = K + .207`, `K = 11/27`. -/
noncomputable def axm : ℝ := 11 / 27 + 0.207
noncomputable def axA1 (u s : ℝ) : ℝ := ang (11 / 27 - s) (11 / 27) ((1 + u) / 2)
noncomputable def axA2 (u s : ℝ) : ℝ := ang (11 / 27) ((1 + u) / 2) (11 / 27 - s)
noncomputable def axA3 (u s : ℝ) : ℝ := ang ((1 + u) / 2) (11 / 27 - s) (11 / 27)
/-- `s f₄ = s² (s - a) / √(2 a c (c + s))`, `a = 1 - T = (1-u)/2`, `c = 1 - K = 16/27`. -/
noncomputable def axE (u s : ℝ) : ℝ :=
  s ^ 2 * (s - (1 - u) / 2) / Real.sqrt (2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + s))
/-- The cubic of Chapter 13 (entries already divided by 1000). -/
def axCubic (L E U V x : ℝ) : ℝ := (1 - x) * L + x * E - x * (1 - x) * ((1 - x) * U + x * V)

/-- Chapter 13, first table, multiplied by `s = m x`. -/
structure AxisTable : Prop where
  f1_0 : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic 1.308 1.312 0.145 0.163 x ≤ axA1 0 (axm * x) - axA1 0 0
  f2_0 : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic (-0.525) (-0.630) (-0.111) (-0.151) x ≤ axA2 0 (axm * x) - axA2 0 0
  f3_0 : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic (-0.320) (-0.490) (-0.051) (-0.115) x ≤ axA3 0 (axm * x) - axA3 0 0
  f4_0 : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic 0 0.083 0.602 0.426 x ≤ axE 0 (axm * x)
  f1_h : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic 1.442 1.508 0.205 0.290 x ≤ axA1 0.26 (axm * x) - axA1 0.26 0
  f2_h : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic (-0.803) (-0.932) (-0.204) (-0.284) x ≤ axA2 0.26 (axm * x) - axA2 0.26 0
  f3_h : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic (-0.261) (-0.548) (-0.037) (-0.172) x ≤ axA3 0.26 (axm * x) - axA3 0.26 0
  f4_h : ∀ x, 0 ≤ x → x ≤ 1 →
    axm * x * axCubic 0 0.206 0.653 0.467 x ≤ axE 0.26 (axm * x)

/-- Chapter 13, second table: the starting angles. -/
structure AxisStart : Prop where
  b1_0 : 0.07933 ≤ axA1 0 0 - Astar
  b2_0 : 0.07933 ≤ axA2 0 0 - Astar
  b3_0 : -0.07223 ≤ axA3 0 0 - Astar
  b1_h : 0.12565 ≤ axA1 0.26 0 - Astar
  b2_h : 0.12565 ≤ axA2 0.26 0 - Astar
  b3_h : -0.25017 ≤ axA3 0.26 0 - Astar

/-- `𝓙(P) ≤ C` with the denominator cleared, `h = .26`. -/
def ChordErr (P : ℝ → ℝ) (C : ℝ) : Prop := ∀ l, 0 ≤ l → l ≤ 1 →
  (1 - l) * P 0 + l * P 0.26 - P (0.26 * l) ≤ l * (1 - l) * C

/-- Chapter 14, the table of chord errors. The bounds on `fᵢ` are multiplied by `s ∈ [0,m]`. -/
structure LiftTable : Prop where
  b1 : ChordErr (fun u => axA1 u 0) 0.002
  b2 : ChordErr (fun u => axA2 u 0) 0.002
  b3 : ChordErr (fun u => axA3 u 0) (-0.006)
  ub1 : ChordErr (fun u => u * axA1 u 0) 0.014
  ub2 : ChordErr (fun u => u * axA2 u 0) 0.014
  f1 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => axA1 u s - axA1 u 0) (s * 0.080)
  f2 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => axA2 u s - axA2 u 0) (s * (-0.020))
  f3 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => axA3 u s - axA3 u 0) (s * 0.002)
  f4 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => axE u s) (s * 0.024)
  uf1 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => u * (axA1 u s - axA1 u 0)) (s * 0.072)
  uf2 : ∀ s, 0 ≤ s → s ≤ axm → ChordErr (fun u => u * (axA2 u s - axA2 u 0)) (s * (-0.050))

end KeplerHand
