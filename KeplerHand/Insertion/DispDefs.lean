module

public import KeplerHand.Contracts.Insertion
public import KeplerHand.Contracts.Ch2B
public import KeplerHand.Contracts.Trig

/-! Chapter 7, Section 2, "A displacement estimate": notation and the statement of (I2).

The two sides are contacts, `X = ct c a`, `Y = ct a b`. From Chapter 2: `v = Ch2.vv a b c = X+Y-1`
and `q_* = Ch2.qst a b c = (Y-X)/(1-v)`. The score is `insScoreIn a b c t X Y`, with
`R₀ = insScoreIn a b c v X Y`; its form displayed in the text is `Ins.score_eq` in `Motion.lean`. -/

@[expose] public section

open Real
namespace KeplerHand.Ins

/-- `F₀ = F(v)`, the root of the Gram determinant at the reference -/
noncomputable def F0 (a b c : ℝ) : ℝ :=
  √(gramD (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b))
/-- `L = Z - Z₀` -/
noncomputable def Ldis (a b c t : ℝ) : ℝ :=
  ang t (Ch2.ct c a) (Ch2.ct a b) - ang (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b)
/-- `M = W_i + K/2` -/
noncomputable def Mi (a b c : ℝ) : ℝ := 1.26 + 0.87 * a + 0.46 * ((b + c) / 2)
/-- `σ` -/
noncomputable def sig (a b c : ℝ) : ℝ :=
  Mi a b c - 1.79 * (1 + Ch2.vv a b c) ^ (1 / 3 : ℝ) - 0.23 * (b - c) * Ch2.qst a b c
    + 0.78 * F0 a b c

/-- the state after "Two contacts at fixed `Z`" -/
structure Two (a b c t : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  sum : a + b + c ≤ 0.26
  tri : TriDots t (Ch2.ct c a) (Ch2.ct a b)
  height : HeightGe 0.63 t (Ch2.ct c a) (Ch2.ct a b)
  t_lo : -0.2063 < t
  t_hi : t < 0.39

/-- (I2) with the range of the displacement -/
def I2 : Prop := ∀ a b c t : ℝ, Two a b c t →
  -0.56 ≤ Ldis a b c t ∧ Ldis a b c t ≤ 0.26 + 1.2 * Ch2.vv a b c ∧
  insScoreIn a b c (Ch2.vv a b c) (Ch2.ct c a) (Ch2.ct a b) + sig a b c * Ldis a b c t
    + (if 0 ≤ Ldis a b c t then 0.044 else 0.064) * Ldis a b c t ^ 2
    + 0.78 * (Ch2.vv a b c - t - F0 a b c * Ldis a b c t)
    ≤ insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b)

/-- the conclusion of "Collecting terms" -/
def Collected : Prop := I2 → ∀ a b c t : ℝ, Two a b c t →
  0 ≤ insScoreIn a b c t (Ch2.ct c a) (Ch2.ct a b)

end KeplerHand.Ins
