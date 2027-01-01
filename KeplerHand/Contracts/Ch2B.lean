module

public import KeplerHand.Contracts.Ch2Loc

/-! Extra interface statements of Chapter 2 around sections 5 and 6.
`SwitchBounds` is table (6), section 3, to be proved by Ch2A. `RefBounds` is (9), proved by Ch2B. -/

@[expose] public section

namespace KeplerHand.Ch2
open Lab

/-- The switch `T = (K/λ)³ - 1`. -/
noncomputable def TE (l m : Lab) (b c : ℝ) : ℝ := ((W l b + W m c) / lam l m b c) ^ 3 - 1

/-- Table (6), for an edge with labels `l m` in the order of table (3). -/
def SwitchBounds : Prop := ∀ l m b c,
  ((l = L ∧ m = L) ∨ (l = H ∧ m = L) ∨ (l = H ∧ m = H) ∨ (l = F ∧ m = L)) →
  0 ≤ b → b ≤ 0.26 → 0 ≤ c → c ≤ 0.26 →
  2 ≤ W l b + W m c ∧ 1.77 ≤ lam l m b c ∧ lam l m b c ≤ 2.251 ∧
  0.34 < TE l m b c ∧ TE l m b c < ct b c ∧
  (l = L → m = L → TE l m b c < 0.451 ∧ TE l m b c - (b + c) / 2 < 0.341 - 0.58 * ((b + c) / 2)) ∧
  (l = H → m = L → TE l m b c < 0.60 ∧ TE l m b c - (b + c) / 2 < 0.341) ∧
  (l = H → m = H → TE l m b c < 0.67 ∧ TE l m b c - (b + c) / 2 < 0.410) ∧
  (l = F → m = L → TE l m b c < 0.671 ∧ TE l m b c - (b + c) / 2 < 0.441)

/-- `v = X + Y - 1` -/
noncomputable def vv (a b c : ℝ) : ℝ := ct c a + ct a b - 1
/-- `q_* = d/(1-v)`, `d = Y - X` -/
noncomputable def qst (a b c : ℝ) : ℝ := (ct a b - ct c a) / (1 - vv a b c)
/-- `q = (b-c)/(2(1-y))` -/
noncomputable def qq (b c : ℝ) : ℝ := (b - c) / (2 * (1 - (b + c) / 2))
/-- `x = a + y - 2.2 a y` -/
noncomputable def xx (a b c : ℝ) : ℝ := a + (b + c) / 2 - 2.2 * a * ((b + c) / 2)

/-- (9) and the bounds on `q_*`. -/
def RefBounds : Prop := ∀ a b c, Lifts a b c →
  (b + c) / 2 ≤ vv a b c ∧ vv a b c ≤ xx a b c ∧
  xx a b c ≤ 0.26 - 0.072 * a + 1.1 * a ^ 2 ∧ xx a b c < 0.316 ∧
  |ct a b - ct c a| ≤ vv a b c ∧ |ct a b - ct c a| ≤ 0.13 ∧
  |qst a b c| ≤ |qq b c| ∧ |qq b c| ≤ 0.15 ∧ |qq b c| ≤ 1.15 * ((b + c) / 2) ∧
  (c ≤ b → 0 ≤ qst a b c ∧ (1 - 3 * a) * qq b c ≤ qst a b c) ∧ (b ≤ c → qst a b c ≤ 0)

end KeplerHand.Ch2
