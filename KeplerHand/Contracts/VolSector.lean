module

public import KeplerHand.Contracts.VolDefs

/-! Contract of VolSector (Chapter 23, sections 3 and 4). Used by VolTurn and VolSigns. -/

@[expose] public section

namespace KeplerHand.Vol

/-- Theorem (signs)(a) for a type 4 cell. -/
def SignA4 : Prop := ∀ x p q a b z, TetLen x p q a b z →
  (∀ i ∈ [x, p, q, a, b, z], ¬ Crit i) → 0 ≤ tetG x p q a b z

/-- Formula (trianglelong) for the face `i j k` of a cell, `d(i) = i²/4 - 1`. -/
noncomputable def dd (i : ℝ) : ℝ := i ^ 2 / 4 - 1
def TriangleLong : Prop := ∀ x p q a b z, TetLen x p q a b z →
  dd x ^ 2 + dd p ^ 2 + dd q ^ 2 + 2 * dd x * dd p * dd q ≤ 1
/-- The five kinds of full sector are all of them. -/
def SectorKinds : Prop := ∀ x p q a b z, TetLen x p q a b z → Crit x →
  SecQ x p q a b z ∨ SecH x p q a b z ∨ SecS x p q a b z ∨ SecA2 x p q a b z ∨ SecA3 x p q a b z

/-! ### Table (sectors) -/
def TableQ : Prop := ∀ x p q a b z, SecQ x p q a b z →
  -0.00556 ≤ charge x p q a b z ∧ 0.029415 ≤ charge x p q a b z + 0.025 * dih x p q a b z ∧
    0.06439 ≤ charge x p q a b z + 0.05 * dih x p q a b z
def TableH : Prop := ∀ x p q a b z, SecH x p q a b z →
  0.00343 ≤ charge x p q a b z ∧ 0.0504 ≤ charge x p q a b z + 0.025 * dih x p q a b z
def TableS : Prop := ∀ x p q a b z, SecS x p q a b z →
  0.0172 ≤ charge x p q a b z ∧ 0.0422 ≤ charge x p q a b z + 0.025 * dih x p q a b z
def TableA2 : Prop := ∀ x p q a b z, SecA2 x p q a b z →
  0.0069 ≤ charge x p q a b z ∧ 0.03729 ≤ charge x p q a b z + 0.025 * dih x p q a b z ∧
  /- a long spoke longer than `u₋` leaves the score to `x` alone -/
  (critCount x p q a b z = 1 → 0.0138 ≤ charge x p q a b z)
def TableA3 : Prop := ∀ x p q a b z, SecA3 x p q a b z →
  0.0178 ≤ charge x p q a b z ∧ 0.03455 ≤ charge x p q a b z + 0.025 * dih x p q a b z

/-! ### Finer facts used in "Three Q and one H" -/

noncomputable def G₁ (x : ℝ) : ℝ := G₀ x 2
noncomputable def t₁ (x : ℝ) : ℝ := tt x 2
/-- `κ = .005/.1308²` -/
noncomputable def kap : ℝ := 0.005 / 0.1308 ^ 2
/-- `f(x,z)` -/
noncomputable def fH (x z : ℝ) : ℝ := G₀ x z / 2 + kap * ((z - 2.52) ^ 2 - (x - 2.52) ^ 2)

/-- Formula (Qcost). -/
def QCost : Prop := ∀ x p q a b z, SecQ x p q a b z →
  G₁ x + 0.05 * (tt x z - dih x p q a b z) + min (0.09 * (tt x z - t₁ x)) 0.017 ≤
    charge x p q a b z ∧ t₁ x ≤ tt x z ∧ dih x p q a b z ≤ tt x z
/-- Formula (Qline), with its last value. -/
def QLine : Prop := (∀ x p q a b z j, SecQ x p q a b z → -1 / 30 ≤ j → j ≤ 0.05 →
    G₁ 2.52 + j * t₁ 2.52 ≤ charge x p q a b z + j * dih x p q a b z) ∧
  -0.00556 < G₁ 2.52 ∧ 1.399 < t₁ 2.52 ∧ t₁ 2.52 < 1.39901
def HCost : Prop := ∀ x p q a b z, SecH x p q a b z →
  fH x z + 0.025 * (tt x z - dih x p q a b z) ≤ charge x p q a b z ∧
    dih x p q a b z ≤ tt x z ∧ tt x z < 2.174

/-- Lemma (concave), second part, and convexity of the angle, on the four pieces. -/
def G₀Concave : Prop := ∀ c ∈ Set.Icc (2 : ℝ) 2.651,
  ConcaveOn ℝ (Set.Icc 2 2.52) (G₀ c) ∧ ConcaveOn ℝ (Set.Icc 2.52 2.651) (G₀ c) ∧
  ConcaveOn ℝ (Set.Icc 2 2.52) (fun x => G₀ x c) ∧
  ConcaveOn ℝ (Set.Icc 2.52 2.651) (fun x => G₀ x c)
def TtConvex : Prop := ∀ c ∈ Set.Icc (2 : ℝ) 2.651,
  ConvexOn ℝ (Set.Icc 2 2.651) (tt c) ∧ ConvexOn ℝ (Set.Icc 2 2.651) (fun x => tt x c)

/-! ### Angles seen from the critical edge. `dih x p q a b z` is the angle (in `[0,π]`) between
two corners at distances `p,q` and `a,b` from the ends of `x` and at distance `z` from each other;
the corners need not belong to one cell. -/

/-- The face `x p q` has sides at least two and circumradius below `√2`
(`16 Area² = 4 x² r²`, so `R² < 2` reads `p² q² < 8 r²`). -/
def Corner (x p q : ℝ) : Prop := 2 ≤ p ∧ 2 ≤ q ∧ 0 < rad2 x p q ∧ p ^ 2 * q ^ 2 < 8 * rad2 x p q
/-- after (axis) -/
def AngleAny : Prop := ∀ x p q a b z, Crit x → Corner x p q → Corner x a b → 2 ≤ z →
  0.67 < dih x p q a b z
/-- (gapangles), first line -/
def AngleShort : Prop := ∀ x p q a b z, Crit x → Corner x p q → Corner x a b → 2 ≤ z →
  ShortSpokes p q a b → 0.974 < dih x p q a b z
/-- (gapangles), second line -/
def AngleMixed : Prop := ∀ x p q a b z, Crit x → Corner x p q → Corner x a b → 2 ≤ z →
  Short p → Short q → a ≤ 2.651 → b ≤ 2.651 → 0.952 < dih x p q a b z

/-- What VolSector proves, from Lemma (spokes) and (A2). -/
structure SectorFacts : Prop where
  signA : SignA4
  triangle : TriangleLong
  kinds : SectorKinds
  q : TableQ
  h : TableH
  s : TableS
  a2 : TableA2
  a3 : TableA3
  qcost : QCost
  qline : QLine
  hcost : HCost
  concave : G₀Concave
  convex : TtConvex
  any : AngleAny
  short : AngleShort
  mixed : AngleMixed

def VolSectorThm : Prop := SpokesA → SpokesB → LongA2 → LongA3 → SectorFacts

end KeplerHand.Vol
