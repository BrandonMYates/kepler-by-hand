module

public import KeplerHand.Statements

/-! Shared definitions for type 4 cells (tetrahedra) in Chapter 23, sections 3 to 7, and the
statements passed between VolSector, VolSpoke, VolLong, VolTurn and VolSigns.

A tetrahedron `A B C D` enters through its six (full) lengths, always in the order
`x = AC, p = AB, q = BC, a = AD, b = CD, z = BD`  (the paper's Section 6).
`x` and `z` are opposite, `p q a b` are the spokes. -/

@[expose] public section

namespace KeplerHand

noncomputable def k₁ : ℝ :=
  let σ := 3 * Real.arccos (1 / 3) - Real.pi
  let τ := 4 * Real.pi - 20 * σ
  8 * Real.sqrt 2 * σ / (Real.pi * τ)

namespace Vol

/-! ### Dihedral angles, volume and score from the six lengths -/

/-- Coordinate along the axis `AC` (length `x`, origin `A`) of a corner at distances `p, q`
from `A, C`. -/
noncomputable def axial (x p q : ℝ) : ℝ := (x ^ 2 + p ^ 2 - q ^ 2) / (2 * x)
/-- Its squared distance from the axis. -/
noncomputable def rad2 (x p q : ℝ) : ℝ := p ^ 2 - axial x p q ^ 2
/-- Scalar product of the two vectors from the axis to the corners `B` and `D`. -/
noncomputable def perp (x p q a b z : ℝ) : ℝ :=
  (p ^ 2 + a ^ 2 - z ^ 2) / 2 - axial x p q * axial x a b
/-- The angle at the edge `x = AC` between `B` and `D`. -/
noncomputable def dih (x p q a b z : ℝ) : ℝ :=
  Real.arccos (perp x p q a b z / Real.sqrt (rad2 x p q * rad2 x a b))
/-- `W = 6 V`. -/
noncomputable def tetW (x p q a b z : ℝ) : ℝ :=
  x * Real.sqrt (rad2 x p q * rad2 x a b - perp x p q a b z ^ 2)

/-- `m = k₂/.52` -/
noncomputable def mm : ℝ := k₂ / 0.52
/-- `c(i) = k₁ - m [P - i]₊ = k₁ - k₂ L(i/2)`, `P = 2.52` -/
noncomputable def cc (i : ℝ) : ℝ := k₁ - mm * max (2.52 - i) 0

/-- The score of a type 4 cell, formula (tetra-score). -/
noncomputable def tetG (x p q a b z : ℝ) : ℝ :=
  tetW x p q a b z / 6 + 2 * Real.pi * k₁
    - (cc x * dih x p q a b z + cc z * dih z p a q b x + cc p * dih p x q a z b
      + cc q * dih q x p b z a + cc a * dih a p z x b q + cc b * dih b q z x a p)

/-- Four sites at mutual distance at least two, independent, on a sphere of radius `< √2`. -/
structure IsCell4 (A B C D : V3) : Prop where
  indep : AffineIndependent ℝ ![A, B, C, D]
  sep : 2 ≤ dist A B ∧ 2 ≤ dist A C ∧ 2 ≤ dist A D ∧ 2 ≤ dist B C ∧ 2 ≤ dist B D ∧ 2 ≤ dist C D
  sphere : ∃ (o : V3) (c : ℝ), c < Real.sqrt 2 ∧
    dist A o = c ∧ dist B o = c ∧ dist C o = c ∧ dist D o = c
/-- The six lengths of such a tetrahedron. -/
def TetLen (x p q a b z : ℝ) : Prop := ∃ A B C D : V3, IsCell4 A B C D ∧
  dist A C = x ∧ dist A B = p ∧ dist B C = q ∧ dist A D = a ∧ dist C D = b ∧ dist B D = z

/-! ### Critical edges and charges (full lengths) -/

/-- `h₋ ≤ i/2 ≤ h₊` -/
def Crit (i : ℝ) : Prop := 2.4635 ≤ i ∧ i ≤ 2.6508
/-- `i < 2 h₋` -/
def Short (i : ℝ) : Prop := i < 2.4635
open Classical in
/-- `c_X` -/
noncomputable def critCount (x p q a b z : ℝ) : ℕ := ([x, p, q, a, b, z].filter (Crit ·)).length
open Classical in
/-- the number of long edges -/
noncomputable def longCount (x p q a b z : ℝ) : ℕ :=
  ([x, p, q, a, b, z].filter (2.4635 ≤ ·)).length
/-- `β(i/2)` -/
noncomputable def bump (i : ℝ) : ℝ := 0.005 * (1 - ((i / 2 - 1.26) / 0.0654) ^ 2)
open Classical in
/-- `β_X(e)` for the edge `x` -/
noncomputable def betaCorr (x p q a b z : ℝ) : ℝ :=
  if Crit x ∧ Crit z ∧ Short p ∧ Short q ∧ Short a ∧ Short b then bump x - bump z else 0
/-- The charge `g` of a full sector at its critical edge `x`. -/
noncomputable def charge (x p q a b z : ℝ) : ℝ :=
  tetG x p q a b z / critCount x p q a b z + betaCorr x p q a b z

def ShortSpokes (p q a b : ℝ) : Prop := Short p ∧ Short q ∧ Short a ∧ Short b
def SecQ (x p q a b z : ℝ) : Prop := TetLen x p q a b z ∧ Crit x ∧ ShortSpokes p q a b ∧ Short z
def SecH (x p q a b z : ℝ) : Prop := TetLen x p q a b z ∧ Crit x ∧ ShortSpokes p q a b ∧ Crit z
def SecS (x p q a b z : ℝ) : Prop := TetLen x p q a b z ∧ Crit x ∧ ShortSpokes p q a b ∧ 2.6508 < z
def SecA2 (x p q a b z : ℝ) : Prop :=
  TetLen x p q a b z ∧ Crit x ∧ ¬ ShortSpokes p q a b ∧ longCount x p q a b z = 2
def SecA3 (x p q a b z : ℝ) : Prop :=
  TetLen x p q a b z ∧ Crit x ∧ ¬ ShortSpokes p q a b ∧ longCount x p q a b z = 3

/-! ### Four contacts -/
noncomputable def hh (x z : ℝ) : ℝ := Real.sqrt (16 - x ^ 2 - z ^ 2)
/-- `t(x,z)`, the angle at `x` when all spokes are `2` -/
noncomputable def tt (x z : ℝ) : ℝ := 2 * Real.arctan (z / hh x z)
noncomputable def G₀ (x z : ℝ) : ℝ :=
  x * z * hh x z / 12 + 2 * Real.pi * k₁ - cc x * tt x z - cc z * tt z x
    - 4 * cc 2 * Real.arctan (4 * hh x z / (x * z))

/-! ### Lemma "spokes", proved by VolSpoke -/

/-- (a) -/
def SpokesA : Prop := ∀ x p q a b z, TetLen x p q a b z →
  (∀ i ∈ [x, p, q, a, b, z], ¬ Crit i ∧ i ≤ x) → G₀ x z ≤ tetG x p q a b z
/-- (b) -/
def SpokesB : Prop := ∀ x p q a b z, TetLen x p q a b z → Crit x → ShortSpokes p q a b →
  G₀ x z + 0.05 * (tt x z - dih x p q a b z) ≤ tetG x p q a b z

/-! ### Formula (A2), proved by VolLong (which uses part (c) of the lemma) -/
def LongA2 : Prop := ∀ x p q a b z, SecA2 x p q a b z →
  0.0138 < tetG x p q a b z ∧ 0.07458 < tetG x p q a b z + 0.05 * dih x p q a b z
def LongA3 : Prop := ∀ x p q a b z, SecA3 x p q a b z → 0.0534 < tetG x p q a b z

end Vol
end KeplerHand
