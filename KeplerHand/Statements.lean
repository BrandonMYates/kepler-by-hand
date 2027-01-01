module

public import KeplerHand.Defs

/-! The top-level statements that connect the chapters. Each is a `Prop`. A chapter that uses one takes it
as a hypothesis, and `KeplerHand/Main.lean` supplies the proofs, so nothing is left assumed. -/

@[expose] public section

open MeasureTheory
namespace KeplerHand

/-- Chapter 1, `n ≥ 15`. -/
def HarmonicBound : Prop := ∀ (n : ℕ) (p : Fin n → V3), 15 ≤ n → IsLocal p →
  (n : ℝ) - U p / 0.26 < 11.991
/-- Chapter 2. -/
def FourteenBound : Prop := ∀ p : Fin 14 → V3, IsLocal p → 0.52 < U p
/-- Chapters 3 to 20. -/
def ThirteenBound : Prop := ∀ p : Fin 13 → V3, IsLocal p → 0.26 < U p

/-- Chapter 1, passing down by one neighbor. -/
def CoverStep : Prop := ∀ (n : ℕ) (p : Fin n → V3), IsLocal p →
  (∀ q : Fin (n + 1) → V3, IsLocal q → U p + 0.26 < U q) → Covers p
/-- The hull of a covering configuration has a triangulation. -/
def HullTriExists : Prop := ∀ (n : ℕ) (p : Fin n → V3), IsLocal p → Covers p →
  ∃ T : SphereTri n, IsHullTri p T

/-- The thirteen point case, by excess. -/
def ExcessGeThreeImpossible : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → T.excess ≤ 2
def ExcessGeTwo : Prop := ∀ T : SphereTri 13, 2 ≤ T.excess
/-- Chapters 9 to 20. -/
def ExcessTwoImpossible : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → T.excess = 2 → 0.26 < U p

/-- Chapter 21, first page. -/
def NeighborBound : Prop := ∀ (n : ℕ) (p : Fin n → V3), IsLocal p →
  (n : ℝ) - U p / 0.26 ≤ 12

/-- `L(h) = [(1.26-h)/.26]₊` -/
noncomputable def Lfun (h : ℝ) : ℝ := max ((1.26 - h) / 0.26) 0
/-- The neighbor deficit `D_v` at unit radius. -/
noncomputable def deficit (S : Finset V3) (v : V3) : ℝ :=
  12 - ∑ w ∈ S.erase v, Lfun (dist w v / 2)
noncomputable def k₂ : ℝ :=
  let σ := 3 * Real.arccos (1 / 3) - Real.pi
  let τ := 4 * Real.pi - 20 * σ
  4 * Real.sqrt 2 * (6 * σ - Real.pi) / (3 * Real.pi * τ)
def Separated (S : Set V3) : Prop := S.Pairwise fun x y => 2 ≤ dist x y

/-- Chapter 23, formula (V). It does not assume the neighbor bound. -/
def VolumeDeficit : Prop := ∀ S : Finset V3, Separated (S : Set V3) →
  4 * Real.sqrt 2 * S.card + Real.pi * k₂ * ∑ v ∈ S, deficit S v ≤
    (volume (⋃ v ∈ S, Metric.ball v (Real.sqrt 2))).toReal
/-- The theorem on the first page. -/
def FiniteUnion : Prop := ∀ S : Finset V3, Separated (S : Set V3) →
  4 * Real.sqrt 2 * S.card ≤ (volume (⋃ v ∈ S, Metric.ball v (Real.sqrt 2))).toReal

end KeplerHand
