module

public import KeplerHand.Contracts.VolCells

/-! Cells as sets, and the statements passed between the files of VolCells.

Route (a direct form of the paper's cutting, no general position needed). Let `K` be the points
in no open ball. For a set `T` of sites the tile consists of the positive convex combinations of
`T` and a point `y ∈ K` at distance `√2` from all of `T` (types 1, 2, 3), or of `T` alone if `T`
has four independent sites on a sphere of radius `< √2` (type 4). -/

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

def Kset (S : Finset V3) : Set V3 := {y | ∀ w ∈ S, Real.sqrt 2 ≤ dist y w}
def Apex (S T : Finset V3) : Set V3 := {y | y ∈ Kset S ∧ ∀ w ∈ T, dist y w = Real.sqrt 2}
def joinCell (S T : Finset V3) : Set V3 :=
  {z | ∃ y ∈ Apex S T, LinearIndependent ℝ (fun w : T => (w : V3) - y) ∧
    ∃ c : V3 → ℝ, (∀ w ∈ T, 0 < c w) ∧ ∑ w ∈ T, c w < 1 ∧ z = y + ∑ w ∈ T, c w • (w - y)}
def Small4 (T : Finset V3) : Prop :=
  T.card = 4 ∧ AffineIndependent ℝ (fun w : T => (w : V3)) ∧
    ∃ (o : V3) (c : ℝ), c < Real.sqrt 2 ∧ ∀ w ∈ T, dist w o = c
def simpCell (T : Finset V3) : Set V3 :=
  {z | Small4 T ∧ ∃ c : V3 → ℝ, (∀ w ∈ T, 0 < c w) ∧ ∑ w ∈ T, c w = 1 ∧ z = ∑ w ∈ T, c w • w}
/-- All four types at once. (`joinCell` is empty for `T.card ≥ 4`.) -/
def tile (S T : Finset V3) : Set V3 := joinCell S T ∪ simpCell T
def ballU (S : Finset V3) : Set V3 := ⋃ v ∈ S, Metric.ball v (Real.sqrt 2)

/-- The possible apexes over `A B C`: points at distance `√2` from them, in no open ball. -/
def apexSet (S : Finset V3) (A B C : V3) : Set V3 :=
  {y | dist y A = Real.sqrt 2 ∧ dist y B = Real.sqrt 2 ∧ dist y C = Real.sqrt 2 ∧
    ∀ w ∈ S, Real.sqrt 2 ≤ dist y w}

/-! ### Cover.lean -/
def TileCover : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∃ N : Set V3, volume N = 0 ∧
  ballU S ⊆ N ∪ ⋃ T ∈ S.powerset.filter (·.Nonempty), tile S T

/-! ### Disjoint.lean -/
def TileSub : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∀ T ⊆ S, T.Nonempty →
  tile S T ⊆ ballU S
def TileDisjoint : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∀ T ⊆ S, ∀ T' ⊆ S,
  T.Nonempty → T'.Nonempty → T ≠ T' → Disjoint (tile S T) (tile S T')
def TileMeas : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∀ T ⊆ S, T.Nonempty →
  MeasurableSet (tile S T)
def TileFarSite : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∀ T ⊆ S, T.Nonempty →
  ∀ v ∈ S, v ∉ T → ∃ ε > 0, Disjoint (Metric.ball v ε) (tile S T)
def TileFarBond : Prop := ∀ S : Finset V3, Separated (S : Set V3) → ∀ T ⊆ S, T.Nonempty →
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v < 2 * Real.sqrt 2 → ¬ (u ∈ T ∧ v ∈ T) →
    ∃ ε > 0, Disjoint (Metric.ball (midpoint ℝ u v) ε) (tile S T)

/-! ### Cyl.lean: cylindrical coordinates about the axis `A + ℝ b₀` -/
def cylMap (A : V3) (b : OrthonormalBasis (Fin 3) ℝ V3) (t : ℝ × ℂ) : V3 :=
  A + t.1 • b 0 + t.2.re • b 1 + t.2.im • b 2
def CylPreserving : Prop := ∀ A b, MeasurePreserving (cylMap A b) volume volume
/-- A rotation invariant set cut by a set of angles. -/
def CylWedge : Prop := ∀ (R : Set (ℝ × ℝ)) (I : Set ℝ), MeasurableSet R → MeasurableSet I →
  I ⊆ Set.Ioc (-Real.pi) Real.pi →
  volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ I} * ENNReal.ofReal (2 * Real.pi) =
    volume I * volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R}

/-! ### Tetrahedra -/
def openTet (A B C D : V3) : Set V3 :=
  {z | ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧
    z = a • A + b • B + c • C + d • D}
/-- TetVolume.lean -/
def TetVolume : Prop := ∀ A B C D : V3, AffineIndependent ℝ ![A, B, C, D] →
  volume (openTet A B C D) = ENNReal.ofReal (at4 tetW A B C D / 6)
/-- TetAngle.lean (from CylPreserving, CylWedge): the dihedral angle at `A C` as a density -/
def TetEdge : Prop := ∀ A B C D : V3, AffineIndependent ℝ ![A, B, C, D] → ∃ ε₀ > 0,
  ∀ ε, 0 < ε → ε < ε₀ → volume (openTet A B C D ∩ Metric.ball (midpoint ℝ A C) ε) =
    ENNReal.ofReal (at4 dih A B C D * (2 / 3 * ε ^ 3))
/-- TetAngle.lean: the solid angle at `A` (Girard's formula) -/
def TetSolid : Prop := ∀ A B C D : V3, AffineIndependent ℝ ![A, B, C, D] → ∃ ε₀ > 0,
  ∀ ε, 0 < ε → ε < ε₀ → volume (openTet A B C D ∩ Metric.ball A ε) =
    ENNReal.ofReal (at4 solidA A B C D * (ε ^ 3 / 3))

/-! ### Bond.lean: type 2 (from CylPreserving, CylWedge) -/
def BondCell : Prop := ∀ (S : Finset V3) (A C : V3), A ∈ S → C ∈ S → 2 ≤ dist A C →
  dist A C < 2 * Real.sqrt 2 → ∃ γ : ℝ, 0 ≤ γ ∧
    volume (joinCell S {A, C}) =
      ENNReal.ofReal (dist A C / 2 / 3 * (2 - (dist A C / 2) ^ 2) * γ) ∧
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      volume (joinCell S {A, C} ∩ Metric.ball A ε) =
        ENNReal.ofReal (γ * (1 - dist A C / 2 / Real.sqrt 2) * (ε ^ 3 / 3)) ∧
      volume (joinCell S {A, C} ∩ Metric.ball C ε) =
        ENNReal.ofReal (γ * (1 - dist A C / 2 / Real.sqrt 2) * (ε ^ 3 / 3)) ∧
      volume (joinCell S {A, C} ∩ Metric.ball (midpoint ℝ A C) ε) =
        ENNReal.ofReal (γ * (2 / 3 * ε ^ 3))

/-! ### ArcComb.lean: arcs on a circle, combinatorics only -/
/-- distance on the circle, in `[0, π]` -/
def adist (s t : ℝ) : ℝ := |((s - t : ℝ) : Real.Angle).toReal|
/-- Each `B ∈ L` covers the open arc of half-width `ψ B` about `ar B`. No arc contains another, and
the centre of a third arc is never between the centres of two overlapping ones. -/
structure ArcSys (L : Finset V3) (ar ψ : V3 → ℝ) : Prop where
  ψ_pos : ∀ B ∈ L, 0 < ψ B
  ψ_lt : ∀ B ∈ L, ψ B < Real.pi / 2
  nest : ∀ B ∈ L, ∀ D ∈ L, B ≠ D → |ψ B - ψ D| < adist (ar B) (ar D)
  btw : ∀ B ∈ L, ∀ D ∈ L, B ≠ D → adist (ar B) (ar D) < ψ B + ψ D → ∀ E ∈ L, E ≠ B → E ≠ D →
    adist (ar B) (ar E) + adist (ar E) (ar D) ≠ adist (ar B) (ar D)
/-- how many of the two ends of the arc of `B` are covered by no arc -/
def endCnt (L : Finset V3) (ar ψ : V3 → ℝ) (B : V3) : ℕ :=
  (if ∀ E ∈ L, ψ E ≤ adist (ar B + ψ B) (ar E) then 1 else 0) +
  (if ∀ E ∈ L, ψ E ≤ adist (ar B - ψ B) (ar E) then 1 else 0)
def ArcComb : Prop := ∀ (L : Finset V3) (ar ψ : V3 → ℝ), ArcSys L ar ψ → L.Nonempty →
  ∃ (n : ℕ) (u : Fin n → V3) (φ : Fin n → ℝ) (full : Fin n → Bool),
    n ≠ 0 ∧ Function.Injective u ∧ (∀ B, B ∈ L ↔ ∃ i, u i = B) ∧
    (∀ i, 0 < φ i) ∧ ∑ i, φ i = 2 * Real.pi ∧
    (∀ i, Real.cos (φ i) = Real.cos (ar (u (finRotate n i)) - ar (u i))) ∧
    (∀ i, full i = true → u i ≠ u (finRotate n i) ∧
      φ i = adist (ar (u i)) (ar (u (finRotate n i))) ∧ φ i < ψ (u i) + ψ (u (finRotate n i))) ∧
    (∀ i, full i = false → ψ (u i) + ψ (u (finRotate n i)) ≤ φ i) ∧
    (∀ F : V3 → V3 → ℝ, (∀ B D, F B D = F D B) →
      (∑ B ∈ L, ∑ D ∈ L, if B ≠ D ∧ adist (ar B) (ar D) < ψ B + ψ D then F B D else 0) =
        2 * ∑ i, if full i then F (u i) (u (finRotate n i)) else 0) ∧
    (∀ F : V3 → ℝ, (∑ B ∈ L, (endCnt L ar ψ B : ℝ) * F B) =
      ∑ i, if full i then 0 else F (u i) + F (u (finRotate n i)))

/-! ### ArcGeo.lean: the circle of points at distance `√2` from both ends of a bond -/
/-- the sites forming with `A C` a triangle of circumradius below `√2` -/
def link (S : Finset V3) (A C : V3) : Finset V3 := S.filter fun B => TriCell A B C
def ArcGeo : Prop := ∀ (S : Finset V3), Separated (S : Set V3) → ∀ A ∈ S, ∀ C ∈ S, A ≠ C →
  dist A C < 2 * Real.sqrt 2 → ∃ ar ψ : V3 → ℝ, ArcSys (link S A C) ar ψ ∧
    (∀ B ∈ link S A C, ψ B = at3 pyrDih A B C ∧
      (apexSet S A B C).ncard = endCnt (link S A C) ar ψ B) ∧
    (∀ B ∈ link S A C, ∀ D ∈ link S A C,
      at4 dih A B C D = adist (ar B) (ar D) ∧
      Real.cos (ar B - ar D) = perp (dist A C) (dist A B) (dist B C) (dist A D) (dist C D) (dist B D) /
        Real.sqrt (rad2 (dist A C) (dist A B) (dist B C) * rad2 (dist A C) (dist A D) (dist C D)) ∧
      (IsCell4 A B C D ↔ B ≠ D ∧ adist (ar B) (ar D) < ψ B + ψ D)) ∧
    (∀ B ∈ S, ∀ D ∈ S, IsCell4 A B C D → B ∈ link S A C ∧ D ∈ link S A C)

/-! ### Triple.lean: type 3 is a union of tetrahedra -/
def TripleCell : Prop := ∀ (S : Finset V3), Separated (S : Set V3) → ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S,
  A ≠ B → B ≠ C → A ≠ C →
  (¬ TriCell A B C → joinCell S {A, B, C} = ∅) ∧
  (TriCell A B C → (apexSet S A B C).Finite ∧
    joinCell S {A, B, C} = ⋃ y ∈ apexSet S A B C, openTet A B C y ∧
    (∀ y ∈ apexSet S A B C, AffineIndependent ℝ ![A, B, C, y]) ∧
    (apexSet S A B C).PairwiseDisjoint (fun y => openTet A B C y))

end
end KeplerHand.Vol
