module

public import KeplerHand.Contracts.VolSigns

/-! Chapter 23, Section 1: the finite list of cells.

Cells are listed by **ordered** corners, so sums over cells carry the factors `1/24`, `1/6`, `1/2`. By the paper's
argument the type 4 cells are exactly the 4-tuples of sites that satisfy `IsCell4`, and the bases of the type 3 cells are
triples that satisfy `TriOK`, each with 0, 1 or 2 sides (`free`) where the apex is not cut off. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real MeasureTheory

noncomputable section
open scoped Classical

/-- No independent subset of `S` has circumradius `√2`. -/
def Generic (S : Finset V3) : Prop := ∀ T ⊆ S, T.Nonempty →
  AffineIndependent ℝ (fun v : T => (v : V3)) →
  ∀ c ∈ affineSpan ℝ (T : Set V3), ¬ ∀ v ∈ T, dist v c = √2

/-- Any function of the six lengths, at the corners `A B C D`. -/
def at4 (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (A B C D : V3) : ℝ :=
  F (dist A C) (dist A B) (dist B C) (dist A D) (dist C D) (dist B D)
/-- Any function of the three lengths, at the corners `A B C`. -/
def at3 (F : ℝ → ℝ → ℝ → ℝ) (A B C : V3) : ℝ := F (dist A C) (dist A B) (dist B C)
def TriCell (A B C : V3) : Prop := TriOK (dist A C) (dist A B) (dist B C)

/-- Sum over ordered type 4 cells. -/
def tetSum (S : Finset V3) (F : V3 → V3 → V3 → V3 → ℝ) : ℝ :=
  ∑ A ∈ S, ∑ B ∈ S, ∑ C ∈ S, ∑ D ∈ S, if IsCell4 A B C D then F A B C D else 0

/-- The cells of `S` and the three totals. -/
structure Cells (S : Finset V3) where
  /-- number of type 3 cells over the triangle `A B C` -/
  free : V3 → V3 → V3 → ℕ
  /-- total angle of the type 2 cells around the bond `v w` -/
  arc : V3 → V3 → ℝ
  /-- total solid angle of the type 1 cells at `v` -/
  sph : V3 → ℝ
  free_swap₁ : ∀ A B C, free A B C = free B A C
  free_swap₂ : ∀ A B C, free A B C = free A C B
  free_tri : ∀ A B C, free A B C ≠ 0 → A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ TriCell A B C
  arc_symm : ∀ v w, arc v w = arc w v
  arc_nonneg : ∀ v w, 0 ≤ arc v w
  arc_bond : ∀ v w, arc v w ≠ 0 → v ∈ S ∧ w ∈ S ∧ v ≠ w ∧ dist v w < 2 * √2
  sph_nonneg : ∀ v, 0 ≤ sph v
  /-- the volume is the sum over the cells -/
  vol : (volume (⋃ v ∈ S, Metric.ball v √2)).toReal =
    tetSum S (at4 fun x p q a b z => tetW x p q a b z / 6) / 24
    + (∑ A ∈ S, ∑ B ∈ S, ∑ C ∈ S, free A B C * at3 pyrVol A B C) / 6
    + (∑ v ∈ S, ∑ w ∈ S, dist v w / 2 * (2 - (dist v w / 2) ^ 2) / 3 * arc v w) / 2
    + ∑ v ∈ S, 2 * √2 / 3 * sph v
  /-- the solid angles at each site add to `4π` -/
  solid : ∀ v ∈ S,
    (∑ B ∈ S, ∑ C ∈ S, ∑ D ∈ S, if IsCell4 v B C D then at4 solidA v B C D else 0) / 6
    + (∑ B ∈ S, ∑ C ∈ S, free v B C * at3 pyrSolid v B C) / 2
    + ∑ w ∈ S, (1 - dist v w / 2 / √2) * arc v w
    + sph v = 4 * π
  /-- one turn around each bond: a `Turn` whose steps are exactly the cells at the bond -/
  turn : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → dist v w < 2 * √2 →
    ∃ (T : Turn (dist v w)) (u : Fin T.n → V3),
      (∀ i, u i ∈ S ∧ u i ≠ v ∧ u i ≠ w) ∧ Function.Injective u ∧
      (∀ i, T.a i = dist v (u i) ∧ T.b i = dist w (u i) ∧
        T.z i = dist (u i) (u (finRotate T.n i))) ∧
      (T.n = 0 → arc v w = 2 * π) ∧
      (T.n ≠ 0 → arc v w = ∑ i, if T.full i then 0 else T.arc i) ∧
      (∀ F : V3 → V3 → ℝ, (∀ B D, F B D = F D B) →
        (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then F B D else 0) =
          2 * ∑ i, if T.full i then F (u i) (u (finRotate T.n i)) else 0) ∧
      (∀ F : V3 → ℝ, (∑ B ∈ S, free v B w * F B) =
          ∑ i, if T.full i then 0 else F (u i) + F (u (finRotate T.n i)))

/-! ### Contracts -/

/-- Section 1, "Cutting the union" and "One turn around a bond". (VolCells.) -/
def CellsExist : Prop := ∀ S : Finset V3, Separated (S : Set V3) → Generic S → Nonempty (Cells S)

/-- What the signs give for one generic set. (VolSigns.) -/
def DeficitOfSigns : Prop := SignA4 → GapBounds → TurnSign → CellsExist → VolumeDeficit

end
end Vol
end KeplerHand
