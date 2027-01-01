module

public import Mathlib

/-! Definitions shared by all parts of the formalization. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace KeplerHand

abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- `A_* = arccos (1/3)`. -/
noncomputable def Astar : ℝ := Real.arccos (1 / 3)
/-- `Y_d = d A_* - 2π`. -/
noncomputable def Y (d : ℕ) : ℝ := d * Astar - 2 * Real.pi
/-- `G = 2π - 5 A_*`. -/
noncomputable def Ggap : ℝ := 2 * Real.pi - 5 * Astar
/-- `B_n = (2n-4)(3A_* - π) - 4π`. -/
noncomputable def B (n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 4) * (3 * Astar - Real.pi) - 4 * Real.pi
/-- The contact dot `c(x,y)`; its arguments are radii `1+u`. -/
noncomputable def contact (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2 - 1) / (2 * x * y)

/-! ### A spherical triangle through its three dots. `tᵢ` is opposite corner `i`. -/

/-- The Gram determinant `D`. -/
def gramD (t₁ t₂ t₃ : ℝ) : ℝ := 1 + 2 * t₁ * t₂ * t₃ - t₁ ^ 2 - t₂ ^ 2 - t₃ ^ 2
/-- The angle opposite the first dot. Use cyclic order for the others:
`ang t₁ t₂ t₃`, `ang t₂ t₃ t₁`, `ang t₃ t₁ t₂`. -/
noncomputable def ang (t₁ t₂ t₃ : ℝ) : ℝ :=
  Real.arccos ((t₁ - t₂ * t₃) / (Real.sqrt (1 - t₂ ^ 2) * Real.sqrt (1 - t₃ ^ 2)))
/-- The signed angle `b₁ = (α₂ + α₃ - α₁)/2`. -/
noncomputable def sgnAng (t₁ t₂ t₃ : ℝ) : ℝ :=
  (ang t₂ t₃ t₁ + ang t₃ t₁ t₂ - ang t₁ t₂ t₃) / 2
/-- `h² ≥ h₀²` for the plane height, written without a division:
`h²/(1-h²) = D / (2 ∏ (1-tᵢ))`. -/
def HeightGe (h₀ t₁ t₂ t₃ : ℝ) : Prop :=
  0 < gramD t₁ t₂ t₃ ∧
    2 * h₀ ^ 2 * ((1 - t₁) * (1 - t₂) * (1 - t₃)) ≤ (1 - h₀ ^ 2) * gramD t₁ t₂ t₃

/-! ### Local configurations -/

structure IsLocal {n : ℕ} (p : Fin n → V3) : Prop where
  one_le : ∀ i, 1 ≤ ‖p i‖
  le : ∀ i, ‖p i‖ ≤ 1.26
  sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)

noncomputable def lift {n : ℕ} (p : Fin n → V3) (i : Fin n) : ℝ := ‖p i‖ - 1
noncomputable def dir {n : ℕ} (p : Fin n → V3) (i : Fin n) : V3 := ‖p i‖⁻¹ • p i
noncomputable def U {n : ℕ} (p : Fin n → V3) : ℝ := ∑ i, lift p i
/-- Every direction sees some `vᵢ` with dot greater than `.63`. -/
def Covers {n : ℕ} (p : Fin n → V3) : Prop :=
  ∀ v : V3, ‖v‖ = 1 → ∃ i, (0.63 : ℝ) < inner ℝ v (dir p i)

/-! ### Combinatorial triangulations of the sphere -/

/-- A simple triangulation with vertex set `Fin n`, all of it combinatorial. The sphere is
encoded by a connected graph, one link cycle at each vertex and Euler characteristic two. -/
structure SphereTri (n : ℕ) where
  faces : Finset (Finset (Fin n))
  card_face : ∀ f ∈ faces, f.card = 3
  /-- every edge lies on exactly two faces -/
  edge_two : ∀ f ∈ faces, ∀ e ⊆ f, e.card = 2 → (faces.filter (e ⊆ ·)).card = 2
  /-- the link of `v` is connected; with `edge_two` it is a cycle -/
  link_conn : ∀ v, ((SimpleGraph.fromRel
      (fun a b : Fin n => ({v, a, b} : Finset (Fin n)) ∈ faces ∧ a ≠ v ∧ b ≠ v)).induce
      {a | a ≠ v ∧ ∃ f ∈ faces, v ∈ f ∧ a ∈ f}).Connected
  conn : (SimpleGraph.fromRel
      (fun a b : Fin n => ∃ f ∈ faces, a ∈ f ∧ b ∈ f)).Connected
  card_faces : faces.card + 4 = 2 * n

namespace SphereTri
variable {n : ℕ} (T : SphereTri n)
def Adj (a b : Fin n) : Prop := a ≠ b ∧ ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f
def deg (v : Fin n) : ℕ := (T.faces.filter (v ∈ ·)).card
/-- the degree excess `H` -/
def excess : ℕ := ∑ v, (T.deg v - 5)
end SphereTri

/-- The dot of two directions. -/
noncomputable def dot {n : ℕ} (p : Fin n → V3) (i j : Fin n) : ℝ := inner ℝ (dir p i) (dir p j)
/-- The spherical angle at `i` in the triangle `i j k`. -/
noncomputable def angAt {n : ℕ} (p : Fin n → V3) (i j k : Fin n) : ℝ :=
  ang (dot p j k) (dot p k i) (dot p i j)
/-- The signed angle `b` belonging to corner `i`, that is to the edge `j k`. -/
noncomputable def sgnAt {n : ℕ} (p : Fin n → V3) (i j k : Fin n) : ℝ :=
  sgnAng (dot p j k) (dot p k i) (dot p i j)
/-- The angle at `v` in the face `f`. The sum has two equal terms, one for each order. -/
noncomputable def faceAng {n : ℕ} (p : Fin n → V3) (v : Fin n) (f : Finset (Fin n)) : ℝ :=
  (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, angAt p v a b) / 2

/-- `T` is a triangulated hull of the directions of `p`, together with the facts about its
angles that later chapters use. All fields are proved in `KeplerHand/Hull`. -/
structure IsHullTri {n : ℕ} (p : Fin n → V3) (T : SphereTri n) : Prop where
  /-- supporting planes at height greater than `.63` -/
  support : ∀ f ∈ T.faces, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 0.63 < h ∧
    (∀ i ∈ f, inner ℝ m (dir p i) = h) ∧ (∀ i, inner ℝ m (dir p i) ≤ h)
  /-- the same height bound in terms of the dots -/
  height : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → {i, j, k} ∈ T.faces →
    HeightGe 0.63 (dot p j k) (dot p k i) (dot p i j)
  angle_sum : ∀ v, ∑ f ∈ T.faces.filter (v ∈ ·), faceAng p v f = 2 * Real.pi
  /-- Lemma "signed" of Chapter 2: the two signed angles opposite an edge -/
  signed : ∀ a b c d, a ≠ b → c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    {a, b, c} ∈ T.faces → {a, b, d} ∈ T.faces → 0 ≤ sgnAt p c a b + sgnAt p d a b

end KeplerHand
