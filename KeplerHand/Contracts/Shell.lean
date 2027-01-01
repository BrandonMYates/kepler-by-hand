module

public import KeplerHand.Defs

/-! Contracts of the first part of the proof of Theorem 24.1 (`Section 24`, "Twelve directions with a
gap"): "Covering", "Triangulation" and (24.2) `eq:shellrange`. Proved in `KeplerHand/Cons/`:
`Gaps.lean` (the gaps around a point), `ShellCover.lean`, `ShellTri.lean`.
`m = .207`; a contact is a dot equal to `1/2`. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
namespace KeplerHand

/-- Twelve unit vectors, any two with dot product `1/2` or at most `m = .207`. -/
structure IsShell (v : Fin 12 → V3) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  gap : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2 ∨ ⟪v i, v j⟫ ≤ 0.207

/-- `X(x,y,z)`: the angle between the sides `x` and `y`, opposite `z`. -/
noncomputable def angX (x y z : ℝ) : ℝ :=
  Real.arccos ((z - x * y) / Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)))

/-- The angle at the corner `x` of the face `f`. The sum has two equal terms, one for each order. -/
noncomputable def angFace {n : ℕ} (v : Fin n → V3) (x : Fin n) (f : Finset (Fin n)) : ℝ :=
  (∑ a ∈ f.erase x, ∑ b ∈ (f.erase x).erase a, angX ⟪v x, v a⟫ ⟪v x, v b⟫ ⟪v a, v b⟫) / 2

/-- `T` is a triangulated hull of the twelve points. -/
structure IsShellTri (v : Fin 12 → V3) (T : SphereTri 12) : Prop where
  /-- every face lies in a supporting plane at height `h > 1/2` -/
  support : ∀ f ∈ T.faces, ∃ (m : V3) (h : ℝ), ‖m‖ = 1 ∧ 1 / 2 < h ∧
    (∀ i ∈ f, ⟪m, v i⟫ = h) ∧ (∀ i, ⟪m, v i⟫ ≤ h)
  angle_sum : ∀ x, ∑ f ∈ T.faces.filter (x ∈ ·), angFace v x f = 2 * Real.pi
  /-- the two faces on an edge lie on opposite sides of the plane of the edge and the origin -/
  opposite : ∀ a b c d, c ≠ d → ({a, b, c} : Finset (Fin 12)) ∈ T.faces →
    ({a, b, d} : Finset (Fin 12)) ∈ T.faces →
    ∃ w : V3, ⟪w, v a⟫ = 0 ∧ ⟪w, v b⟫ = 0 ∧ ⟪w, v c⟫ < 0 ∧ 0 < ⟪w, v d⟫
  /-- every contact is an edge -/
  contact_edge : ∀ a b, a ≠ b → ⟪v a, v b⟫ = 1 / 2 → T.Adj a b
  /-- every triangle of three mutual contacts is a face -/
  contact_face : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → ⟪v a, v b⟫ = 1 / 2 → ⟪v b, v c⟫ = 1 / 2 →
    ⟪v a, v c⟫ = 1 / 2 → ({a, b, c} : Finset (Fin 12)) ∈ T.faces
  /-- `D > 0` in every face -/
  gram_pos : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ T.faces →
    0 < gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫
  /-- (eq:shellrange), first and second parts, and the consequence for two contacts -/
  dot_gt : ∀ a b, T.Adj a b → -(1 / 2) < ⟪v a, v b⟫
  sum_gt : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ T.faces →
    -(3 / 8) < ⟪v a, v b⟫ + ⟪v b, v c⟫ + ⟪v c, v a⟫
  third_gt : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ T.faces → ⟪v c, v a⟫ = 1 / 2 →
    ⟪v b, v c⟫ = 1 / 2 → -(1 / 3) < ⟪v a, v b⟫
  /-- (eq:shellrange), third part: `h² = D / (D + 2(1-x)(1-y)(1-z)) > 1/4` -/
  height : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ T.faces → ∀ (m : V3) (h : ℝ), ‖m‖ = 1 →
    ⟪m, v a⟫ = h → ⟪m, v b⟫ = h → ⟪m, v c⟫ = h →
    h ^ 2 = gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ / (gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ +
      2 * ((1 - ⟪v b, v c⟫) * (1 - ⟪v c, v a⟫) * (1 - ⟪v a, v b⟫)))
  height_gt : ∀ a b c, ({a, b, c} : Finset (Fin 12)) ∈ T.faces →
    1 / 4 < gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ / (gramD ⟪v b, v c⟫ ⟪v c, v a⟫ ⟪v a, v b⟫ +
      2 * ((1 - ⟪v b, v c⟫) * (1 - ⟪v c, v a⟫) * (1 - ⟪v a, v b⟫)))
  /-- the cones over the faces cover space -/
  cover : ∀ p : V3, ∃ f ∈ T.faces, ∃ c : Fin 12 → ℝ, (∀ i, 0 ≤ c i) ∧ p = ∑ i ∈ f, c i • v i
  /-- the cones over two different faces have disjoint interiors -/
  disjoint : ∀ f ∈ T.faces, ∀ g ∈ T.faces, f ≠ g →
    Disjoint (interior {x : V3 | ∃ c : Fin 12 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ f, c i • v i})
      (interior {x : V3 | ∃ c : Fin 12 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ g, c i • v i})

/-- "Contacts at a point": every point has at most four contacts. -/
def ShellFour : Prop := ∀ v, IsShell v → ∀ i,
  (Finset.univ.filter fun j => j ≠ i ∧ ⟪v i, v j⟫ = 1 / 2).card ≤ 4
/-- "Covering." -/
def ShellCovers : Prop := ∀ v, IsShell v → ∀ p : V3, ‖p‖ = 1 → ∃ i, 1 / 2 < ⟪p, v i⟫
/-- "Triangulation." A `SphereTri 12` has `20` faces and `30` edges (`Cons/ShellTri.lean`). -/
def ShellTriExists : Prop := ∀ v, IsShell v → ∃ T, IsShellTri v T

/-- The gaps around `x`: the points `w i`, seen from `x` in distinct directions, in cyclic order
`w (σ 0), w (σ 1), …` with successive gaps `g i > 0` of sum `2π`. The gap `g i` is the angle `X` of
its two points, or `2π` minus it. -/
def GapsExist : Prop := ∀ (k : ℕ) (x : V3) (w : Fin (k + 2) → V3), ‖x‖ = 1 → (∀ i, ‖w i‖ = 1) →
  (∀ i, ⟪x, w i⟫ ^ 2 < 1) → (∀ i j, i ≠ j → angX ⟪x, w i⟫ ⟪x, w j⟫ ⟪w i, w j⟫ ≠ 0) →
  ∃ (σ : Equiv.Perm (Fin (k + 2))) (g : Fin (k + 2) → ℝ), (∀ i, 0 < g i) ∧
    ∑ i, g i = 2 * Real.pi ∧ ∀ i, Real.cos (g i) =
      (⟪w (σ i), w (σ (i + 1))⟫ - ⟪x, w (σ i)⟫ * ⟪x, w (σ (i + 1))⟫) /
        Real.sqrt ((1 - ⟪x, w (σ i)⟫ ^ 2) * (1 - ⟪x, w (σ (i + 1))⟫ ^ 2))

end KeplerHand
