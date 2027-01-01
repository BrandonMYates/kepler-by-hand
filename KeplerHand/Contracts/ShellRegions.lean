module

public import KeplerHand.Contracts.Shell

/-! Contracts for "The area budget" and "Seven long edges" in the proof of Theorem 24.1.
Shared by ShellArea (budget, scalar facts), ShellSeven (regions, count), ShellSix.
Points and triangulation: `IsShell`, `IsShellTri`, `angX` of Contracts/Shell.lean. -/

@[expose] public section

open Finset
open scoped RealInnerProductSpace
namespace KeplerHand
namespace Shell

/-- `σ = 3 A_* - π`, the area of the equilateral triangle -/
noncomputable def sig : ℝ := 3 * Astar - Real.pi
/-- `B = π - A_*` -/
noncomputable def Bs : ℝ := Real.pi - Astar
/-- `C = 2π - 3 A_*` -/
noncomputable def Cs : ℝ := 2 * Real.pi - 3 * Astar
/-- `g(z) = X(1/2,1/2,z)` -/
noncomputable def g (z : ℝ) : ℝ := angX (1 / 2) (1 / 2) z
/-- `F(x,y,z)`: the excess of the area over `σ` -/
noncomputable def F (x y z : ℝ) : ℝ := angX x y z + angX y z x + angX z x y - Real.pi - sig

variable (v : Fin 12 → V3) (T : SphereTri 12)

/-- a contact -/
def Contact (i j : Fin 12) : Prop := i ≠ j ∧ ⟪v i, v j⟫ = 1 / 2

open Classical in
/-- the long sides of a face, as pairs -/
noncomputable def longSides (f : Finset (Fin 12)) : Finset (Finset (Fin 12)) :=
  (f.powersetCard 2).filter fun e => ∃ a b, e = {a, b} ∧ a ≠ b ∧ ¬ Contact v a b
open Classical in
/-- the long edges of the triangulation; `k` is their number -/
noncomputable def longEdges : Finset (Finset (Fin 12)) := T.faces.biUnion (longSides v)
/-- `N_j`: the number of triangles with `j` long sides -/
noncomputable def N (j : ℕ) : ℕ := (T.faces.filter fun f => (longSides v f).card = j).card

/-- ShellArea: the areas of the twenty triangles add to `4π`; written with `F`. `s f` is the area
excess of the face `f`, the same in every order of its corners. -/
def AreaSum : Prop := ∀ v T, IsShell v → IsShellTri v T → ∃ s : Finset (Fin 12) → ℝ,
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ T.faces →
    s {a, b, c} = F ⟪v a, v b⟫ ⟪v b, v c⟫ ⟪v c, v a⟫) ∧
  ∑ f ∈ T.faces, s f = 4 * Real.pi - 20 * sig
/-- ShellArea: (eq:shelldiag) for the diagonal `ab` that is an edge -/
def Diag : Prop := ∀ v T, IsShell v → IsShellTri v T → ∀ a b c d, a ≠ b → c ≠ d →
  {a, b, c} ∈ T.faces → {a, b, d} ∈ T.faces →
  Contact v a c → Contact v b c → Contact v a d → Contact v b d → 0 ≤ ⟪v a, v b⟫
/-- ShellArea: "It follows that `k = 6`, or `k = 7` and `N₂ + 2N₃ ≤ 1`." -/
def Budget : Prop := ∀ v T, IsShell v → IsShellTri v T → (longEdges v T).card = 6 ∨
  ((longEdges v T).card = 7 ∧ N v T 2 + 2 * N v T 3 ≤ 1)
/-- ShellSeven: "Hence `k = 6`." -/
def NotSeven : Prop := ∀ v T, IsShell v → IsShellTri v T → N v T 2 + 2 * N v T 3 ≤ 1 →
  (longEdges v T).card ≠ 7

/-! ### Scalar facts used by ShellSeven (numerical bounds) -/

/-- the values printed after the theorem -/
def Consts : Prop := 1.2309 < Astar ∧ Astar < 1.2310 ∧ 1.9106 < Bs ∧ Bs < 1.9107 ∧
  2.5902 < Cs ∧ Cs < 2.5904 ∧ 1.5406 < 4 * Real.pi - 20 * sig ∧ 4 * Real.pi - 20 * sig < 1.5407
/-- quadrilateral angles: `1.62 < g < 2.17` on `[-.172, m]` -/
def QuadRange : Prop := ∀ x, -0.172 ≤ x → x ≤ 0.207 → 1.62 < g x ∧ g x < 2.17
/-- (eq:shelladj), with `y = -x/(1+x)` for the other diagonal -/
def QuadAdj : Prop := ∀ x y, -0.172 < x → x ≤ 0.207 → -0.172 < y → y ≤ 0.207 → (1 + x) * (1 + y) = 1 →
  g x + g y ≤ 2 * Bs - 0.03 * x ^ 2
/-- table of "The area budget", `NNS` with `x ≥ 0` -/
def AreaNNS : Prop := ∀ x, 0 ≤ x → x ≤ 0.207 → 0.1025 ≤ F x (1 / 2) (1 / 2)
/-- after (eq:shellpent): "Then `x, y > .12`" -/
def PentDots : Prop := ∀ x y, -(1 / 3) < x → x ≤ y → y ≤ 0.207 → 0 < gramD x y (1 / 2) →
  F x (1 / 2) (1 / 2) + F x y (1 / 2) + F y (1 / 2) (1 / 2) < 0.516 → 0.12 < x
/-- the four ranges printed for `x, y ∈ [.12, m]` -/
def PentAngles : Prop := ∀ x y, 0.12 ≤ x → x ≤ 0.207 → 0.12 ≤ y → y ≤ 0.207 →
  (1.62 < g x ∧ g x < 1.76) ∧ (1.033 < angX x (1 / 2) (1 / 2) ∧ angX x (1 / 2) (1 / 2) < 1.085) ∧
  (1.39 < angX (1 / 2) x y ∧ angX (1 / 2) x y < 1.56) ∧ (1.05 < angX x y (1 / 2) ∧ angX x y (1 / 2) < 1.08)

/-! ### The regions, and what the count uses of them -/

/-- The regions left after removing the long edges, seen from the points. At the point `v` there are
`t v` corners of triangles, the quadrilateral angles `q v`, and, if `v ∈ P`, one angle `w v` of the
pentagon (`P = ∅` if there is no pentagon). `C` is the contact relation. -/
structure Regions (C : Fin 12 → Fin 12 → Prop) (P : Finset (Fin 12)) (t : Fin 12 → ℕ)
    (q : Fin 12 → Multiset ℝ) (w : Fin 12 → ℝ) : Prop where
  symm : ∀ a b, C a b → C b a
  irrefl : ∀ a, ¬ C a a
  /-- the angles at `v` add to `2π` -/
  sum : ∀ v, t v * Astar + (q v).sum + (if v ∈ P then w v else 0) = 2 * Real.pi
  range : ∀ v, ∀ θ ∈ q v, 1.62 < θ ∧ θ < 2.17
  /-- as many contacts as corners at `v` -/
  contacts : ∀ v, ∃ S : Finset (Fin 12), (∀ u, u ∈ S ↔ C v u) ∧
    S.card = t v + Multiset.card (q v) + (if v ∈ P then 1 else 0)
  /-- "With 23 contacts" -/
  total : ∑ v, (t v + Multiset.card (q v) + (if v ∈ P then 1 else 0)) = 46
  /-- at a point off the pentagon without triangles both regions on each contact are quadrilaterals;
  (eq:shelladj) for the corners at the two ends -/
  adj : ∀ v u, C v u → v ∉ P → t v = 0 → ∃ θ₁ θ₂ ψ₁ ψ₂ : ℝ, ψ₁ ::ₘ ψ₂ ::ₘ 0 ≤ q u ∧ θ₁ ∈ q v ∧ θ₂ ∈ q v ∧
    θ₁ + ψ₁ ≤ 2 * Bs ∧ θ₂ + ψ₂ ≤ 2 * Bs

/-- `N₂ = 0`: seven quadrilaterals and six triangles -/
def CountQuads : Prop := ∀ C t q w, Regions C ∅ t q w → ∑ v, t v = 18 → False
/-- `N₂ = 1`: the pentagon `o a b c d`, five quadrilaterals and seven triangles. `bc` says that the
region across `bc` is common to `b` and `c`. -/
def CountPent : Prop := ∀ C t q w (o a b c d : Fin 12), [o, a, b, c, d].Nodup →
  Regions C {o, a, b, c, d} t q w → ∑ v, t v = 21 →
  (1.62 < w a ∧ w a < 1.76) → (1.62 < w d ∧ w d < 1.76) →
  (2.42 < w b ∧ w b < 2.65) → (2.42 < w c ∧ w c < 2.65) → (3.10 < w o ∧ w o < 3.26) →
  (q b = 0 → 1 ≤ t c) → (q c = 0 → 1 ≤ t b) → False

end Shell
end KeplerHand
