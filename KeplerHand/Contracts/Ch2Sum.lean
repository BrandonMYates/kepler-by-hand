module

public import KeplerHand.Statements
public import KeplerHand.Contracts.Ch2Loc

/-! Contracts of Chapter 2, section 2 (`Hand14.tex`): the summation (5) for any `n`, and the
counts at a vertex. Labels, weights, prices, `Cedge` and the local inequality (4),
`TriangleIneq`, are in `Contracts/Ch2Loc.lean`. Everything here is proved in `Ch2Sum.lean`. -/

@[expose] public section

namespace KeplerHand
namespace Ch2

/-! ### Summation over the sphere, any number of points -/

/-- General summation. `W` are any vertex weights, `P v f` any price at `v` in the face `f`
(with its lift already multiplied in, or any other term), `C a b` any nonnegative symmetric
edge coefficient. If the local inequality holds on every face, the sum has the edge terms
removed. -/
def SphereSum : Prop := ∀ (n : ℕ) (p : Fin n → V3) (T : SphereTri n), IsHullTri p T →
  ∀ (W : Fin n → ℝ) (P : Fin n → Finset (Fin n) → ℝ) (C : Fin n → Fin n → ℝ),
  (∀ a b, 0 ≤ C a b) → (∀ a b, C a b = C b a) →
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ({i, j, k} : Finset (Fin n)) ∈ T.faces →
    0 ≤ (W i * (angAt p i j k - Astar) + P i {i, j, k} - C j k * sgnAt p i j k)
      + (W j * (angAt p j k i - Astar) + P j {i, j, k} - C k i * sgnAt p j k i)
      + (W k * (angAt p k i j - Astar) + P k {i, j, k} - C i j * sgnAt p k i j)) →
  0 ≤ ∑ v, (W v * (2 * Real.pi - T.deg v * Astar)
            + ∑ f ∈ T.faces.filter (v ∈ ·), P v f)

/-- The price at `v` in the face `f` under the labelling `l`. The sum over the ordered pairs
of the other two vertices has two equal terms. -/
noncomputable def facePrice {n : ℕ} (l : Fin n → Lab) (v : Fin n) (f : Finset (Fin n)) : ℝ :=
  (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, price (l v) (l a) (l b)) / 2
/-- `M_v^* = ∑_{f ∋ v} p_{f v} - s_v Y_{d_v}`. -/
noncomputable def Mstar {n : ℕ} (T : SphereTri n) (l : Fin n → Lab) (v : Fin n) : ℝ :=
  ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f - sl (l v) * Y (T.deg v)
/-- Every face is one of the five rows. -/
def GoodLab {n : ℕ} (T : SphereTri n) (l : Fin n → Lab) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ({i, j, k} : Finset (Fin n)) ∈ T.faces →
    Allowed (l i) (l j) (l k)

/-- **(5)** for any `n` and any good labelling. -/
def Sum5 : Prop := ∀ (n : ℕ) (p : Fin n → V3) (T : SphereTri n) (l : Fin n → Lab),
  IsLocal p → IsHullTri p T → U p ≤ 0.52 → GoodLab T l →
  B n + ∑ v, (wt (l v) - 1) * Y (T.deg v) ≤ ∑ v, Mstar T l v * lift p v

/-! ### Counting at a vertex -/

open Classical in
/-- the number `k` of neighbors of `v` in the set `S` -/
noncomputable def nbrs {n : ℕ} (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun a => T.Adj v a ∧ S a).card
open Classical in
/-- the number `q` of faces at `v` whose other two vertices lie in `S` -/
noncomputable def pairs {n : ℕ} (T : SphereTri n) (S : Fin n → Prop) (v : Fin n) : ℕ :=
  (T.faces.filter fun f => v ∈ f ∧ ∀ a ∈ f, a ≠ v → S a).card
open Classical in
/-- Link counts: `q ≤ k ≤ d`, and `q ≤ k-1` for `0 < k < d`; among the `d` faces at `v`
exactly `2(k-q)` have one other vertex in `S`. Also `3 ≤ d`, and Euler's `∑ d = 6n - 12`. -/
def LinkCounts : Prop := ∀ (n : ℕ) (T : SphereTri n), 2 ≤ n →
  (∀ v, 3 ≤ T.deg v) ∧ (∑ v, T.deg v + 12 = 6 * n) ∧
  ∀ (S : Fin n → Prop) (v : Fin n),
    nbrs T S v ≤ T.deg v ∧ pairs T S v ≤ nbrs T S v ∧
    (0 < nbrs T S v → nbrs T S v < T.deg v → pairs T S v + 1 ≤ nbrs T S v) ∧
    (T.faces.filter fun f => v ∈ f ∧ (∃ a ∈ f, a ≠ v ∧ S a) ∧ ∃ a ∈ f, a ≠ v ∧ ¬ S a).card
      + 2 * pairs T S v = 2 * nbrs T S v

end Ch2
end KeplerHand
