module

public import KeplerHand.Graph.Count

/-! Chapter 2, Appendix A: further disk counts on a side `S` of a cycle (`SphereTri.Side`).
Notation of the paper: `r = S.card`, `t = T.edgesIn S`, `l = T.facesMeet S 2` (length of the
exterior walk of the internal graph), `m = (T.rim S).card` (distinct vertices on that walk),
`b - f = T.facesMeet S 1`. (A1) is `Side.count` and `t = 3r - 3 - l` is `Side.edges`, both in
`Graph/Count.lean`; no separating triangle and the four-cycle lemma are in `Contracts/NoSep.lean`.
The statements here are proved in `KeplerHand/Graph/Rim.lean`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} (T : SphereTri n)

open Classical in
/-- the vertices of `S` with a neighbor outside `S` -/
noncomputable def rim (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => ∃ w, w ∉ S ∧ T.Adj v w

/-- `C` is a chordless cycle, and not the boundary of a face: a connected set in which every
vertex has exactly two neighbors. -/
structure IsHole (C : Finset (Fin n)) : Prop where
  two : ∀ v ∈ C, T.k C v = 2
  conn : T.Conn C
  not_face : C ∉ T.faces
end SphereTri
open SphereTri

/-- `m ≤ l`, for at least two internal vertices. -/
def RimLe : Prop := ∀ (n : ℕ) (T : SphereTri n) (S : Finset (Fin n)), T.Side S →
  2 ≤ S.card → (T.rim S).card ≤ T.facesMeet S 2
/-- (F7), when the internal graph has a cycle: `5(r-m) - δ ≤ t - m + C(r-m, 2)`. Here `δ` counts
only vertices off the rim, and `r - m = (S \ T.rim S).card`. -/
def RimBound : Prop := ∀ (n : ℕ) (T : SphereTri n) (S : Finset (Fin n)), T.Side S →
  S.card ≤ T.edgesIn S →
  (T.rim S).card + ∑ v ∈ S \ T.rim S, T.deg v ≤
    T.edgesIn S + (S \ T.rim S).card.choose 2
/-- A chordless cycle that is not a face has two sides, and each of its edges
has one face on either side. -/
def HoleSides : Prop := ∀ (n : ℕ) (T : SphereTri n) (C : Finset (Fin n)), T.IsHole C →
  ∃ S S' : Finset (Fin n), T.Side S ∧ T.Side S' ∧ Disjoint S S' ∧ S ∪ S' = Cᶜ ∧
    (∀ a ∈ S, ∀ b ∈ S', ¬ T.Adj a b) ∧ T.facesMeet S 1 = C.card ∧ T.facesMeet S' 1 = C.card ∧
    ∀ c ∈ C, (∃ a ∈ S, T.Adj c a) ∧ ∃ a ∈ S', T.Adj c a
/-- No separating triangle when at most two vertices have degree four and all others have degree
at least five. Proved in `Graph/NoSep.lean`. -/
def NoSepTriangle : Prop := ∀ (n : ℕ) (T : SphereTri n), n = 12 ∨ n = 13 ∨ n = 14 →
  (∀ v, 4 ≤ T.deg v) → (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2 →
  ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → ({a, b, c} : Finset (Fin n)) ∈ T.faces

end KeplerHand
