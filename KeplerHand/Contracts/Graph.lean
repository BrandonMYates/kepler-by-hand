module

public import KeplerHand.Contracts.Ch4B

/-! Contracts of part Graph (Chapter 2, Appendix A). They hold for every `SphereTri`; no
directions are involved. `SphereTri.IsoTo` is defined in `Contracts/Ch4B.lean`.
`ExcessGeTwo` itself is in `Statements.lean`. -/

@[expose] public section

namespace KeplerHand

/-- The split icosahedron, (F1) of Chapter 4 and the graph of Chapter 9, Section 1.
Labels: `A₁=0, A₂=1, X=2, C₁=3, C₂=4, B₁=5, B₂=6, B₃=7, B₄=8, D₁=9, D₂=10, E₁=11, E₂=12`. -/
def splitFaces : Finset (Finset (Fin 13)) :=
  {{0, 2, 3}, {0, 3, 5}, {0, 5, 11}, {0, 6, 11}, {0, 4, 6}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4},
   {3, 5, 7}, {5, 9, 11}, {6, 10, 11}, {4, 6, 8}, {1, 3, 7}, {5, 7, 9}, {9, 10, 11}, {6, 8, 10},
   {1, 4, 8}, {1, 7, 12}, {7, 9, 12}, {9, 10, 12}, {8, 10, 12}, {1, 8, 12}}

/-- Lemma "graph", first item, in full: at excess two on thirteen vertices the graph is (F1). -/
def ExcessTwoIso : Prop := ∀ T : SphereTri 13, T.excess = 2 → T.IsoTo splitFaces

/-- Lemma "graph", first item, as printed. -/
def AppA13 : Prop := ∀ T : SphereTri 13, 2 ≤ T.excess ∧ (T.excess = 2 →
  ∃ a b x, a ≠ b ∧ T.deg a = 6 ∧ T.deg b = 6 ∧ ¬ T.Adj a b ∧ T.deg x = 4 ∧
    T.Adj x a ∧ T.Adj x b ∧ (∀ v, v ≠ a → v ≠ b → v ≠ x → T.deg v = 5) ∧
    ({x, a, b} : Finset (Fin 13)) ∉ T.faces)

/-- Second item, `H = 2` on fourteen vertices. -/
def AppA14Two : Prop := ∀ T : SphereTri 14, T.excess = 2 →
  ∃ a b, a ≠ b ∧ T.deg a = 6 ∧ T.deg b = 6 ∧ (∀ v, v ≠ a → v ≠ b → T.deg v = 5) ∧
    ¬ T.Adj a b ∧ ∀ v, ¬ (T.Adj v a ∧ T.Adj v b)

/-- Second item, `H = 3` on fourteen vertices. The names are chosen so that `c` is joined to
neither of the others. -/
def AppA14Three : Prop := ∀ T : SphereTri 14, T.excess = 3 →
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.deg a = 6 ∧ T.deg b = 6 ∧ T.deg c = 6 ∧
    (∀ v, v ≠ a → v ≠ b → v ≠ c → T.deg v = 4 ∨ T.deg v = 5) ∧
    (∃! x, T.deg x = 4) ∧ ¬ T.Adj a c ∧ ¬ T.Adj b c ∧
    (∀ v, T.deg v = 5 → ¬ (T.Adj v a ∧ T.Adj v b ∧ T.Adj v c)) ∧
    (T.Adj a b → ∀ x, T.deg x = 4 → T.Adj x a ∧ T.Adj x b ∧ ¬ T.Adj x c)

open Classical in
/-- Third item, `H = 4` on fourteen vertices. The set is `Ch2.nbrs T (6 ≤ T.deg ·) v`. -/
def AppA14Four : Prop := ∀ T : SphereTri 14, T.excess = 4 → ∀ v,
  (T.deg v ≤ 5 → (Finset.univ.filter fun a => T.Adj v a ∧ 6 ≤ T.deg a).card ≤ 3) ∧
  (T.deg v = 3 → (Finset.univ.filter fun a => T.Adj v a ∧ 6 ≤ T.deg a).card ≤ 2)

end KeplerHand
