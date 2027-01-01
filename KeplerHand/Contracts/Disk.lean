module

public import KeplerHand.Defs

/-! Chapter 2, Appendix A: the disk counts (A1) in a form that needs no curves.

A side of a cycle is taken to be a set `S` of vertices such that `S` and its complement both
induce connected graphs. All topology is in one formula, `EulerSides`; (A1), the bound
`t ≤ 3r - 3 - l` for the internal graph, and the fact that a chordless cycle has exactly two
sides are counts that follow from it. -/

@[expose] public section

namespace KeplerHand.SphereTri
variable {n : ℕ} (T : SphereTri n)

/-- the 1-skeleton -/
def graph : SimpleGraph (Fin n) where
  Adj := T.Adj
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- number of components of the graph induced on `S` -/
noncomputable def comps (S : Finset (Fin n)) : ℕ :=
  Nat.card (T.graph.induce (S : Set (Fin n))).ConnectedComponent
/-- `t`: number of edges with both ends in `S` -/
def edgesIn (S : Finset (Fin n)) : ℕ :=
  ((S.powersetCard 2).filter fun e => ∃ f ∈ T.faces, e ⊆ f).card
/-- number of faces with exactly `j` corners in `S`. For `j = 2` this is the length `l` of the
exterior walk of the graph on `S`; for `j = 1` it is `b - f` in (A1). -/
def facesMeet (S : Finset (Fin n)) (j : ℕ) : ℕ := (T.faces.filter fun f => (f ∩ S).card = j).card

end SphereTri

/-- Euler's formula and duality in the sphere: for a set `S` of vertices, neither empty nor
everything, `r - t + φ = c(S) + 1 - c(Sᶜ)`, where `φ` counts the faces inside `S`. -/
def EulerSides : Prop := ∀ (n : ℕ) (T : SphereTri n) (S : Finset (Fin n)),
  S.Nonempty → Sᶜ.Nonempty →
  (S.card : ℤ) - T.edgesIn S + T.facesMeet S 3 = T.comps S + 1 - T.comps Sᶜ

end KeplerHand
