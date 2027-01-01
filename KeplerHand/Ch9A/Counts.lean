module

public import KeplerHand.Ch9A.Data

/-! Chapter 9, section 1: the face counts (1), the vertex counts, and "all vertices with the same
letter have the same incidences by face type". Read off the drawing `splitFaces` with the labels
`lab`. Arithmetic on one given list of 22 faces. Nothing depends on this file; added in review. -/

@[expose] public section

namespace KeplerHand.Ch9

/-- the type of a face, as the multiset of its letters -/
def typ (f : Fin 22) : Multiset Lab := {lab (V f 0), lab (V f 1), lab (V f 2)}

/-- (1): the number `m_T` of faces of each type -/
theorem faceCounts :
    (Finset.univ.filter fun f => typ f = {.A, .C, .X}).card = 4 ∧
    (Finset.univ.filter fun f => typ f = {.A, .B, .C}).card = 4 ∧
    (Finset.univ.filter fun f => typ f = {.A, .B, .E}).card = 4 ∧
    (Finset.univ.filter fun f => typ f = {.B, .B, .C}).card = 2 ∧
    (Finset.univ.filter fun f => typ f = {.B, .D, .E}).card = 4 ∧
    (Finset.univ.filter fun f => typ f = {.B, .B, .D}).card = 2 ∧
    (Finset.univ.filter fun f => typ f = {.D, .D, .E}).card = 2 := by decide +kernel

/-- the vertex counts for `A, B, C, D, E, X` -/
theorem vertexCounts :
    (Finset.univ.filter fun v => lab v = .A).card = 2 ∧ (Finset.univ.filter fun v => lab v = .B).card = 4 ∧
    (Finset.univ.filter fun v => lab v = .C).card = 2 ∧ (Finset.univ.filter fun v => lab v = .D).card = 2 ∧
    (Finset.univ.filter fun v => lab v = .E).card = 2 ∧ (Finset.univ.filter fun v => lab v = .X).card = 1 := by
  decide +kernel

/-- vertices with the same letter have the same incidences by face type -/
theorem sameIncidences : ∀ v w : Fin 13, lab v = lab w → ∀ g : Fin 22,
    ((cor v).filter fun q => typ q.1 = typ g).card = ((cor w).filter fun q => typ q.1 = typ g).card := by
  decide +kernel

end KeplerHand.Ch9
