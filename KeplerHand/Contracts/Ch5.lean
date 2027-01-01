module

public import KeplerHand.Contracts.Ch4B

/-! Contract of part Ch5 (Chapter 5, "The ring for three units of excess"): the triangulations
on thirteen vertices with excess three, as explicit face lists. `SphereTri.IsoTo` is the relation
defined in `Contracts/Ch4B.lean`.

Ring labels (Chapters 5 and 8): `A = 0`, `R₀,…,R₅ = 1,…,6`, `S₀,…,S₅ = 7,…,12`.
Insertion labels (Chapter 7): `T = 0`; its neighbors `P₁,P₂,P₃ = 1,2,3`; the exterior vertices
`F₁,F₂,F₃ = 4,5,6`, with `Fᵢ` opposite the base `PⱼPₖ`; `A₁,A₂,A₃ = 7,8,9`, the fifth neighbor of
`Pᵢ` in the old graph; `B₁,B₂,B₃ = 10,11,12`, the triangle opposite `P₁P₂P₃`, `Bᵢ` next to `Fᵢ`. -/

@[expose] public section

namespace KeplerHand

/-- The degree-three insertion. High vertices `1,2,3`. -/
def insertionFaces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 6}, {1, 3, 5}, {1, 5, 7}, {1, 6, 7}, {2, 3, 4}, {2, 4, 8},
   {2, 6, 8}, {3, 4, 9}, {3, 5, 9}, {4, 8, 10}, {4, 9, 10}, {5, 7, 11}, {5, 9, 11}, {6, 7, 12}, {6, 8, 12},
   {7, 11, 12}, {8, 10, 12}, {9, 10, 11}, {10, 11, 12}}

/-- Fan, `x = 1`. Highs `0, 1, 7`; fours `2, 12`. -/
def ringFanFaces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 6}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {1, 2, 8}, {1, 6, 12}, {1, 7, 8},
   {1, 7, 12}, {2, 3, 8}, {3, 4, 9}, {3, 8, 9}, {4, 5, 10}, {4, 9, 10}, {5, 6, 11}, {5, 10, 11}, {6, 11, 12},
   {7, 8, 9}, {7, 9, 10}, {7, 10, 11}, {7, 11, 12}}

/-- Opposite ears, `x = 1`. Highs `0, 1, 10`; fours `2, 11`. -/
def ringEars1Faces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 6}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {1, 2, 8}, {1, 6, 12}, {1, 7, 8},
   {1, 7, 12}, {2, 3, 8}, {3, 4, 9}, {3, 8, 9}, {4, 5, 10}, {4, 9, 10}, {5, 6, 11}, {5, 10, 11}, {6, 11, 12},
   {7, 8, 9}, {7, 9, 10}, {7, 10, 12}, {10, 11, 12}}

/-- Opposite ears, `x = 2`. Highs `0, 1, 10`; fours `3, 12`. -/
def ringEars2Faces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 6}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {1, 2, 8}, {1, 6, 12}, {1, 7, 8},
   {1, 7, 12}, {2, 3, 9}, {2, 8, 9}, {3, 4, 9}, {4, 5, 10}, {4, 9, 10}, {5, 6, 11}, {5, 10, 11}, {6, 11, 12},
   {7, 8, 10}, {7, 10, 11}, {7, 11, 12}, {8, 9, 10}}

/-- No independent set of vertices has total excess three or more. -/
def SphereTri.NoIndepThree {n : ℕ} (T : SphereTri n) : Prop :=
  ∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ¬ T.Adj a b) → ∑ v ∈ S, (T.deg v - 5) ≤ 2

/-- The lemma of Chapter 5. -/
def ExcessThreeRings : Prop := ∀ T : SphereTri 13, T.excess = 3 → T.NoIndepThree →
  T.IsoTo insertionFaces ∨ T.IsoTo ringFanFaces ∨ T.IsoTo ringEars1Faces ∨
    T.IsoTo ringEars2Faces

end KeplerHand
