module

public import KeplerHand.Defs

/-! Contract of part Ch4B (Chapter 4, "Four units of excess"): the two hexagons (F9).
Labels, in the notation of (F9) and of Chapter 6, Section 2:
`P=0, Q=1, X=2, Y=3, S₀,…,S₅ = 4,…,9, D=10, M=11, E=12`. -/

@[expose] public section

namespace KeplerHand

/-- (F9), first row, `v = 2`.. -/
def hex2Faces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 5}, {0, 3, 9}, {0, 4, 5}, {0, 4, 9}, {1, 2, 6}, {1, 3, 8},
   {1, 6, 7}, {1, 7, 8}, {2, 5, 6}, {3, 8, 9}, {4, 5, 10}, {4, 9, 12}, {4, 10, 11}, {4, 11, 12},
   {5, 6, 10}, {6, 7, 11}, {6, 10, 11}, {7, 8, 12}, {7, 11, 12}, {8, 9, 12}}

/-- (F9), second row, `v = 3`. -/
def hex3Faces : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 5}, {0, 3, 9}, {0, 4, 5}, {0, 4, 9}, {1, 2, 6}, {1, 3, 8},
   {1, 6, 7}, {1, 7, 8}, {2, 5, 6}, {3, 8, 9}, {4, 5, 10}, {4, 9, 12}, {4, 10, 11}, {4, 11, 12},
   {5, 6, 10}, {6, 7, 10}, {7, 10, 11}, {7, 8, 12}, {7, 11, 12}, {8, 9, 12}}

/-- `T` is the graph with face list `L`, with `σ` sending a label to a vertex of `T`. -/
def SphereTri.IsoTo {n : ℕ} (T : SphereTri n) (L : Finset (Finset (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), T.faces = L.image (·.image σ)

/-- Chapter 4, last sentence of the theorem: at excess four only the two hexagons occur. -/
def ExcessFourHexagon : Prop := ∀ (p : Fin 13 → V3) (T : SphereTri 13),
  IsLocal p → IsHullTri p T → U p ≤ 0.26 → T.excess = 4 →
    T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces

end KeplerHand
