module

public import KeplerHand.Tri.Flip
public import KeplerHand.Iso
public import KeplerHand.Contracts.Graph

/-! Chapter 4, "Four units of excess": the table (F8). The graph (F1) is `splitFaces`; each row
flips one of its edges `x y` with opposites `p q`. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B

/-- the flip of `x y` in a face list -/
def flipL (L : Finset (Finset (Fin 13))) (x y p q : Fin 13) : Finset (Finset (Fin 13)) :=
  (L \ {{x, y, p}, {x, y, q}}) ∪ {{p, q, x}, {p, q, y}}

/-- the effect in the original graph: two sevens, an independent set of excess three, or a hexagon -/
def Row (L : Finset (Finset (Fin 13))) : Prop :=
  (∃ a b, a ≠ b ∧ degF L a = 7 ∧ degF L b = 7) ∨
  (∃ S : Finset (Fin 13), (∀ a ∈ S, ∀ b ∈ S, ¬ adjF L a b) ∧ 3 ≤ ∑ v ∈ S, (degF L v - 5)) ∨
  (∃ τ : Equiv.Perm (Fin 13), L.image (·.image τ) = hex2Faces ∨ L.image (·.image τ) = hex3Faces)

theorem row_2_3 : Row (flipL splitFaces 2 3 0 1) :=
  .inl ⟨0, 1, by decide +kernel⟩
theorem row_2_4 : Row (flipL splitFaces 2 4 0 1) :=
  .inl ⟨0, 1, by decide +kernel⟩
theorem row_3_5 : Row (flipL splitFaces 3 5 0 7) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_3_7 : Row (flipL splitFaces 3 7 1 5) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_4_6 : Row (flipL splitFaces 4 6 0 8) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_4_8 : Row (flipL splitFaces 4 8 1 6) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_5_7 : Row (flipL splitFaces 5 7 9 3) :=
  .inr (.inl ⟨{0, 1, 9}, by decide +kernel, by decide +kernel⟩)
theorem row_5_9 : Row (flipL splitFaces 5 9 11 7) :=
  .inr (.inr ⟨⟨![6, 4, 10, 5, 11, 2, 7, 0, 12, 3, 8, 1, 9], ![7, 11, 5, 9, 1, 3, 0, 6, 10, 12, 2, 4, 8],
    by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩)
theorem row_5_11 : Row (flipL splitFaces 5 11 9 0) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_6_8 : Row (flipL splitFaces 6 8 10 4) :=
  .inr (.inl ⟨{0, 1, 10}, by decide +kernel, by decide +kernel⟩)
theorem row_6_10 : Row (flipL splitFaces 6 10 8 11) :=
  .inr (.inr ⟨⟨![6, 4, 10, 11, 5, 7, 2, 12, 0, 8, 3, 1, 9], ![8, 11, 6, 10, 1, 4, 0, 5, 9, 12, 2, 3, 7],
    by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩)
theorem row_6_11 : Row (flipL splitFaces 6 11 10 0) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_7_9 : Row (flipL splitFaces 7 9 12 5) :=
  .inr (.inr ⟨⟨![4, 6, 10, 5, 11, 0, 12, 2, 7, 3, 8, 9, 1], ![5, 12, 7, 9, 0, 3, 1, 8, 10, 11, 2, 4, 6],
    by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩)
theorem row_7_12 : Row (flipL splitFaces 7 12 1 9) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_8_10 : Row (flipL splitFaces 8 10 12 6) :=
  .inr (.inr ⟨⟨![4, 6, 10, 11, 5, 12, 0, 7, 2, 8, 3, 9, 1], ![6, 12, 8, 10, 0, 4, 1, 7, 9, 11, 2, 3, 5],
    by decide +kernel, by decide +kernel⟩, .inl (by decide +kernel)⟩)
theorem row_8_12 : Row (flipL splitFaces 8 12 1 10) :=
  .inr (.inl ⟨{0, 1}, by decide +kernel, by decide +kernel⟩)
theorem row_9_10 : Row (flipL splitFaces 9 10 11 12) :=
  .inr (.inr ⟨⟨![4, 7, 11, 10, 12, 5, 9, 6, 8, 2, 3, 0, 1], ![11, 12, 9, 10, 0, 5, 7, 1, 8, 6, 3, 2, 4],
    by decide +kernel, by decide +kernel⟩, .inr (by decide +kernel)⟩)
theorem row_9_11 : Row (flipL splitFaces 9 11 5 10) :=
  .inr (.inl ⟨{0, 1, 10}, by decide +kernel, by decide +kernel⟩)
theorem row_9_12 : Row (flipL splitFaces 9 12 7 10) :=
  .inr (.inl ⟨{0, 1, 10}, by decide +kernel, by decide +kernel⟩)
theorem row_10_11 : Row (flipL splitFaces 10 11 6 9) :=
  .inr (.inl ⟨{0, 1, 9}, by decide +kernel, by decide +kernel⟩)
theorem row_10_12 : Row (flipL splitFaces 10 12 8 9) :=
  .inr (.inl ⟨{0, 1, 9}, by decide +kernel, by decide +kernel⟩)

/-- the edges of (F1) with ends of degree at most five and opposites of degree at least five -/
def table : List (Fin 13 × Fin 13 × Fin 13 × Fin 13) :=
  [(2, 3, 0, 1), (2, 4, 0, 1), (3, 5, 0, 7), (3, 7, 1, 5), (4, 6, 0, 8),
   (4, 8, 1, 6), (5, 7, 9, 3), (5, 9, 11, 7), (5, 11, 9, 0), (6, 8, 10, 4),
   (6, 10, 8, 11), (6, 11, 10, 0), (7, 9, 12, 5), (7, 12, 1, 9), (8, 10, 12, 6),
   (8, 12, 1, 10), (9, 10, 11, 12), (9, 11, 5, 10), (9, 12, 7, 10), (10, 11, 6, 9),
   (10, 12, 8, 9)]

theorem table_row : ∀ e ∈ table, Row (flipL splitFaces e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  simp only [table, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨row_2_3, row_2_4, row_3_5, row_3_7, row_4_6, row_4_8, row_5_7, row_5_9, row_5_11, row_6_8, row_6_10, row_6_11, row_7_9, row_7_12, row_8_10, row_8_12, row_9_10, row_9_11, row_9_12, row_10_11, row_10_12⟩

theorem table_row' {x y p q : Fin 13} (h : (x, y, p, q) ∈ table) : Row (flipL splitFaces x y p q) :=
  table_row (x, y, p, q) h

def Cov (x y p q : Fin 13) : Prop := {x, y, q} ∈ splitFaces → p ≠ q →
  (x, y, p, q) ∈ table ∨ (x, y, q, p) ∈ table
instance (x y p q : Fin 13) : Decidable (Cov x y p q) := by unfold Cov; infer_instance
def Cov' (x y : Fin 13) : Prop := ∀ p, {x, y, p} ∈ splitFaces → ∀ q, Cov x y p q
instance (x y : Fin 13) : Decidable (Cov' x y) := by unfold Cov'; infer_instance

theorem table_all : ∀ x y : Fin 13, x < y → degF splitFaces x ≤ 5 → degF splitFaces y ≤ 5 →
    Cov' x y := by decide +kernel

attribute [local irreducible] table splitFaces

theorem flipL_swap (L : Finset (Finset (Fin 13))) (x y p q : Fin 13) : flipL L x y q p = flipL L x y p q := by
  unfold flipL
  rw [Finset.insert_comm q p, Finset.insert_comm q p, Finset.pair_comm ({x, y, q} : Finset (Fin 13))]
theorem flipL_swap' (L : Finset (Finset (Fin 13))) (x y p q : Fin 13) : flipL L y x p q = flipL L x y p q := by
  unfold flipL
  rw [Finset.insert_comm y x, Finset.insert_comm y x, Finset.pair_comm ({p, q, y} : Finset (Fin 13))]

theorem row_all {x y p q : Fin 13} (hxy : x ≠ y) (hx : degF splitFaces x ≤ 5) (hy : degF splitFaces y ≤ 5)
    (hp : {x, y, p} ∈ splitFaces) (hq : {x, y, q} ∈ splitFaces) (hpq : p ≠ q) :
    Row (flipL splitFaces x y p q) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases table_all x y h hx hy p hp q hq hpq with h | h
    · exact table_row' h
    · rw [← flipL_swap]; exact table_row' h
  · rw [Finset.insert_comm] at hp hq
    rw [← flipL_swap']
    rcases table_all y x h hy hx p hp q hq hpq with h | h
    · exact table_row' h
    · rw [← flipL_swap]; exact table_row' h

end Ch4B
end KeplerHand
