module

public import KeplerHand.OuterSquare.Data

/-! Chapter 15, "Two negative mixed entries", and the columns `a, b, J` of the table in
Chapter 9, Section 7. As in the paper, the four positions `p, q > 0` are handled together in 27
orders and one by one in the other six. All arithmetic is rational, evaluated by the kernel. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

section Grouped
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `Q_u + min X_{1p} + min X_{2q} + min M_{pq}` over `p, q > 0`, at `u = 0` -/
def com0 (p : SqP F) : F := Q0 p + min (X1_0 p 1) (X1_0 p 2) + min (X2_0 p 1) (X2_0 p 2)
  + min (min (M_0 p 1 1) (M_0 p 1 2)) (min (M_0 p 2 1) (M_0 p 2 2))
/-- the same at `u = h` -/
def comh (p : SqP F) : F := Qh p + min (X1_h p 1) (X1_h p 2) + min (X2_h p 1) (X2_h p 2)
  + min (min (M_h p 1 1) (M_h p 1 2)) (min (M_h p 2 1) (M_h p 2 2))
/-- the maximum of `e_{pq}` over `p, q > 0` -/
def come (p : SqP F) : F := max (max (ee p 1 1) (ee p 1 2)) (max (ee p 2 1) (ee p 2 2))

/-- `J = a + b - e` at one position -/
def JJ (p : SqP F) (i j : ℕ) : F := Z0 p i j + Zh p i j - ee p i j
def comJ (p : SqP F) : F := com0 p + comh p - come p

/-- the shared bounds at the four interior positions -/
theorem com_le (p : SqP F) {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    com0 p ≤ Z0 p i j ∧ comh p ≤ Zh p i j ∧ ee p i j ≤ come p := by
  unfold com0 comh come Z0 Zh
  refine ⟨?_, ?_, ?_⟩
  · refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_ <;>
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  · refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_ <;>
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
end Grouped

/-- positions with `pq = 0`, and with `pq > 0` -/
def bdry : List (ℕ × ℕ) := [(0,0), (0,1), (0,2), (1,0), (2,0)]
def intr : List (ℕ × ℕ) := [(1,1), (1,2), (2,1), (2,2)]

/-- `BCA, BEA, BDB` and their interchanges of the first two letters -/
def Single (x y z : Lab) : Prop := (x, y, z) ∈
  ([(.B,.C,.A), (.C,.B,.A), (.B,.E,.A), (.E,.B,.A), (.B,.D,.B), (.D,.B,.B)] : List (Lab × Lab × Lab))
instance (x y z : Lab) : Decidable (Single x y z) := by unfold Single; infer_instance

/-- the numbers of the ordered face `x y z` -/
def nums (x y z : Lab) : SqP ℚ := (par x y z).scale

/-- the triples `(a, b, J)` which are compared with zero -/
def triples (x y z : Lab) : List (ℚ × ℚ × ℚ) :=
  let p := nums x y z
  let one := fun q : ℕ × ℕ => (Z0 p q.1 q.2, Zh p q.1 q.2, JJ p q.1 q.2)
  bdry.map one ++ if Single x y z then intr.map one else [(com0 p, comh p, comJ p)]

/-- signs of the coefficients used in the reduction -/
def Signs (p : SqP ℚ) : Prop :=
  0 ≤ p.w1 ∧ 0 ≤ p.w2 ∧ 0 ≤ p.w3 ∧ 0 ≤ p.s1 ∧ 0 ≤ p.A1 ∧ 0 ≤ p.A2 ∧ 0 ≤ p.g1 + p.g2 - p.m1*hh
    ∧ 0 ≤ p.g1 + p.g2 ∧ 0 ≤ p.s2
instance (p : SqP ℚ) : Decidable (Signs p) := by unfold Signs; infer_instance

theorem signs_par : ∀ x y z : Lab, IsFace x y z → Signs (nums x y z) := by decide +kernel

/-- Endpoint bounds are positive throughout, and every triple passes the boxed test. -/
theorem triples_pass : ∀ x y z : Lab, IsFace x y z → ∀ t ∈ triples x y z,
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 ≤ t.2.2 + 2*min t.1 t.2.1 := by decide +kernel

/-- In the 27 other orders the shared bounds on `a, b, J` are positive. -/
theorem common_pos : ∀ x y z : Lab, IsFace x y z → ¬ Single x y z →
    0 < com0 (nums x y z) ∧ 0 < comh (nums x y z) ∧ 0 < comJ (nums x y z) := by decide +kernel

/-- In the six orders treated one by one the shared bounds are not all positive. -/
theorem common_fails : ∀ x y z : Lab, Single x y z → IsFace x y z ∧
    ¬ (0 < com0 (nums x y z) ∧ 0 < comh (nums x y z) ∧ 0 < comJ (nums x y z)) := by decide +kernel

theorem card_orders :
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter (fun t => IsFace t.1 t.2.1 t.2.2)).card = 33 ∧
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter
      (fun t => IsFace t.1 t.2.1 t.2.2 ∧ ¬ Single t.1 t.2.1 t.2.2)).card = 27 := by decide +kernel

/-- The test at all nine positions, from the grouped comparisons. -/
theorem good_par (x y z : Lab) (h : IsFace x y z) : Good (par x y z).scale := by
  refine ⟨signs_par x y z h, fun i hi j hj => ?_⟩
  change 0 ≤ Z0 (nums x y z) i j ∧ 0 ≤ Zh (nums x y z) i j ∧ ee (nums x y z) i j ≤
    Z0 (nums x y z) i j + Zh (nums x y z) i j + 2*min (Z0 (nums x y z) i j) (Zh (nums x y z) i j)
  have one : (Z0 (nums x y z) i j, Zh (nums x y z) i j, JJ (nums x y z) i j) ∈ triples x y z →
      0 ≤ Z0 (nums x y z) i j ∧ 0 ≤ Zh (nums x y z) i j ∧ ee (nums x y z) i j ≤
        Z0 (nums x y z) i j + Zh (nums x y z) i j
          + 2*min (Z0 (nums x y z) i j) (Zh (nums x y z) i j) := by
    intro hm
    obtain ⟨a, b, c⟩ := triples_pass x y z h _ hm
    dsimp only at a b c
    unfold JJ at c
    exact ⟨a.le, b.le, by linarith⟩
  by_cases hb : (i, j) ∈ bdry
  · exact one (List.mem_append_left _ (List.mem_map.2 ⟨(i, j), hb, rfl⟩))
  · have hij : (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) := by
      rw [Finset.mem_range] at hi hj
      simp only [bdry, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
      omega
    by_cases hs : Single x y z
    · refine one (List.mem_append_right _ ?_)
      rw [ite_eq_left hs]
      refine List.mem_map.2 ⟨(i, j), ?_, rfl⟩
      rcases hij with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
    · obtain ⟨a, b, c⟩ := common_pos x y z h hs
      obtain ⟨ha, hb', he⟩ := com_le (nums x y z) hij.1 hij.2
      unfold comJ at c
      have a' := a.trans_le ha
      have b' := b.trans_le hb'
      have := lt_min a' b'
      exact ⟨a'.le, b'.le, by linarith⟩

/-- Among the `33 * 9` positions the only negative `J` occur in order `CBA` at `01, 22`. -/
theorem J_neg_iff : ∀ x y z : Lab, IsFace x y z → ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
    (JJ (nums x y z) i j < 0 ↔
      (x, y, z) = (.C, .B, .A) ∧ ((i, j) = (0, 1) ∨ (i, j) = (2, 2))) := by decide +kernel
/-- For the other positions `J` alone is positive. -/
theorem J_pos : ∀ x y z : Lab, IsFace x y z → ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
    ¬ ((x, y, z) = (.C, .B, .A) ∧ ((i, j) = (0, 1) ∨ (i, j) = (2, 2))) →
    0 < JJ (nums x y z) i j := by decide +kernel

end OuterSq
end KeplerHand
