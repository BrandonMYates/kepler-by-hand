module

public import KeplerHand.Graph.FourCycles
public import KeplerHand.Graph.Four14
public import KeplerHand.Graph.Printed

/-! Section 2.9, "Four units of excess on fourteen vertices": the steps on chordless four-cycles in
the generality printed, for every such cycle. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Four14

/-- "four distinct high vertices, necessarily all of degree six" -/
theorem four_high_six {n : ℕ} {T : SphereTri n} (hex : T.excess = 4)
    (hc : 4 ≤ (Finset.univ.filter fun v => 6 ≤ T.deg v).card) :
    (Finset.univ.filter fun v => 6 ≤ T.deg v).card = 4 ∧ ∀ v, T.deg v ≤ 6 := by
  classical
  set S := Finset.univ.filter fun v => 6 ≤ T.deg v with hS
  have h1 : ∀ v ∈ S, 1 ≤ T.deg v - 5 := fun v hv => by
    have := (Finset.mem_filter.1 hv).2; omega
  have h2 : ∑ v ∈ S, (T.deg v - 5) ≤ 4 := by
    rw [← hex]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ _v ∈ S, 1 ≤ ∑ v ∈ S, (T.deg v - 5) := Finset.sum_le_sum h1
  have h4 : ∑ _v ∈ S, 1 = S.card := by simp
  refine ⟨by omega, fun v => ?_⟩
  by_contra hv
  have hv' : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, by omega⟩
  have := (Finset.sum_eq_sum_iff_of_le h1).1 (by omega) v hv'
  omega

/-- "there are exactly two vertices of degree four" -/
theorem two_fours {T : SphereTri 14} (hex : T.excess = 4) (h4 : ∀ v, 4 ≤ T.deg v) :
    (Finset.univ.filter fun v => T.deg v = 4).card = 2 := by
  have hadd := T.excess_add
  have hδ : ∑ v, (5 - T.deg v) = 2 := by omega
  rw [← hδ, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := h4 v
  split_ifs <;> omega

/-- "So all high vertices are on the four-cycle": a chordless four-cycle without a singleton side
consists of the four high vertices. -/
theorem cycle_high {T : SphereTri 14} {a b c e : Fin 14} (hex : T.excess = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) (h6 : ∀ v, T.deg v ≤ 6)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c e) (hda : T.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ e) (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b e) :
    (∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x e) ∨
      (T.deg a = 6 ∧ T.deg b = 6 ∧ T.deg c = 6 ∧ T.deg e = 6) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hd⟩ := hcon
  have no : ∀ a b c e : Fin 14, T.Adj a b → T.Adj b c → T.Adj c e → T.Adj e a → a ≠ c → b ≠ e →
      ¬ T.Adj a c → ¬ T.Adj b e → T.deg a ≤ 5 →
      ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x e :=
    fun a b c e i1 i2 i3 i4 i5 i6 i7 i8 i9 => singleton_side hex h4 h6 ht i9 i1 i2 i3 i4 i5 i6 i7 i8
  have ga : T.deg a = 6 := by
    by_contra h
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := no a b c e hab hbc hcd hda hac hbd nac nbd
      (by have := h6 a; omega)
    exact hx x x1 x2 x3 x4 x5
  have gb : T.deg b = 6 := by
    by_contra h
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := no b c e a hbc hcd hda hab hbd hac.symm nbd
      (fun h => nac h.symm) (by have := h6 b; omega)
    exact hx x x1 x5 x2 x3 x4
  have gc : T.deg c = 6 := by
    by_contra h
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := no c e a b hcd hda hab hbc hac.symm hbd.symm
      (fun h => nac h.symm) (fun h => nbd h.symm) (by have := h6 c; omega)
    exact hx x x1 x4 x5 x2 x3
  have ge : T.deg e = 6 := by
    by_contra h
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := no e a b c hda hab hbc hcd hbd.symm hac
      (fun h => nbd h.symm) nac (by have := h6 e; omega)
    exact hx x x1 x3 x4 x5 x2
  exact hd ga gb gc ge

/-- "a degree-five vertex cannot be adjacent to all members of such a cycle" -/
theorem not_all_cycle {n : ℕ} {T : SphereTri n} {v a b c e : Fin n}
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c e) (hda : T.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ e) (va : T.Adj v a) (vb : T.Adj v b) (vc : T.Adj v c)
    (ve : T.Adj v e) : T.deg v = 4 := by
  have F : ∀ x y, T.Adj v x → T.Adj x y → T.Adj v y → T.F v x y := fun x y h1 h2 h3 =>
    ⟨h1.1.symm, h3.1.symm, h2.1, ht v x y h1 h2 h3⟩
  exact closes4 (F a b va hab vb) (F b c vb hbc vc) (F c e vc hcd ve) (F e a ve hda va) hac hbd

/-- "Therefore every chordless four-cycle must have a singleton side", when a vertex of degree five
has four high neighbors. -/
theorem every_cycle {T : SphereTri 14} {v a b c e : Fin 14} (hex : T.excess = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) (h6 : ∀ v, T.deg v ≤ 6)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces)
    (hv : T.deg v = 5) (hall : ∀ x, T.deg x = 6 → T.Adj v x)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c e) (hda : T.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ e) (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b e) :
    ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x e := by
  rcases cycle_high hex h4 h6 ht hab hbc hcd hda hac hbd nac nbd with h | ⟨da, db, dc, de⟩
  · exact h
  · have := not_all_cycle ht hab hbc hcd hda hac hbd (hall a da) (hall b db) (hall c dc) (hall e de)
    omega

/-- "Two ears force the decrease at a three": an ear other than the merger, the decrease `δ` being
at most one, stands at a three of `2, 4, 3, 4, 3, 4, 3, 4`. -/
theorem Octagon.ear_at_three {n : ℕ} {T : SphereTri n}
    {a x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄ : Fin n}
    (h : T.Octagon a x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄) (h4 : ∀ v, 4 ≤ T.deg v) {z : Fin n}
    (hz : z ∈ T.ring a) (hm : z ≠ m) (he : T.k (T.out a) z = 2) :
    (z = k₁ ∨ z = k₂ ∨ z = k₃) ∧ T.deg z = 4 := by
  obtain ⟨-, d2, d3, d4, d5, d6, d7, d8⟩ := h.degrees
  rw [h.ring] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have := h4 z
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hm
  · omega
  · exact ⟨.inl rfl, by omega⟩
  · omega
  · exact ⟨.inr (.inl rfl), by omega⟩
  · omega
  · exact ⟨.inr (.inr rfl), by omega⟩
  · omega

end SphereTri
end KeplerHand
