module

public import KeplerHand.Ch5.AdjFour
public import KeplerHand.Graph.NoSep
public import KeplerHand.Graph.Rim

/-! Chapter 5, a degree-three vertex: "Three are impossible as well." The three exceptions form
the face `a b c`. The third vertices on the other sides of its edges form a triangle, which leaves
six internal vertices of degree at least five on its other side, against the bounds for the
internal graph of a disk. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri

theorem link_nbr4 {n : ℕ} {T : SphereTri n} {v a b c d x : Fin n}
    (hall : ∀ f ∈ T.faces, v ∈ f → f = {v, a, b} ∨ f = {v, b, c} ∨ f = {v, c, d} ∨ f = {v, d, a})
    (hx : T.Adj v x) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  obtain ⟨hne, f, hf, hv, hxf⟩ := hx
  rcases hall f hf hv with rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxf <;>
    rcases hxf with h | h | h <;> simp [h] at hne ⊢

/-- the vertices of a triangle of the graph are connected -/
theorem conn_triangle {n : ℕ} {T : SphereTri n} {a b c : Fin n} (h1 : T.Adj a b) (h2 : T.Adj b c)
    (h3 : T.Adj a c) : T.Conn {a, b, c} := by
  refine ⟨⟨a, by simp⟩, fun C hC ⟨x, hx⟩ h => hC.antisymm ?_⟩
  have ma : a ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have mb : b ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have mc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have ha : a ∈ C := by
    have hx' := hC hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    exacts [hx, h _ hx _ ma h1.symm', h _ hx _ ma h3.symm']
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  exacts [ha, h _ ha _ mb h1, h _ ha _ mc h3]
end SphereTri
open SphereTri

theorem no_three_fours {T : SphereTri 12} {a b c : Fin 12} (hF : T.F a b c) (da : T.deg a = 4)
    (db : T.deg b = 4) (dc : T.deg c = 4) (h5 : ∀ v, v ≠ a → v ≠ b → v ≠ c → 5 ≤ T.deg v) : False := by
  obtain ⟨e, f, A2, A3, A4, nA, aA⟩ := link4 da hF
  obtain ⟨f', d, B2, B3, B4, nB, aB⟩ := link4 db hF.rot
  obtain ⟨d', e', C2, C3, C4, nC, aC⟩ := link4 dc hF.rot.rot
  nd nA
  nd nB
  nd nC
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6⟩ := nA
  obtain ⟨⟨y1, y2, y3⟩, ⟨y4, y5⟩, y6⟩ := nB
  obtain ⟨⟨z1, z2, z3⟩, ⟨z4, z5⟩, z6⟩ := nC
  obtain rfl : f = f' := hF.flip.uniq A4.rot.rot B2 (Ne.symm x5) (Ne.symm y2)
  obtain rfl : d = d' := hF.rot.uniq (by fx B4) (by fx C2) (Ne.symm y5) (Ne.symm z2)
  obtain rfl : e = e' := hF.rot.rot.uniq (by fx A2) (by fx C4) (Ne.symm x2) (Ne.symm z5)
  -- the outside triangle
  have ef := A3.adj'; have fd := B3.adj'; have de := C3.adj'
  have d5 := h5 d (Ne.symm y5) B4.1 (Ne.symm y3)
  have nf : ({d, e, f} : Finset (Fin 12)) ∉ T.faces := fun h => by
    have D : T.F d e f := ⟨de.1.symm, fd.1, ef.1, h⟩
    have := deg_le_four_of_link (p := d) (a := c) (b := b) (c := f) (d := e) (by fx C2) (by fx B3)
      D.swap (by fx C3) x5 x2
    omega
  have hole : T.IsHole {d, e, f} := by
    classical
    have two : ∀ u v w : Fin 12, T.Adj u v → T.Adj u w → v ≠ w → T.k {u, v, w} u = 2 := by
      intro u v w h1 h2 h
      rw [k_eq_card, ← Finset.card_pair h]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h | h, h'⟩
        exacts [absurd rfl h'.1, .inl h, .inr h]
      · rintro (rfl | rfl)
        exacts [⟨.inr (.inl rfl), h1⟩, ⟨.inr (.inr rfl), h2⟩]
    refine ⟨?_, conn_triangle de ef fd.symm', nf⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h <;> rw [h]
    · exact two _ _ _ de fd.symm' ef.1
    · rw [show ({d, e, f} : Finset (Fin 12)) = {e, d, f} from Finset.insert_comm _ _ _]
      exact two _ _ _ de.symm' ef fd.1.symm
    · rw [show ({d, e, f} : Finset (Fin 12)) = {f, d, e} by ext; simp; tauto]
      exact two _ _ _ fd ef.symm' de.1
  obtain ⟨S, S', hS, hS', hdis, hun, hno, m1, m2, -⟩ := holeSides 12 T _ hole
  have cC : ({d, e, f} : Finset (Fin 12)).card = 3 :=
    Finset.card_eq_three.2 ⟨d, e, f, de.1, fd.1.symm, ef.1, rfl⟩
  have out : ∀ x, x ≠ d → x ≠ e → x ≠ f → x ∈ S ∨ x ∈ S' := fun x h1 h2 h3 => by
    rw [← Finset.mem_union, hun]; simp [h1, h2, h3]
  have ab := hF.adj; have bc := hF.adj'; have ac := hF.swap.adj
  have key : ∀ S S' : Finset (Fin 12), T.Side S → T.Side S' → Disjoint S S' →
      S ∪ S' = ({d, e, f} : Finset (Fin 12))ᶜ → (∀ x ∈ S, ∀ y ∈ S', ¬ T.Adj x y) →
      T.facesMeet S' 1 = 3 → a ∈ S → False := by
    intro S S' hS hS' hdis hun hno m2 ha
    have out : ∀ x, x ≠ d → x ≠ e → x ≠ f → x ∈ S ∨ x ∈ S' := fun x h1 h2 h3 => by
      rw [← Finset.mem_union, hun]; simp [h1, h2, h3]
    have hb : b ∈ S := (out b B4.1.symm x2 x3).resolve_right fun h => hno a ha b h ab
    have hc : c ∈ S := (out c y3 A2.3 x5).resolve_right fun h => hno a ha c h ac
    have nS : ∀ y ∈ S, y ≠ d ∧ y ≠ e ∧ y ≠ f := fun y hy => by
      have : y ∈ ({d, e, f} : Finset (Fin 12))ᶜ := by rw [← hun]; exact Finset.mem_union_left _ hy
      simpa using this
    have eS : S = {a, b, c} := by
      refine (hS.1.2 {a, b, c} ?_ ⟨a, by simp⟩ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      intro x hx y hy hxy
      obtain ⟨n1, n2, n3⟩ := nS y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · rcases link_nbr4 aA hxy with h | h | h | h <;> tauto
      · rcases link_nbr4 aB hxy with h | h | h | h <;> tauto
      · rcases link_nbr4 aC hxy with h | h | h | h <;> tauto
    have cS : S.card = 3 := by
      rw [eS]; exact Finset.card_eq_three.2 ⟨a, b, c, ab.1, ac.1, bc.1, rfl⟩
    have cS' : S'.card = 6 := by
      have h1 := Finset.card_union_of_disjoint hdis
      rw [hun, Finset.card_compl, cC, Fintype.card_fin] at h1
      omega
    have nS' : ∀ y ∈ S', y ∉ S := fun y hy h => Finset.disjoint_left.1 hdis h hy
    refine (sixDisk T S' hS' cS' fun v hv => h5 v ?_ ?_ ?_).1 m2
    · rintro rfl; exact nS' _ hv ha
    · rintro rfl; exact nS' _ hv hb
    · rintro rfl; exact nS' _ hv hc
  rcases out a y5 (Ne.symm A2.2) (Ne.symm A4.1) with ha | ha
  · exact key S S' hS hS' hdis hun hno (by rw [m2, cC]) ha
  · exact key S' S hS' hS hdis.symm (by rw [Finset.union_comm]; exact hun)
      (fun x hx y hy h => hno y hy x hx h.symm') (by rw [m1, cC]) ha

end KeplerHand
