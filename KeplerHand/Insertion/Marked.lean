module

public import KeplerHand.Ch4A.Pentagon
public import KeplerHand.Ch5.DegThree
public import KeplerHand.Contracts.Insertion
public import KeplerHand.Graph.NoSep
public import KeplerHand.Tri.Delete

/-! Chapter 7, section 1 (`Insertion.tex`): "The marked vertices are distinct and nonadjacent."

`t` is the inserted vertex, `a b c` its neighbors, and `x y z` the marked vertices opposite the bases
`bc`, `ca`, `ab`. The argument is the printed one: in the triangulation before insertion, of constant
degree five, the two marked vertices at a vertex of the old triangle lie on either side of a single
further vertex in its link, and a chord would give a separating triangle, excluded by Appendix A
(`noSepTriangle`). No list of faces is used.
* `old_marked`: before insertion. `Base.marked`: after it.
* `Base.one_base`: a marked vertex is on one base triangle.
* `Base.at_six`: a degree-six vertex is on two triangles at `t`, two exterior base triangles and
  two ordinary triangles with one marked vertex each. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri
namespace Ins

theorem seven_le {n : ℕ} {T : SphereTri n} {v t b c y z w u : Fin n} (h : ∀ x, x = t ∨ x = b ∨ x = c ∨ x = y ∨
            x = z ∨ x = w ∨ x = u → T.Adj v x) (tb : t ≠ b) (tc : t ≠ c) (ty : t ≠ y) (tz : t ≠ z) (tw : t ≠ w)
      (tu : t ≠ u) (bc : b ≠ c) (h_by : b ≠ y) (bz : b ≠ z) (bw : b ≠ w) (bu : b ≠ u) (cy : c ≠ y) (cz : c ≠ z)
      (cw : c ≠ w) (cu : c ≠ u) (yz : y ≠ z) (yw : y ≠ w) (yu : y ≠ u) (zw : z ≠ w) (zu : z ≠ u) (wu : w ≠ u) :
      7 ≤ T.deg v := by
  have hs : ({t, b, c, y, z, w, u} : Finset (Fin n)).card = 7 := by
    simp [card_insert_of_notMem, *]
  rw [← T.k_univ, ← hs]
  exact SphereTri.Pent.k_ge (subset_univ _) fun x hx => h x (by simpa using hx)

/-- Before insertion: `x`, `x'` are opposite the edges `PQ`, `PR` of a face. -/
theorem old_marked {T : SphereTri 12} (h5 : ∀ v, T.deg v = 5) {P Q R x x' : Fin 12} (h : T.Tri P Q R)
    (h1 : T.Tri P Q x) (h2 : T.Tri P R x') (n1 : x ≠ R) (n2 : x' ≠ Q) : x ≠ x' ∧ ¬ T.Adj x x' := by
  have h4 : ∀ v, 4 ≤ T.deg v := fun v => by have := h5 v; omega
  constructor
  · rintro rfl
    have := deg_three_of h h2 h1.swap
    have := h5 P; omega
  · intro ha
    have hf : T.Tri P x x' := noSepTriangle 12 T (.inl rfl) h4 (by
      rw [filter_eq_empty_iff.2 fun v _ => by have := h5 v; omega]; simp) P x x' h1.swap.adj ha h2.swap.adj
    have := deg_four_of h h2 hf.swap h1.swap (Ne.symm n2) (Ne.symm n1)
    have := h5 P; omega

/-- the inserted vertex, its neighbors and the marked vertices -/
structure Base (T : SphereTri 13) (t a b c x y z : Fin 13) : Prop where
  ins : IsInsertion T
  deg : T.deg t = 3
  ab : T.Tri t a b
  bc : T.Tri t b c
  ca : T.Tri t c a
  hx : T.Tri b c x
  hy : T.Tri c a y
  hz : T.Tri a b z
  xt : x ≠ t
  yt : y ≠ t
  zt : z ≠ t

variable {T : SphereTri 13} {t a b c x y z : Fin 13}

theorem Base.rot (h : Base T t a b c x y z) : Base T t b c a y z x :=
  ⟨h.ins, h.deg, h.bc, h.ca, h.ab, h.hy, h.hz, h.hx, h.yt, h.zt, h.xt⟩

theorem Base.nbr (h : Base T t a b c x y z) {v : Fin 13} (hv : T.Adj t v) : v = a ∨ v = b ∨ v = c := by
  have n1 := h.ab.ne; have n2 := h.bc.ne; have n3 := h.ca.ne
  have hk : T.k univ t = 3 := by rw [T.k_univ, h.deg]
  classical
  rw [k_eq_card] at hk
  have e : ({a, b, c} : Finset (Fin 13)) = univ.filter (T.Adj t) := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hw
      rw [mem_filter]
      rcases hw with rfl | rfl | rfl
      exacts [⟨mem_univ _, h.ab.adj⟩, ⟨mem_univ _, h.bc.adj⟩, ⟨mem_univ _, h.ca.adj⟩]
    · rw [card_eq_three.2 ⟨a, b, c, n1.2.1, n3.2.1.symm, n2.2.1, rfl⟩]
      exact le_of_eq (by convert hk)
  have : v ∈ ({a, b, c} : Finset (Fin 13)) := by rw [e]; exact mem_filter.2 ⟨mem_univ _, hv⟩
  simpa using this

theorem Base.degs (h : Base T t a b c x y z) :
    ∀ w, w ≠ t → (T.Adj t w → T.deg w = 6) ∧ (¬ T.Adj t w → T.deg w = 5) := by
  obtain ⟨v, hv, hw⟩ := h.ins
  have : t = v := by
    by_contra e
    have h1 := hw t e
    have h2 := h.deg
    by_cases ha : T.Adj v t
    · have := h1.1 ha; omega
    · have := h1.2 ha; omega
  subst this; exact hw

theorem Base.six (h : Base T t a b c x y z) : T.deg a = 6 :=
  (h.degs a h.ab.ne.1.symm).1 h.ab.adj

/-- the old triangle is not a face after insertion -/
theorem Base.no (h : Base T t a b c x y z) : ¬ T.Tri a b c := fun hf => by
  have := deg_three_of h.ab.rot.swap hf h.ca.rot.rot.swap
  have := h.six; omega

theorem Base.marked_two (h : Base T t a b c x y z) : z ≠ y ∧ ¬ T.Adj z y := by
  obtain ⟨T', hface, hdeg, hadj⟩ := T.exists_delete h.deg h.ab h.bc h.ca h.no
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq h.ab.ne.1.symm
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq h.bc.ne.1.symm
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq h.ca.ne.1.symm
  obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq h.yt
  obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq h.zt
  have h5 : ∀ v, T'.deg v = 5 := by
    intro v
    have h1 := hdeg v
    have h2 := h.degs _ (Fin.succAbove_ne t v)
    split_ifs at h1 with hc
    · have := h2.1 (by
        rcases hc with e | e | e <;> rw [e]
        exacts [h.ab.adj, h.bc.adj, h.ca.adj])
      omega
    · have := h2.2 fun hv => hc (h.nbr hv)
      omega
  have key := old_marked (T := T') h5 (P := a') (Q := b') (R := c') (x := z') (x' := y')
    ((hface _ _ _).2 (.inr rfl)) ((hface _ _ _).2 (.inl h.hz)) ((hface _ _ _).2 (.inl h.hy.rot.swap))
    (by rintro rfl; exact h.no h.hz) (by rintro rfl; exact h.no h.hy.rot)
  exact ⟨fun e => key.1 (Fin.succAbove_right_injective e), fun e => key.2 ((hadj _ _).2 e)⟩

/-- "The marked vertices are distinct and nonadjacent", they are not on the old triangle, and they have
degree five. -/
theorem Base.marked (h : Base T t a b c x y z) :
    (x ≠ y ∧ y ≠ z ∧ x ≠ z) ∧ (¬ T.Adj x y ∧ ¬ T.Adj y z ∧ ¬ T.Adj x z) ∧
      (∀ w, w = x ∨ w = y ∨ w = z → w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ T.deg w = 5) := by
  have h1 := h.marked_two
  have h2 := h.rot.marked_two
  have h3 := h.rot.rot.marked_two
  have e1 := h.no
  refine ⟨⟨h3.1.symm, h1.1.symm, h2.1⟩, ⟨fun e => h3.2 e.symm4A, fun e => h1.2 e.symm4A, h2.2⟩, ?_⟩
  have key : ∀ {a b c x y z : Fin 13}, Base T t a b c x y z → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ T.deg x = 5 := by
    intro a b c x y z h
    have n1 : x ≠ a := by rintro rfl; exact h.no h.hx.rot.rot
    have n2 := h.hx.ne.2.2.symm
    have n3 := h.hx.ne.2.1.symm
    refine ⟨n1, n2, n3, (h.degs x h.xt).2 fun hv => ?_⟩
    rcases h.nbr hv with e | e | e
    exacts [n1 e, n2 e, n3 e]
  rintro w (rfl | rfl | rfl)
  · exact key h
  · have := key h.rot; tauto
  · have := key h.rot.rot; tauto

/-- "Each marked vertex is incident to one base triangle": a triangle at `x` with two vertices of the old
triangle has the base `bc`. None contains `t`. -/
theorem Base.one_base (h : Base T t a b c x y z) :
    ¬ T.Adj x t ∧ ¬ T.Tri x a b ∧ ¬ T.Tri x c a ∧ T.Tri x b c := by
  obtain ⟨⟨h1, h2, h3⟩, -, h4⟩ := h.marked
  obtain ⟨n1, n2, n3, -⟩ := h4 x (.inl rfl)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, h.hx.rot.rot⟩
  · rcases h.nbr e.symm4A with e | e | e
    exacts [n1 e, n2 e, n3 e]
  · exact e.rot.no_three h.hz h.ab.rot h3 h.xt h.zt
  · exact e.rot.no_three h.hy h.ca.rot h1 h.xt h.yt

/-- "Each degree-six vertex is incident to two triangles at `T`, two exterior base triangles and two ordinary
`FLL` triangles." The last two share the single further vertex `w` of the link. -/
theorem Base.at_six (h : Base T t a b c x y z) :
    T.deg a = 6 ∧ T.Tri a t b ∧ T.Tri a t c ∧ T.Tri a b z ∧ T.Tri a c y ∧
      ∃ w, T.Tri a z w ∧ T.Tri a y w ∧ w ≠ t ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩, h4⟩ := h.marked
  obtain ⟨-, y2, y3, -⟩ := h4 y (.inr (.inl rfl))
  obtain ⟨-, z2, z3, -⟩ := h4 z (.inr (.inr rfl))
  have f1 : T.Tri a t b := h.ab.rot.swap
  have f2 : T.Tri a t c := h.ca.rot.rot
  have f3 : T.Tri a b z := h.hz
  have f4 : T.Tri a c y := h.hy.rot.swap
  have nt : ∀ {v}, T.Adj v t → v = a ∨ v = b ∨ v = c := fun e => h.nbr e.symm4A
  obtain ⟨n1, -, -, -⟩ := h4 z (.inr (.inr rfl))
  obtain ⟨m1, -, -, -⟩ := h4 y (.inr (.inl rfl))
  obtain ⟨w, w1, hw, -⟩ := f3.swap.other
  obtain ⟨w', w1', hw', -⟩ := f4.swap.other
  have w2 : w ≠ c := by
    rintro rfl; exact hw.swap.no_three f2.swap f4 h.zt h2.symm h.yt.symm
  have w2' : w' ≠ b := by
    rintro rfl; exact hw'.swap.no_three f1.swap f3 h.yt h2 h.zt.symm
  have w3 : w ≠ t := by rintro rfl; rcases nt hw.rot.adj with e | e | e; exacts [n1 e, z2 e, z3 e]
  have w3' : w' ≠ t := by rintro rfl; rcases nt hw'.rot.adj with e | e | e; exacts [m1 e, y2 e, y3 e]
  have e : w = w' := by
    by_contra hne
    have := seven_le (T := T) (v := a) (by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [f1.adj, f3.adj, f4.adj, f4.swap.adj, f3.swap.adj, hw.swap.adj, hw'.swap.adj])
            h.ab.ne.2.2 h.bc.ne.2.2 h.yt.symm h.zt.symm w3.symm w3'.symm h.bc.ne.2.1 y2.symm z2.symm w1.symm
      w2'.symm y3.symm z3.symm w2.symm w1'.symm h2 (fun e => by subst e; exact g2 hw.rot.adj.symm4A) hw'.ne.2.1
      hw.ne.2.1 (fun e => by subst e; exact g2 hw'.rot.adj) hne
    have := h.six; omega
  subst e
  exact ⟨h.six, f1, f2, f3, f4, w, hw, hw', w3, hw.ne.2.2.symm, w1, w2,
    fun e => by subst e; exact g3 hw.rot.adj.symm4A, hw'.ne.2.1.symm, hw.ne.2.1.symm⟩

/-- An insertion has an inserted vertex with its three neighbors and three marked vertices. -/
theorem exists_base (h : IsInsertion T) : ∃ t a b c x y z, Base T t a b c x y z := by
  obtain ⟨t, ht, hw⟩ := id h
  obtain ⟨a, b, ha, hb, hab, hf⟩ := T.exists_face t
  obtain ⟨c, B, C⟩ := link3 ht (⟨ha, hb, hab, hf⟩ : T.F t a b)
  have A : T.Tri t a b := hf
  have B : T.Tri t b c := B.4
  have C : T.Tri t c a := C.4
  obtain ⟨x, hx, X, -⟩ := B.rot.other
  obtain ⟨y, hy, Y, -⟩ := C.rot.other
  obtain ⟨z, hz, Z, -⟩ := A.rot.other
  exact ⟨t, a, b, c, x, y, z, h, ht, A, B, C, X, Y, Z, hx, hy, hz⟩

end Ins
end KeplerHand
