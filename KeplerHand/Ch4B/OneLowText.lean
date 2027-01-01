module

public import KeplerHand.Ch4B.ThreeDel

/-! Chapter 4, "One degree-three vertex `T` and one degree-four `X`", the case `r ≤ 1`, by the marks
of the paper: `T, X, L_U, L_V` if the high vertices `U, V` are adjacent, and `T, X, R_k, R_(k+1)` if
not. "The last three form a face away from `T`", so no two of them are opposite each other, and the
opposites of `T` are not marked. `C` is the other low vertex, a corner of the face `ABC`. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset SphereTri

variable {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}

/-- The marks `T, X, p, q` succeed if `X p q` is a face of `T'` and the corners `A, B, D` of the
face `ABC` and the opposites `P₃, P₁, P₂` of `T` across `AB, BD, DA` are not marked. -/
theorem Del.marks (h : Del T T' t a b c X) {A B D P1 P2 P3 p q : Fin 12}
    (hE : ({A, B, D} : Finset (Fin 12)) = {a, b, c}) (f3 : T'.Tri A B P3) (n3 : P3 ≠ D)
    (f1 : T'.Tri B D P1) (n1 : P1 ≠ A) (f2 : T'.Tri D A P2) (n2 : P2 ≠ B) (m : T'.Tri X p q)
    (dp : T'.deg p ≤ 5) (dq : T'.deg q ≤ 5)
    (off : ∀ z, z = X ∨ z = p ∨ z = q → z ≠ A ∧ z ≠ B ∧ z ≠ D ∧ z ≠ P1 ∧ z ≠ P2 ∧ z ≠ P3) :
    Marked T t (t.succAbove X) (t.succAbove p) (t.succAbove q) := by
  have inj := Fin.succAbove_right_injective (p := t)
  have corner : ∀ x, x = a ∨ x = b ∨ x = c ↔ x = A ∨ x = B ∨ x = D := fun x => by
    have : x ∈ ({a, b, c} : Finset (Fin 12)) ↔ x ∈ ({A, B, D} : Finset (Fin 12)) := by rw [hE]
    simpa using this
  have abd : T'.Tri A B D := by have := h.abc; unfold SphereTri.Tri at *; rwa [hE]
  -- a marked vertex other than `T` is not on `ABC`, and is not across an edge of it
  have noc : ∀ z, z = X ∨ z = p ∨ z = q → ¬ (z = a ∨ z = b ∨ z = c) := fun z hz hc => by
    obtain ⟨h1, h2, h3, -⟩ := off z hz
    rcases (corner z).1 hc with e | e | e
    exacts [h1 e, h2 e, h3 e]
  have far : ∀ x y z, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = X ∨ z = p ∨ z = q) → ¬ T'.Tri x y z := by
    intro x y z hx hy hz hf
    obtain ⟨-, -, -, o1, o2, o3⟩ := off z hz
    have zc := noc z hz
    rw [corner] at hx hy zc
    push Not at zc
    have e3 : ∀ u, T'.Tri A B u → u = D ∨ u = P3 := fun u hu => abd.two f3 n3.symm hu
    have e1 : ∀ u, T'.Tri B D u → u = A ∨ u = P1 := fun u hu => abd.rot.two f1 n1.symm hu
    have e2 : ∀ u, T'.Tri D A u → u = B ∨ u = P2 := fun u hu => abd.rot.rot.two f2 n2.symm hu
    have sw : ∀ x y z, T'.Tri x y z → T'.Tri y x z := fun x y z h => by perm h
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hf.ne.1 rfl
    · rcases e3 z hf with e | e; exacts [zc.2.2 e, o3 e]
    · rcases e2 z (sw _ _ _ hf) with e | e; exacts [zc.2.1 e, o2 e]
    · rcases e3 z (sw _ _ _ hf) with e | e; exacts [zc.2.2 e, o3 e]
    · exact hf.ne.1 rfl
    · rcases e1 z hf with e | e; exacts [zc.1 e, o1 e]
    · rcases e2 z hf with e | e; exacts [zc.2.1 e, o2 e]
    · rcases e1 z (sw _ _ _ hf) with e | e; exacts [zc.1 e, o1 e]
    · exact hf.ne.1 rfl
  -- any two of `X, p, q` are adjacent
  have adj : ∀ y z, (y = X ∨ y = p ∨ y = q) → (z = X ∨ z = p ∨ z = q) → y ≠ z → T'.Adj y z := by
    have a1 : T'.Adj X p := m.adj
    have a2 : T'.Adj p q := m.rot.adj
    have a3 : T'.Adj q X := m.rot.rot.adj
    rintro y z (rfl | rfl | rfl) (rfl | rfl | rfl) hyz
    exacts [absurd rfl hyz, a1, a3.symm, a1.symm, absurd rfl hyz, a2, a3, a2.symm, absurd rfl hyz]
  have nt : ∀ x, t ≠ t.succAbove x := fun x => (Fin.succAbove_ne t x).symm
  have five : ∀ z, (z = p ∨ z = q) → T'.deg z ≤ 5 → T.deg (t.succAbove z) = 5 := fun z hz d => by
    have hz' : z = X ∨ z = p ∨ z = q := .inr hz
    have k := h.dg z
    rw [ite_eq_right (noc z hz')] at k
    have := h.d5 z (by rintro rfl; rcases hz with e | e; exacts [m.ne.1 e, m.ne.2.2 e])
    omega
  refine ⟨?_, five p (.inl rfl) dp, five q (.inr rfl) dq, ?_⟩
  · rw [card_insert_of_notMem (by simp [nt]), card_eq_three.2 ⟨_, _, _, inj.ne m.ne.1, inj.ne m.ne.2.2, inj.ne m.ne.2.1, rfl⟩]
  generalize hSd : ({t, t.succAbove X, t.succAbove p, t.succAbove q} : Finset (Fin 13))ᶜ = S
  have memS : ∀ x, t.succAbove x ∈ S ↔ ¬ (x = X ∨ x = p ∨ x = q) := by
    intro x; simp [← hSd, inj.eq_iff, Fin.succAbove_ne]
  have hS : ∀ v ∈ S, ∃ x, v = t.succAbove x ∧ ¬ (x = X ∨ x = p ∨ x = q) := by
    intro v hv
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (x := v) (y := t) (by rintro rfl; simp [← hSd] at hv)
    exact ⟨x, rfl, (memS x).1 hv⟩
  intro u hu v hv huv
  obtain ⟨x, rfl, hx⟩ := hS u hu
  obtain ⟨y, rfl, hy⟩ := hS v hv
  obtain ⟨w, hw⟩ := huv.tri
  obtain ⟨w', hww, hw', -⟩ := hw.other
  have use : ∀ w, T.Tri (t.succAbove x) (t.succAbove y) w → w ∈ S →
      ∃ f ∈ T.faces, t.succAbove x ∈ f ∧ t.succAbove y ∈ f ∧ f ⊆ S := fun w hw k => by
    refine ⟨_, hw, by simp, by simp, fun u hu' => ?_⟩
    simp only [mem_insert, mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    exacts [hu, hv, k]
  by_contra hcon
  have k1 : w ∉ S := fun k => hcon (use w hw k)
  have k2 : w' ∉ S := fun k => hcon (use w' hw' k)
  -- `T` and another mark
  have atT : ∀ w', T.Tri (t.succAbove x) (t.succAbove y) t → T.Tri (t.succAbove x) (t.succAbove y) w' →
      w' ≠ t → w' ∈ S := by
    intro w' hw hw' hne
    by_contra k
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [memS, not_not] at k
    have hx' := nbr3 h.ab h.bc h.ca (x := t.succAbove x) hw.rot.rot.adj
    have hy' := nbr3 h.ab h.bc h.ca (x := t.succAbove y) hw.rot.adj.symm
    simp only [inj.eq_iff] at hx' hy'
    exact far x y z hx' hy' k ((h.face _ _ _).2 (.inl hw'))
  by_cases e1 : w = t
  · subst e1; exact k2 (atT w' hw hw' hww)
  by_cases e2 : w' = t
  · subst e2; exact k1 (atT w hw' hw hww.symm)
  -- two of the last three
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq e1
  obtain ⟨z', rfl⟩ := Fin.exists_succAbove_eq e2
  rw [memS, not_not] at k1 k2
  have hz : z ≠ z' := fun e => hww (by rw [e])
  exact h.flag.opp h.four ((h.face _ _ _).2 (.inl hw)) ((h.face _ _ _).2 (.inl hw')) hz (adj z z' k1 k2 hz)

/-! ### `U, V` adjacent -/

/-- "The links at `U, V` respectively as `(V, C, R_U, I_U, L_U, X)`, `(U, C, R_V, I_V, L_V, X)`". -/
structure Links (T' : SphereTri 12) (U V C X : Fin 12) (r s : ZMod 6 → Fin 12) : Prop where
  hr : T'.Cyc U r
  hs : T'.Cyc V s
  r0 : r 0 = V
  r1 : r 1 = C
  r5 : r 5 = X
  s0 : s 0 = U
  s1 : s 1 = C
  s5 : s 5 = X

namespace Links
variable {U V C : Fin 12} {r s : ZMod 6 → Fin 12}

theorem symm (L : Links T' U V C X r s) : Links T' V U C X s r :=
  ⟨L.hs, L.hr, L.s0, L.s1, L.s5, L.r0, L.r1, L.r5⟩

theorem uv (L : Links T' U V C X r s) : T'.Tri U V C := by
  have := L.hr.face 0
  rwa [show (0 + 1 : ZMod 6) = 1 from rfl, L.r0, L.r1] at this
theorem ux (L : Links T' U V C X r s) : T'.Tri U V X := by
  have := L.hr.face 5
  rw [show (5 + 1 : ZMod 6) = 0 from rfl, L.r0, L.r5] at this
  exact this.swap

/-- "The six named `R, I, L` vertices are distinct. For example, any coincidence between the two
lists would give another common neighbor of `U, V`." -/
theorem cross (L : Links T' U V C X r s) (hF : T'.Flag) (i j : ZMod 6) (h1 : i ≠ 1) (h5 : i ≠ 5) :
    r i ≠ s j := fun e => by
  have hCX : C ≠ X := by
    rw [← L.r1, ← L.r5]; exact fun e => absurd (L.hr.inj e) (by decide)
  have f := hF U V (r i) L.uv.adj (e ▸ L.hs.adj j) (L.hr.adj i)
  rcases L.uv.two L.ux hCX f with k | k
  · exact h1 (L.hr.inj (k.trans L.r1.symm))
  · exact h5 (L.hr.inj (k.trans L.r5.symm))

/-- The links give the face `C R_U R_V`. -/
theorem crr (L : Links T' U V C X r s) (dC : T'.deg C = 4) : T'.Tri C (r 2) (s 2) := by
  have f1 := L.hr.face 1; have g1 := L.hs.face 1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.r1] at f1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.s1] at g1
  have uv := L.uv
  have := close4 dC (a := r 2) (b := U) (c := V) (d := s 2) (by perm f1) (by perm uv) (by perm g1)
    (fun e => absurd (L.hr.inj (e.trans L.r0.symm)) (by decide))
    (fun e => absurd (L.hs.inj (e.symm.trans L.s0.symm)) (by decide))
  perm this

/-- The links give the face `X L_U L_V`. -/
theorem xll (L : Links T' U V C X r s) (dX : T'.deg X = 4) : T'.Tri X (r 4) (s 4) := by
  have f1 := L.hr.face 4; have g1 := L.hs.face 4
  rw [show (4 + 1 : ZMod 6) = 5 from rfl, L.r5] at f1
  rw [show (4 + 1 : ZMod 6) = 5 from rfl, L.s5] at g1
  have ux := L.ux
  have := close4 dX (a := r 4) (b := U) (c := V) (d := s 4) (by perm f1) (by perm ux) (by perm g1)
    (fun e => absurd (L.hr.inj (e.trans L.r0.symm)) (by decide))
    (fun e => absurd (L.hs.inj (e.symm.trans L.s0.symm)) (by decide))
  perm this

/-- The insertion face is `C U R_U`: "the opposites of `T` are `V, R_V, I_U`". -/
theorem side (L : Links T' U V C X r s) (h : Del T T' t a b c X)
    (dC : T'.deg C = 4) (dX : T'.deg X = 4) (d5 : ∀ v, v ≠ U → v ≠ V → T'.deg v ≤ 5)
    (hE : ({C, U, r 2} : Finset (Fin 12)) = {a, b, c}) : 
    Marked T t (t.succAbove X) (t.succAbove (r 4)) (t.succAbove (s 4)) := by
  have hF := h.flag
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (L.hr.inj e)
  have sn : ∀ i j : ZMod 6, i ≠ j → s i ≠ s j := fun i j h e => h (L.hs.inj e)
  have rU : ∀ i, r i ≠ U := fun i => (L.hr.adj i).1.symm
  have sV : ∀ i, s i ≠ V := fun i => (L.hs.adj i).1.symm
  have f2 : T'.Tri U (r 2) (r 3) := L.hr.face 2
  have uv := L.uv
  have cr := L.crr dC
  refine h.marks (P3 := V) (P1 := r 3) (P2 := s 2) hE (by perm uv) ?_ f2 ?_ (by perm cr) ?_
    (L.xll dX) (d5 _ (rU 4) ?_) (d5 _ ?_ (sV 4)) ?_
  · rw [← L.r0]; exact rn _ _ (by decide)
  · rw [← L.r1]; exact rn _ _ (by decide)
  · rw [← L.s0]; exact sn _ _ (by decide)
  · rw [← L.r0]; exact rn _ _ (by decide)
  · rw [← L.s0]; exact sn _ _ (by decide)
  · rintro z (rfl | rfl | rfl)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← L.r1, ← L.r5]; exact rn _ _ (by decide)
      · rw [← L.r5]; exact rU _
      · rw [← L.r5]; exact rn _ _ (by decide)
      · rw [← L.r5]; exact rn _ _ (by decide)
      · rw [← L.s5]; exact sn _ _ (by decide)
      · rw [← L.s5]; exact sV _
    · refine ⟨?_, rU _, rn _ _ (by decide), rn _ _ (by decide), L.cross hF _ _ (by decide) (by decide), ?_⟩
      · rw [← L.r1]; exact rn _ _ (by decide)
      · rw [← L.r0]; exact rn _ _ (by decide)
    · refine ⟨?_, ?_, (L.cross hF _ _ (by decide) (by decide)).symm,
        (L.cross hF _ _ (by decide) (by decide)).symm, sn _ _ (by decide), sV _⟩
      · rw [← L.s1]; exact sn _ _ (by decide)
      · rw [← L.s0]; exact sn _ _ (by decide)

/-- The insertion face is `C R_U R_V`: the opposites of `T` "are `U, V` and the vertex across
`R_U R_V` from `C`, which cannot be `L_U, L_V` by chordlessness of the two links". -/
theorem mid (L : Links T' U V C X r s) (h : Del T T' t a b c X)
    (dC : T'.deg C = 4) (dX : T'.deg X = 4) (d5 : ∀ v, v ≠ U → v ≠ V → T'.deg v ≤ 5)
    (hE : ({C, r 2, s 2} : Finset (Fin 12)) = {a, b, c}) : 
    Marked T t (t.succAbove X) (t.succAbove (r 4)) (t.succAbove (s 4)) := by
  have hF := h.flag
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (L.hr.inj e)
  have sn : ∀ i j : ZMod 6, i ≠ j → s i ≠ s j := fun i j h e => h (L.hs.inj e)
  have rU : ∀ i, r i ≠ U := fun i => (L.hr.adj i).1.symm
  have sV : ∀ i, s i ≠ V := fun i => (L.hs.adj i).1.symm
  have f1 := L.hr.face 1; have g1 := L.hs.face 1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.r1] at f1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.s1] at g1
  have cr := L.crr dC
  obtain ⟨W, hWC, hW, -⟩ := cr.rot.other
  -- chordlessness
  have n4 : W ≠ r 4 := fun e => by
    have a1 : T'.Adj (r 2) (r 4) := by rw [← e]; exact hW.swap.adj
    rcases L.hr.chord hF a1 with k | k <;> revert k <;> decide
  have n5 : W ≠ X := fun e => by
    have a1 : T'.Adj (r 2) (r 5) := by rw [L.r5, ← e]; exact hW.swap.adj
    rcases L.hr.chord hF a1 with k | k <;> revert k <;> decide
  have m4 : W ≠ s 4 := fun e => by
    have a1 : T'.Adj (s 2) (s 4) := by rw [← e]; exact hW.rot.adj
    rcases L.hs.chord hF a1 with k | k <;> revert k <;> decide
  refine h.marks (P3 := U) (P1 := W) (P2 := V) hE (by perm f1) ?_ hW hWC (by perm g1) ?_
    (L.xll dX) (d5 _ (rU 4) ?_) (d5 _ ?_ (sV 4)) ?_
  · rw [← L.s0]; exact sn _ _ (by decide)
  · rw [← L.r0]; exact rn _ _ (by decide)
  · rw [← L.r0]; exact rn _ _ (by decide)
  · rw [← L.s0]; exact sn _ _ (by decide)
  · rintro z (rfl | rfl | rfl)
    · refine ⟨?_, ?_, ?_, n5.symm, ?_, ?_⟩
      · rw [← L.r1, ← L.r5]; exact rn _ _ (by decide)
      · rw [← L.r5]; exact rn _ _ (by decide)
      · rw [← L.s5]; exact sn _ _ (by decide)
      · rw [← L.s5]; exact sV _
      · rw [← L.r5]; exact rU _
    · refine ⟨?_, rn _ _ (by decide), L.cross hF _ _ (by decide) (by decide), n4.symm, ?_, rU _⟩
      · rw [← L.r1]; exact rn _ _ (by decide)
      · rw [← L.r0]; exact rn _ _ (by decide)
    · refine ⟨?_, (L.cross hF _ _ (by decide) (by decide)).symm, sn _ _ (by decide), m4.symm, sV _, ?_⟩
      · rw [← L.s1]; exact sn _ _ (by decide)
      · rw [← L.s0]; exact sn _ _ (by decide)

end Links

theorem exists_links {U V C : Fin 12} (hU : T'.deg U = 6) (hV : T'.deg V = 6) (h1 : T'.Tri U V C)
    (h2 : T'.Tri U V X) (hCX : C ≠ X) : ∃ r s, Links T' U V C X r s := by
  have one : ∀ U V, T'.deg U = 6 → T'.Tri U V C → T'.Tri U V X →
      ∃ r : ZMod 6 → Fin 12, T'.Cyc U r ∧ r 0 = V ∧ r 1 = C ∧ r 5 = X := by
    intro U V hU h1 h2
    obtain ⟨r, hr, r0, r1⟩ := exists_cyc hU h1
    refine ⟨r, hr, r0, r1, ?_⟩
    have f := hr.face 5
    rw [show (5 + 1 : ZMod 6) = 0 from rfl, r0] at f
    exact h1.last h2 hCX f.swap (by rw [← r1]; exact fun e => absurd (hr.inj e) (by decide))
  obtain ⟨r, hr, r0, r1, r5⟩ := one U V hU h1 h2
  obtain ⟨s, hs, s0, s1, s5⟩ := one V U hV (by perm h1) (by perm h2)
  exact ⟨r, s, hr, hs, r0, r1, r5, s0, s1, s5⟩

/-- `U, V` adjacent, both seeing `C = a` and `X`. The face `ABC` is on `C`: it is `C U V`, "already
treated since `T, X` would be opposite at `UV`", or `C U R_U`, `C V R_V`, `C R_U R_V`. -/
theorem Del.adjacent (h : Del T T' t a b c X)
    (ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces → ({a, b, d} : Finset (Fin 13)) ∈ T.faces →
      c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b → 5 ≤ T.deg c ∨ 5 ≤ T.deg d)
    {U V : Fin 12} (hU : T'.deg U = 6) (hV : T'.deg V = 6) (uva : T'.Tri U V a) (uvX : T'.Tri U V X)
    (da : T'.deg a = 4) (dX : T'.deg X = 4) (d5 : ∀ v, v ≠ U → v ≠ V → T'.deg v ≤ 5) :
    ∃ p q, Marked T t (t.succAbove X) p q := by
  obtain ⟨r, s, L⟩ := exists_links hU hV uva uvX h.aX
  have f1 := L.hr.face 1; have g1 := L.hs.face 1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.r1] at f1
  rw [show (1 + 1 : ZMod 6) = 2 from rfl, L.s1] at g1
  have cr := L.crr da
  obtain ⟨q, hq, q0, q1⟩ := exists_cyc da (show T'.Tri a U V by perm uva)
  have k1 := hq.face 1; have k3 := hq.face 3
  rw [show (1 + 1 : ZMod 4) = 2 from rfl, q1] at k1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, q0] at k3
  have q2 : q 2 = s 2 := Tri.last (a := a) (b := V) (c := U) (d := s 2) (by perm uva) (by perm g1)
    (by rw [← L.s0]; exact fun e => absurd (L.hs.inj e) (by decide)) k1
    (by rw [← q0]; exact fun e => absurd (hq.inj e) (by decide))
  have q3 : q 3 = r 2 := Tri.last (a := a) (b := U) (c := V) (d := r 2) (by perm uva) (by perm f1)
    (by rw [← L.r0]; exact fun e => absurd (L.hr.inj e) (by decide)) (by perm k3)
    (by rw [← q1]; exact fun e => absurd (hq.inj e) (by decide))
  have key : ∀ x y, ((b = x ∧ c = y) ∨ (b = y ∧ c = x)) → ({a, x, y} : Finset (Fin 12)) = {a, b, c} := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [pair_comm]
  obtain ⟨i, hi⟩ := hq.all b c h.abc
  have hi' := key _ _ hi
  fin_cases i
  · exfalso
    change ({a, q 0, q 1} : Finset (Fin 12)) = _ at hi'
    rw [q0, q1] at hi'
    have mem : ∀ x, x ∈ ({a, U, V} : Finset (Fin 12)) → x = a ∨ x = b ∨ x = c := fun x hx => by
      rw [hi'] at hx; simpa using hx
    have mU := mem U (by simp); have mV := mem V (by simp)
    have t1 := h.two uva.ne.1 mU mV
    have t2 : T.Tri (t.succAbove U) (t.succAbove V) (t.succAbove X) := by
      refine ((h.face _ _ _).1 uvX).resolve_right fun e => ?_
      have : X ∈ ({a, b, c} : Finset (Fin 12)) := by rw [← e]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e | e
      exacts [h.aX e.symm, h.rot.aX e.symm, h.rot.rot.aX e.symm]
    have := ho _ _ _ _ t1.rot t2 (Fin.succAbove_ne t X).symm (by have := h.dg U; omega)
      (by have := h.dg V; omega)
    have := h.dt; have := h.dX
    omega
  · change ({a, q 1, q 2} : Finset (Fin 12)) = _ at hi'
    rw [q1, q2] at hi'
    exact ⟨_, _, L.symm.side h da dX (fun v h1 h2 => d5 v h2 h1) hi'⟩
  · change ({a, q 2, q 3} : Finset (Fin 12)) = _ at hi'
    rw [q2, q3, pair_comm] at hi'
    exact ⟨_, _, L.mid h da dX d5 hi'⟩
  · change ({a, q 3, q 0} : Finset (Fin 12)) = _ at hi'
    rw [q3, q0, pair_comm] at hi'
    exact ⟨_, _, L.side h da dX d5 hi'⟩

/-! ### `U, V` not adjacent -/

open Twelve in
/-- "Up to reversal `ABC` is `C R₁ M`. Mark `T, X, R_k, R_(k+1)`. Again the last three form a face
away from `T`, and the opposites of `T` are `U, R₅, S₁`." -/
theorem Del.pentagon (h : Del T T' t a b c X) (h12 : Twelve T') {U : Fin 12}
    {r w : ZMod 6 → Fin 12} (o : One T' U r w) (hU : 6 ≤ T'.deg U) {k : ZMod 6} (hk : k = 2 ∨ k = 3)
    (hX : w k = X) (hE : ({r 0, r 1, w 0} : Finset (Fin 12)) = {a, b, c}) :
    Marked T t (t.succAbove X) (t.succAbove (r k)) (t.succAbove (r (k + 1))) := by
  obtain ⟨-, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h12 o hU
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (o.ring.cyc.inj e)
  have wr := h12.wr o.ring
  have rU : ∀ i, r i ≠ U := fun i => (o.ring.cyc.adj i).1.symm
  have wU := o.ring.wU
  have u0 : T'.Tri U (r 0) (r 1) := o.ring.cyc.face 0
  have m : T'.Tri X (r k) (r (k + 1)) := by have := o.ring.rim k; rw [← hX]; perm this
  refine h.marks (P3 := U) (P1 := w 1) (P2 := r 5) hE (by perm u0) (wU 0).symm x1 (wr _ _)
    (by perm r5) (rn _ _ (by decide)) m (o.five k ?_).le (o.five (k + 1) ?_).le ?_
  · rcases hk with rfl | rfl <;> decide
  · rcases hk with rfl | rfl <;> decide
  · rintro z (rfl | rfl | rfl)
    · rw [← hX]
      refine ⟨wr _ _, wr _ _, wn _ _ ?_ ?_ ?_, wn _ _ ?_ ?_ ?_, wr _ _, wU _⟩ <;>
        rcases hk with rfl | rfl <;> decide
    · refine ⟨rn _ _ ?_, rn _ _ ?_, (wr _ _).symm, (wr _ _).symm, rn _ _ ?_, rU _⟩ <;>
        rcases hk with rfl | rfl <;> decide
    · refine ⟨rn _ _ ?_, rn _ _ ?_, (wr _ _).symm, (wr _ _).symm, rn _ _ ?_, rU _⟩ <;>
        rcases hk with rfl | rfl <;> decide

open Twelve in
theorem Del.apart (h : Del T T' t a b c X) (h12 : Twelve T') (hI : T.NoIndepThree)
    {U V : Fin 12} {r w : ZMod 6 → Fin 12} (o : One T' U r w) (hU : 6 ≤ T'.deg U) (hV : 6 ≤ T'.deg V)
    (hUV : U ≠ V) (nUV : ¬ T'.Adj U V) {k : ZMod 6} (hk : k = 2 ∨ k = 3) (hX : w k = X)
    (ha : r 0 = a) : ∃ p q, Marked T t (t.succAbove X) p q := by
  -- "neither can have been of degree seven in the original graph"
  have nU : ¬ (U = a ∨ U = b ∨ U = c) := fun hc => by
    have e := h.dg U
    rw [ite_eq_left hc] at e
    have e' := h.dg V
    have inj := Fin.succAbove_right_injective (p := t)
    have n1 : ¬ T.Adj (t.succAbove U) (t.succAbove V) := fun k => nUV ((h.adj _ _).2 k)
    have := hI {t.succAbove U, t.succAbove V} (by
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hxy.1 rfl, n1 hxy, n1 hxy.symm, hxy.1 rfl])
    rw [sum_pair (inj.ne hUV)] at this
    omega
  obtain ⟨w5, wn, r1, r2, r3, r4, r5, r0, x1, x2, x3, x4, x5⟩ := One.facts h12 o hU
  have wr := h12.wr o.ring
  have u0 : T'.Tri U (r 0) (r 1) := o.ring.cyc.face 0
  have u5 : T'.Tri U (r 5) (r 0) := o.ring.cyc.face 5
  have wU := o.ring.wU
  have rn : ∀ i j : ZMod 6, i ≠ j → r i ≠ r j := fun i j h e => h (o.ring.cyc.inj e)
  -- the four faces at `C`
  obtain ⟨q, hq, q0, q1⟩ := exists_cyc o.l0 (show T'.Tri (r 0) U (r 1) by perm u0)
  have k1 := hq.face 1; have k3 := hq.face 3
  rw [show (1 + 1 : ZMod 4) = 2 from rfl, q1] at k1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, q0] at k3
  have q2 : q 2 = w 0 := Tri.last (a := r 0) (b := r 1) (c := U) (d := w 0) (by perm u0) r0
    (wU 0).symm k1 (by rw [← q0]; exact fun e => absurd (hq.inj e) (by decide))
  have q3 : q 3 = r 5 := Tri.last (a := r 0) (b := U) (c := r 1) (d := r 5) (by perm u0) (by perm u5)
    (rn _ _ (by decide)) (by perm k3) (by rw [← q1]; exact fun e => absurd (hq.inj e) (by decide))
  have key : ∀ x y, ((b = x ∧ c = y) ∨ (b = y ∧ c = x)) → ({r 0, x, y} : Finset (Fin 12)) = {a, b, c} := by
    rw [ha]
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [pair_comm]
  obtain ⟨i, hi⟩ := hq.all b c (by rw [ha]; exact h.abc)
  have hi' := key _ _ hi
  have mU : ∀ x y : Fin 12, ({r 0, x, y} : Finset (Fin 12)) = {a, b, c} → x ≠ U ∧ y ≠ U := by
    intro x y e
    constructor <;> rintro rfl <;> refine nU ?_
    · have : x ∈ ({a, b, c} : Finset (Fin 12)) := by rw [← e]; simp
      simpa using this
    · have : y ∈ ({a, b, c} : Finset (Fin 12)) := by rw [← e]; simp
      simpa using this
  fin_cases i
  · exact absurd q0 (mU _ _ hi').1
  · change ({r 0, q 1, q 2} : Finset (Fin 12)) = _ at hi'
    rw [q1, q2] at hi'
    exact ⟨_, _, h.pentagon h12 o hU hk hX hi'⟩
  · change ({r 0, q 2, q 3} : Finset (Fin 12)) = _ at hi'
    rw [q2, q3, pair_comm] at hi'
    refine ⟨_, _, h.pentagon h12 (One.refl h12 o) hU (k := -k - 1) ?_ ?_ ?_⟩
    · rcases hk with rfl | rfl <;> decide
    · change w (-(-k - 1) - 1) = X
      rw [show -(-k - 1) - 1 = k by ring, hX]
    · change ({r 0, r 5, w 5} : Finset (Fin 12)) = _
      rw [w5]; exact hi'
  · exact absurd q0 (mU _ _ hi').2

open Twelve in
/-- Cases `r = 0` and `r = 1`. -/
theorem Del.one_case (h : Del T T' t a b c X) (hI : T.NoIndepThree)
    (ho : ∀ a b c d, ({a, b, c} : Finset (Fin 13)) ∈ T.faces → ({a, b, d} : Finset (Fin 13)) ∈ T.faces →
      c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b → 5 ≤ T.deg c ∨ 5 ≤ T.deg d)
    (hb : T'.deg b ≠ 4) (hc : T'.deg c ≠ 4) : ∃ p q, Marked T t (t.succAbove X) p q := by
  classical
  have aX := h.aX; have bX := h.rot.aX; have cX := h.rot.rot.aX
  have Xl : T'.deg X = 4 := by rw [h.low_iff X aX.symm bX.symm cX.symm, h.dX]
  have h5 : ∀ v, v ≠ a → v ≠ X → 5 ≤ T'.deg v := by
    intro v h1 h3
    by_cases hv : v = b
    · subst hv; have := h.four v; omega
    by_cases hv' : v = c
    · subst hv'; have := h.four v; omega
    · rw [h.low_iff v h1 hv hv']; exact h.d5 v h3
  have hd := T'.deficit12
  have hsum : ∑ v, (5 - T'.deg v) = (5 - T'.deg a) + (5 - T'.deg X) := by
    rw [← sum_pair (f := fun v => 5 - T'.deg v) aX]
    symm
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    simp only [mem_insert, mem_singleton, not_or] at hv
    have := h5 v hv.1 hv.2
    omega
  have h4a := h.four a
  have h12 : Twelve T' := ⟨h.flag, h.four, by omega⟩
  obtain ⟨e2, U, V, hUV, hU, hV⟩ := h12.two_highs (by omega)
  have ha : T'.deg a = 4 := by omega
  have lows : ∀ v, T'.deg v = 4 → v = a ∨ v = X := fun v hv => by
    by_contra k
    push Not at k
    have := h5 v k.1 k.2; omega
  have highs : ∀ v, v ≠ U → v ≠ V → T'.deg v ≤ 5 := fun v h1 h2 => h12.highs hUV h1.symm h2.symm hU hV
  have ringAt : ∀ U, 6 ≤ T'.deg U → ∃ r w : ZMod 6 → Fin 12, T'.Ring U r w := fun U hU => by
    obtain ⟨x, y, -, -, -, hf⟩ := T'.exists_face U
    exact exists_ring (h12.six hU) hf
  by_cases hadj : T'.Adj U V
  · -- "If `U, V` are adjacent they both see `C, X`."
    have both : ∀ U V, 6 ≤ T'.deg U → 6 ≤ T'.deg V → T'.Adj U V → T'.Adj U a ∧ T'.Adj U X := by
      intro U V hU hV hadj
      obtain ⟨r, w, hR⟩ := ringAt U hU
      obtain ⟨i, rfl⟩ := hR.cyc.of_adj hadj
      have h2 := h12.ring_two hR (h12.six hU) hV
      have hs : (univ.filter fun i => T'.deg (r i) = 4).image r = {a, X} := by
        refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
          simpa using lows _ (mem_filter.1 hj).2
        · rw [card_image_of_injective _ hR.cyc.inj, h2]; exact card_le_two
      have hm : ∀ v, v ∈ ({a, X} : Finset (Fin 12)) → T'.Adj U v := fun v hv => by
        rw [← hs] at hv
        obtain ⟨j, -, rfl⟩ := mem_image.1 hv
        exact hR.cyc.adj j
      exact ⟨hm a (by simp), hm X (by simp)⟩
    obtain ⟨u1, u2⟩ := both U V hU hV hadj
    obtain ⟨v1, v2⟩ := both V U hV hU hadj.symm
    exact h.adjacent ho (h12.six hU) (h12.six hV) (h.flag _ _ _ hadj v1 u1) (h.flag _ _ _ hadj v2 u2)
      ha Xl highs
  · -- "Each high sees one low and the two see different lows."
    have see : ∀ U V, U ≠ V → 6 ≤ T'.deg U → 6 ≤ T'.deg V → ¬ T'.Adj U V →
        (∀ v, v ≠ U → v ≠ V → T'.deg v ≤ 5) → ∃ r w : ZMod 6 → Fin 12, One T' U r w ∧
          ∃ k : ZMod 6, (k = 2 ∨ k = 3) ∧ T'.deg (w k) = 4 ∧ T'.Adj V (w k) := by
      intro U V hUV hU hV hadj highs
      obtain ⟨r, w, hR⟩ := ringAt U hU
      have d := h12.six hU
      rcases h12.ring_low hR d with c1 | c2
      · obtain ⟨-, i₀, o, -, k, hk, l, V', hV', n1, -, n2⟩ := h12.case_one hR d c1
        obtain rfl : V' = V := by
          by_contra n; have := highs V' n1 n; omega
        exact ⟨_, _, o, k, hk, l, n2⟩
      · obtain ⟨i, hi⟩ := h12.case_two hR d c2
        have hiV : r i = V := by
          by_contra n; have := highs _ (hR.cyc.adj i).1.symm n; omega
        exact absurd (hiV ▸ hR.cyc.adj i) hadj
    have fin : ∀ U V, U ≠ V → 6 ≤ T'.deg U → 6 ≤ T'.deg V → ¬ T'.Adj U V →
        ∀ r w : ZMod 6 → Fin 12, One T' U r w → ∀ k : ZMod 6, (k = 2 ∨ k = 3) → T'.deg (w k) = 4 →
        r 0 = a → ∃ p q, Marked T t (t.succAbove X) p q := by
      intro U V hUV hU hV hadj r w o k hk l e
      have hX : w k = X := (lows _ l).resolve_left fun x => h12.wr o.ring k 0 (x.trans e.symm)
      exact h.apart h12 hI o hU hV hUV hadj hk hX e
    obtain ⟨r, w, o, k, hk, l, n⟩ := see U V hUV hU hV hadj highs
    rcases lows _ o.l0 with e | e
    · exact fin U V hUV hU hV hadj r w o k hk l e
    · -- name `U` so that `C` is in its link
      have hwa : w k = a := (lows _ l).resolve_right fun x => h12.wr o.ring k 0 (x.trans e.symm)
      obtain ⟨r', w', o', k', hk', l', -⟩ := see V U hUV.symm hV hU (fun x => hadj x.symm)
        fun v h1 h2 => highs v h2 h1
      refine fin V U hUV.symm hV hU (fun x => hadj x.symm) r' w' o' k' hk' l' ?_
      obtain ⟨j, hj⟩ := o'.ring.cyc.of_adj (hwa ▸ n)
      have : j = 0 := by by_contra k; have := o'.five j k; rw [← hj] at this; omega
      rw [hj, this]

end Ch4B
end KeplerHand
