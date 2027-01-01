module

public import KeplerHand.Ch4A.PrintedText
public import KeplerHand.Ch4A.PrintedRings
public import KeplerHand.Ch4A.Failure
public import KeplerHand.Ch5.Inputs

/-! Section 4 of the paper, "What a flip can produce" with (F1), "A high edge with two low
opposites" and "Reproducing the table": the printed statements that the main proof does not contain
in this form. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri Ch4B
namespace Ch4A

/-! ### An edge with both opposites low can be flipped -/

/-- A set of vertices that contains the third corner of every face with two corners in it, and a
face, is everything. -/
theorem closed_univ {T : SphereTri 13} (A : Finset (Fin 13)) {p : Fin 13} (hp : p ∈ A)
    (h : ∀ a b, T.Adj a b → a ∈ A → b ∈ A) (v : Fin 13) : v ∈ A := by
  obtain ⟨w⟩ := T.conn.preconnected p v
  induction w with
  | nil => exact hp
  | cons e _ ih =>
    refine ih (h _ _ ?_ hp)
    rw [SimpleGraph.fromRel_adj] at e
    obtain ⟨h1, ⟨f, hf, h2, h3⟩ | ⟨f, hf, h2, h3⟩⟩ := e
    exacts [⟨h1, f, hf, h2, h3⟩, ⟨h1, f, hf, h3, h2⟩]

/-- A vertex whose link runs once through `a b c d`: the neighbors. -/
theorem nbs4 {T : SphereTri 13} {v a b c d : Fin 13} (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (h4 : T.Tri v d a) (hac : a ≠ c) (hbd : b ≠ d) (e : Fin 13)
    (he : T.Adj v e) : e = a ∨ e = b ∨ e = c ∨ e = d := by
  obtain ⟨f, hf⟩ := he.tri
  have k1 : ∀ e, T.Tri v a e → e = b ∨ e = d := fun e he => h1.two h4.swap hbd he
  have k2 : ∀ e, T.Tri v b e → e = a ∨ e = c := fun e he => h1.swap.two h2 hac he
  have k3 : ∀ e, T.Tri v c e → e = b ∨ e = d := fun e he => h2.swap.two h3 hbd he
  have k4 : ∀ e, T.Tri v d e → e = a ∨ e = c := fun e he => h4.two h3.swap hac he
  have cl := link_closed4A ({a, b, c, d} : Finset (Fin 13)) (p := a) (by simp) h1 (by
    intro s t hst hs
    simp only [mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · have := k1 _ hst; tauto
    · have := k2 _ hst; tauto
    · have := k3 _ hst; tauto
    · have := k4 _ hst; tauto) e f hf
  simpa using cl

/-- The same for a link of three vertices. -/
theorem nbs3 {T : SphereTri 13} {v a b c : Fin 13} (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c a) (e : Fin 13) (he : T.Adj v e) : e = a ∨ e = b ∨ e = c := by
  obtain ⟨f, hf⟩ := he.tri
  have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne
  have k1 : ∀ e, T.Tri v a e → e = b ∨ e = c := fun e he => h1.two h3.swap n2.2.1 he
  have k2 : ∀ e, T.Tri v b e → e = a ∨ e = c := fun e he => h1.swap.two h2 n3.2.1.symm he
  have k3 : ∀ e, T.Tri v c e → e = b ∨ e = a := fun e he => h2.swap.two h3 n1.2.1.symm he
  have cl := link_closed4A ({a, b, c} : Finset (Fin 13)) (p := a) (by simp) h1 (by
    intro s t hst hs
    simp only [mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · have := k1 _ hst; tauto
    · have := k2 _ hst; tauto
    · have := k3 _ hst; tauto) e f hf
  simpa using cl

/-- "Filling either remaining triangle adds a neighbor to both low vertices": if `X P Y` and
`X Q Y` are both not faces, the low vertex `X` would have five neighbors. -/
theorem one_filled {T : SphereTri 13} {P Q X Y : Fin 13} (hx : T.Tri P Q X)
    (hy : T.Tri P Q Y) (dX : T.deg X ≤ 4) (hadj : T.Adj X Y) :
    T.Tri X P Y ∨ T.Tri X Q Y := by
  by_contra hn
  push Not at hn
  obtain ⟨c1, c2⟩ := hn
  obtain ⟨c, hc⟩ := hadj.tri
  obtain ⟨d, hdc, hd, -⟩ := hc.other
  have hPQ : T.Tri X P Q := hx.rot.rot
  obtain ⟨a, haQ, ha, -⟩ := hPQ.other
  obtain ⟨b, hbP, hb, -⟩ := hPQ.swap.other
  have nX := hx.ne
  have nY := hy.ne
  have hcP : c ≠ P := by rintro rfl; exact c1 hc.swap
  have hcQ : c ≠ Q := by rintro rfl; exact c2 hc.swap
  have hdP : d ≠ P := by rintro rfl; exact c1 hd.swap
  have hdQ : d ≠ Q := by rintro rfl; exact c2 hd.swap
  have key : ({{X, P, Q}, {X, P, a}, {X, Q, b}, {X, Y, c}, {X, Y, d}} :
      Finset (Finset (Fin 13))).card ≤ T.deg X := by
    rw [deg_eq_card]
    refine card_le_card ?_
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rw [mem_filter]
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [⟨hPQ, by simp⟩, ⟨ha, by simp⟩, ⟨hb, by simp⟩, ⟨hc, by simp⟩, ⟨hd, by simp⟩]
  have hPX := nX.2.2
  have hQX := nX.2.1
  have hPY := nY.2.2
  have hQY := nY.2.1
  have h5 : ({{X, P, Q}, {X, P, a}, {X, Q, b}, {X, Y, c}, {X, Y, d}} :
      Finset (Finset (Fin 13))).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton, not_or]
    · exact ne3' hc.ne.2.2.symm hc.ne.2.1.symm hdc.symm
    · exact ⟨ne3 hQX hQY hcQ.symm, ne3 hQX hQY hdQ.symm⟩
    · exact ⟨ne3 hPX nX.1 hbP.symm, ne3 hPX hPY hcP.symm, ne3 hPX hPY hdP.symm⟩
    · exact ⟨ne3' hQX nX.1.symm haQ.symm, ne3 hPX nX.1 hbP.symm, ne3 hPX hPY hcP.symm,
        ne3 hPX hPY hdP.symm⟩
  omega

/-- "This uses their entire allowance": with `P Q X` and `P X Y` faces and `Q X Y` not a face, the
low vertex `X` has exactly one more neighbor, joined to `Q` and `Y`. -/
theorem one_inside {T : SphereTri 13} {P Q X Y : Fin 13} (h1 : T.Tri X P Q) (h2 : T.Tri X P Y)
    (hQY : Q ≠ Y) (hn : ¬ T.Tri X Q Y) (dX : T.deg X ≤ 4) :
    ∃ b, b ≠ P ∧ T.Tri X Q b ∧ T.Tri X Y b := by
  obtain ⟨b, hbP, hb, -⟩ := h1.swap.other
  obtain ⟨c, hcP, hc, -⟩ := h2.swap.other
  refine ⟨b, hbP, hb, ?_⟩
  by_cases hbc : b = c
  · rw [hbc]; exact hc
  exfalso
  obtain ⟨e, heQ, he, -⟩ := hb.swap.other
  have n1 := h1.ne; have n2 := h2.ne; have n3 := hb.ne; have n4 := hc.ne; have n5 := he.ne
  have hbY : b ≠ Y := by rintro rfl; exact hn hb
  have hcQ : c ≠ Q := by rintro rfl; exact hn hc.swap
  have key : ({{X, P, Q}, {X, P, Y}, {X, Q, b}, {X, Y, c}, {X, b, e}} :
      Finset (Finset (Fin 13))).card ≤ T.deg X := by
    rw [deg_eq_card]
    refine card_le_card ?_
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rw [mem_filter]
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [⟨h1, by simp⟩, ⟨h2, by simp⟩, ⟨hb, by simp⟩, ⟨hc, by simp⟩, ⟨he, by simp⟩]
  have h5 : ({{X, P, Q}, {X, P, Y}, {X, Q, b}, {X, Y, c}, {X, b, e}} :
      Finset (Finset (Fin 13))).card = 5 := by
    have sep : ∀ {f g : Finset (Fin 13)} (z : Fin 13), z ∈ f → z ∉ g → f ≠ g :=
      fun z h1 h2 e => h2 (e ▸ h1)
    have a1 : ({X, P, Q} : Finset (Fin 13)) ≠ {X, P, Y} := sep Q (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.2.2.symm, n1.2.1.symm, hQY⟩)
    have a2 : ({X, P, Q} : Finset (Fin 13)) ≠ {X, Q, b} := sep P (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.1.symm, n1.2.1, hbP.symm⟩)
    have a3 : ({X, P, Q} : Finset (Fin 13)) ≠ {X, Y, c} := sep P (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.1.symm, n2.2.1, hcP.symm⟩)
    have a4 : ({X, P, Q} : Finset (Fin 13)) ≠ {X, b, e} := sep Q (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.2.2.symm, n3.2.1, heQ.symm⟩)
    have a5 : ({X, P, Y} : Finset (Fin 13)) ≠ {X, Q, b} := sep P (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.1.symm, n1.2.1, hbP.symm⟩)
    have a6 : ({X, P, Y} : Finset (Fin 13)) ≠ {X, Y, c} := sep P (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.1.symm, n2.2.1, hcP.symm⟩)
    have a7 : ({X, b, e} : Finset (Fin 13)) ≠ {X, P, Y} := sep b (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n3.2.2.symm, hbP, hbY⟩)
    have a8 : ({X, Q, b} : Finset (Fin 13)) ≠ {X, Y, c} := sep Q (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.2.2.symm, hQY, hcQ.symm⟩)
    have a9 : ({X, Q, b} : Finset (Fin 13)) ≠ {X, b, e} := sep Q (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.2.2.symm, n3.2.1, heQ.symm⟩)
    have a10 : ({X, b, e} : Finset (Fin 13)) ≠ {X, Y, c} := sep b (by simp) (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨n3.2.2.symm, hbY, hbc⟩)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton, not_or]
    exacts [a10.symm, ⟨a8, a9⟩, ⟨a5, a6, a7.symm⟩, ⟨a1, a2, a3, a4⟩]
  omega

/-- The case in which `P X Y` is a face: "the filling [consists] of a single vertex. This would
close the sphere on five vertices." -/
theorem closes_five {T : SphereTri 13} {P Q X Y : Fin 13} (hx : T.Tri P Q X) (hy : T.Tri P Q Y)
    (hXY : X ≠ Y) (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) (hP : T.Tri X P Y) : False := by
  have x1 : T.Tri X P Q := hx.rot.rot
  have y1 : T.Tri Y P Q := hy.rot.rot
  have nP := nbs3 (v := P) (a := Q) (b := X) (c := Y) hx (by tri hP) (by tri hy)
  have nx := hx.ne; have ny := hy.ne
  by_cases hQ : T.Tri X Q Y
  · -- four vertices
    have nX := nbs3 (v := X) (a := P) (b := Q) (c := Y) x1 hQ (by tri hP)
    have nY := nbs3 (v := Y) (a := P) (b := Q) (c := X) y1 (by tri hQ) (by tri hP)
    have nQ := nbs3 (v := Q) (a := P) (b := X) (c := Y) (by tri hx) (by tri hQ) (by tri hy)
    have := closed_univ (T := T) {P, Q, X, Y} (p := P) (by simp) (by
      intro a b hab ha
      simp only [mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · have := nP b hab; tauto
      · have := nQ b hab; tauto
      · have := nX b hab; tauto
      · have := nY b hab; tauto)
    have h1 : (univ : Finset (Fin 13)) ⊆ {P, Q, X, Y} := fun v _ => this v
    have := (card_le_card h1).trans card_le_four
    simp at this
  · obtain ⟨b, hbP, b1, b2⟩ := one_inside x1 hP ny.2.1 hQ dX
    obtain ⟨c, hcP, c1, c2⟩ := one_inside (T := T) (X := Y) (Y := X) y1 (by tri hP) nx.2.1
      (fun h => hQ (by tri h)) dY
    -- the edge `X Y` lies on two faces only
    have hPY : T.Tri X Y P := by tri hP
    have ec : c = b := by
      have h : T.Tri X Y c := by tri c2
      rcases hPY.two b2 hbP.symm h with h | h
      exacts [absurd h hcP, h]
    subst ec
    have nb := b1.ne; have nb' := b2.ne
    have nX := nbs4 (v := X) (a := P) (b := Q) (c := c) (d := Y) x1 b1 (by tri b2) (by tri hP)
      hbP.symm ny.2.1
    have nY := nbs4 (v := Y) (a := P) (b := Q) (c := c) (d := X) y1 c1 (by tri b2) (by tri hP)
      hbP.symm nx.2.1
    have nQ := nbs4 (v := Q) (a := P) (b := X) (c := c) (d := Y) (by tri hx) (by tri b1) (by tri c1)
      (by tri hy) hbP.symm hXY
    have nc := nbs3 (v := c) (a := Q) (b := X) (c := Y) (by tri b1) (by tri b2) (by tri c1)
    have := closed_univ (T := T) {P, Q, X, Y, c} (p := P) (by simp) (by
      intro a b hab ha
      simp only [mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · have := nP b hab; tauto
      · have := nQ b hab; tauto
      · have := nX b hab; tauto
      · have := nY b hab; tauto
      · have := nc b hab; tauto)
    have h1 : (univ : Finset (Fin 13)) ⊆ {P, Q, X, Y, c} := fun v _ => this v
    have := (card_le_card h1).trans card_le_five
    simp at this

/-- "Otherwise the four vertices form a complete graph." -/
theorem complete_four {T : SphereTri 13} {P Q X Y : Fin 13} (hx : T.Tri P Q X) (hy : T.Tri P Q Y)
    (h : T.Adj X Y) : T.Adj P Q ∧ T.Adj P X ∧ T.Adj P Y ∧ T.Adj Q X ∧ T.Adj Q Y ∧ T.Adj X Y :=
  ⟨hx.adj, hx.swap.adj, hy.swap.adj, hx.rot.adj, hy.rot.adj, h⟩

/-- **"An edge with both opposites low can be flipped."** No condition on the ends of the edge. -/
theorem low_flip {T : SphereTri 13} {P Q X Y : Fin 13} (hx : T.Tri P Q X) (hy : T.Tri P Q Y)
    (hXY : X ≠ Y) (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) : T.CanFlip P Q X Y := by
  refine ⟨hx.ne.1, hXY, hx, hy, fun h => ?_⟩
  rcases one_filled hx hy dX h with h | h
  · exact closes_five hx hy hXY dX dY h
  · exact closes_five (P := Q) (Q := P) (by tri hx) (by tri hy) hXY dX dY h

/-! ### The graph (F1) with the short names -/

/-- The short names, in the order of the table `A₁ A₂ X C₁ C₂ B₁ B₂ B₃ B₄ D₁ D₂ E₁ E₂`. -/
inductive Nm | a | A | x | c | C | b | B | i | I | d | D | e | E
/-- the vertex with a given short name -/
def Nm.v : Nm → Fin 13
  | .a => 0 | .A => 1 | .x => 2 | .c => 3 | .C => 4 | .b => 5 | .B => 6 | .i => 7 | .I => 8
  | .d => 9 | .D => 10 | .e => 11 | .E => 12
/-- a face, written by juxtaposition -/
def fc (p q r : Nm) : Finset (Fin 13) := {p.v, q.v, r.v}

/-- **(F1)**, the twenty-two faces in the printed order. -/
theorem F1_faces : splitFaces =
    {fc .a .c .x, fc .a .b .c, fc .a .b .e, fc .B .a .e, fc .B .C .a, fc .C .a .x, fc .A .c .x, fc .A .C .x,
     fc .b .c .i, fc .b .d .e, fc .B .D .e, fc .B .C .I, fc .A .c .i, fc .b .d .i, fc .D .d .e, fc .B .D .I,
     fc .A .C .I, fc .A .E .i, fc .E .d .i, fc .D .E .d, fc .D .E .I, fc .A .E .I} := by decide +kernel

/-- "`a, A` are nonadjacent high vertices", the only ones, and `x` is the only low vertex. -/
theorem F1_degrees : degF splitFaces Nm.a.v = 6 ∧ degF splitFaces Nm.A.v = 6 ∧
    degF splitFaces Nm.x.v = 4 ∧ ¬ adjF splitFaces Nm.a.v Nm.A.v ∧
    ∀ v, v ≠ Nm.a.v → v ≠ Nm.A.v → v ≠ Nm.x.v → degF splitFaces v = 5 := by decide +kernel
/-- They are "opposite in the link of `x`", which is `a c A C`. -/
theorem F1_link : fc .x .a .c ∈ splitFaces ∧ fc .x .c .A ∈ splitFaces ∧ fc .x .A .C ∈ splitFaces ∧
    fc .x .C .a ∈ splitFaces := by decide +kernel

/-- `(aA)(bi)(BI)(eE)`, in the order `a A x c C b B i I d D e E` -/
def symF1 : Fin 13 → Fin 13 := ![Nm.A.v, Nm.a.v, Nm.x.v, Nm.c.v, Nm.C.v, Nm.i.v, Nm.I.v, Nm.b.v,
  Nm.B.v, Nm.d.v, Nm.D.v, Nm.E.v, Nm.e.v]
/-- `(cC)(bB)(iI)(dD)` -/
def symF1' : Fin 13 → Fin 13 := ![Nm.a.v, Nm.A.v, Nm.x.v, Nm.C.v, Nm.c.v, Nm.B.v, Nm.b.v, Nm.I.v,
  Nm.i.v, Nm.D.v, Nm.d.v, Nm.e.v, Nm.E.v]
theorem symF1_eq : ∀ v, symF1 v = (Equiv.swap Nm.a.v Nm.A.v * Equiv.swap Nm.b.v Nm.i.v *
  Equiv.swap Nm.B.v Nm.I.v * Equiv.swap Nm.e.v Nm.E.v : Equiv.Perm (Fin 13)) v := by decide +kernel
theorem symF1'_eq : ∀ v, symF1' v = (Equiv.swap Nm.c.v Nm.C.v * Equiv.swap Nm.b.v Nm.B.v *
  Equiv.swap Nm.i.v Nm.I.v * Equiv.swap Nm.d.v Nm.D.v : Equiv.Perm (Fin 13)) v := by decide +kernel
/-- "Two symmetries are `(aA)(bi)(BI)(eE)` and `(cC)(bB)(iI)(dD)`." -/
theorem F1_symm : splitFaces.image (·.image symF1) = splitFaces := by decide +kernel
theorem F1_symm' : splitFaces.image (·.image symF1') = splitFaces := by decide +kernel

/-- "Every ordinary vertex adjacent to the low vertex is adjacent to both highs." -/
theorem F1_sees : ∀ v, degF splitFaces v = 5 → adjF splitFaces v Nm.x.v →
    adjF splitFaces v Nm.a.v ∧ adjF splitFaces v Nm.A.v := by decide +kernel
/-- "The only ordinary vertices adjacent to neither high are `d, D`." -/
theorem F1_neither : ∀ v, (degF splitFaces v = 5 ∧ ¬ adjF splitFaces v Nm.a.v ∧
    ¬ adjF splitFaces v Nm.A.v) ↔ (v = Nm.d.v ∨ v = Nm.D.v) := by decide +kernel

/-! ### Excess three -/

/-- "Either a degree-three vertex is inserted in a triangle of a twelve-vertex triangulation of
degree five throughout": without its vertex `0` and with the face `1 2 3`, the insertion has twenty
faces, five at each of the other twelve vertices. -/
theorem insertion_base :
    let L := insertionFaces.filter (0 ∉ ·) ∪ {{1, 2, 3}}
    L.card = 20 ∧ degF L 0 = 0 ∧ (∀ v, v ≠ 0 → degF L v = 5) ∧
    insertionFaces = (L \ {{1, 2, 3}}) ∪ {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by decide +kernel
/-- "At `H = 3`, if there are two degrees four, they are nonadjacent, independently of any
restriction on the highs." -/
theorem fours_nonadj {T : SphereTri 13} (h3 : T.excess = 3) {u v : Fin 13} (hu : T.deg u = 4)
    (hv : T.deg v = 4) (huv : u ≠ v) : ¬ T.Adj u v := by
  have hd : ∑ w, (5 - T.deg w) = 2 := by have := T.excess_add; omega
  have hs : ∑ w ∈ ({u, v} : Finset (Fin 13)), (5 - T.deg w) = 2 := by
    rw [sum_pair huv, hu, hv]
  have hz := sum_sdiff (f := fun w => 5 - T.deg w) (subset_univ ({u, v} : Finset (Fin 13)))
  have h0 : ∀ w, w ≠ u → w ≠ v → 5 ≤ T.deg w := fun w h1 h2 => by
    have h4 : ∑ w ∈ univ \ ({u, v} : Finset (Fin 13)), (5 - T.deg w) = 0 := by omega
    have := sum_eq_zero_iff.1 h4 w (by simp [h1, h2])
    omega
  have hF : T.FewLow := by
    refine ⟨fun w => ?_, ?_⟩
    · by_cases h1 : w = u
      · rw [h1, hu]
      · by_cases h2 : w = v
        · rw [h2, hv]
        · have := h0 w h1 h2; omega
    · refine (card_le_card (t := {u, v}) fun w hw => ?_).trans card_le_two
      have hw := (mem_filter.1 hw).2
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      have := h0 w h.1 h.2; omega
  exact noAdjFour' (.inr rfl) T hF u v hu hv
/-- "In the insertion case all three neighbors of the inserted vertex are high." -/
theorem insertion_high : ∀ a, adjF insertionFaces 0 a ↔ (a = 1 ∨ a = 2 ∨ a = 3) ∧
    degF insertionFaces a = 6 := by decide +kernel
/-- "Or there are two degrees four", which are not adjacent, and no degree three. -/
def TwoFours (L : Finset (Finset (Fin 13))) : Prop :=
  (univ.filter fun v => degF L v = 4).card = 2 ∧ (∀ v, degF L v ≠ 3) ∧
    ∀ u, degF L u = 4 → ∀ v, degF L v = 4 → ¬ adjF L u v
instance (L : Finset (Finset (Fin 13))) : Decidable (TwoFours L) := by unfold TwoFours; infer_instance
theorem fours_fan : TwoFours ringFanFaces := by decide +kernel
theorem fours_ears1 : TwoFours ringEars1Faces := by decide +kernel
theorem fours_ears2 : TwoFours ringEars2Faces := by decide +kernel

/-! ### A high edge with two low opposites -/

/-- "Flip such an edge. The excess falls to three. At most one of `P, Q` stays high, so the
independent-set restriction persists." -/
theorem high_flip {T : SphereTri 13} (h5 : T.excess = 5) (hI : T.NoIndepThree)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {P Q X Y : Fin 13} (hX : T.Tri P Q X)
    (hY : T.Tri P Q Y) (hXY : X ≠ Y) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (dX : T.deg X ≤ 4)
    (dY : T.deg Y ≤ 4) : ∃ F : T.CanFlip P Q X Y, F.flip.excess = 3 ∧
      ¬ (6 ≤ F.flip.deg P ∧ 6 ≤ F.flip.deg Q) ∧ F.flip.NoIndepThree := by
  have F := low_flip hX hY hXY dX dY
  have hs := deg_le_seven hI
  have E := F.excess_low dX dY
  rw [ite_eq_left hP, ite_eq_left hQ] at E
  have h : ¬ (T.deg P = 7 ∧ T.deg Q = 7) := fun h => F.pq (h7 P Q h.1 h.2)
  have := hs P; have := hs Q
  refine ⟨F, by omega, ?_, F.noIndep hI dX dY (by omega)⟩
  have := F.deg_P; have := F.deg_Q
  omega

/-- "The pair `X, Y` causes exactly one defect": the defects of the set of all non-low vertices are
`PQ` and nothing else. -/
theorem exactly_one {T : SphereTri 13} {P Q X Y : Fin 13} (F : T.CanFlip P Q X Y)
    {σ : Equiv.Perm (Fin 13)} (hσ : F.flip.faces = insertionFaces.image (·.image σ))
    (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q)
    (hno : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      T.deg c = 3 → 5 ≤ T.deg d) (a b : Fin 13) :
    Defect T (nonlow T) a b ↔ (a = P ∧ b = Q) ∨ (a = Q ∧ b = P) := by
  refine ⟨supportedBut_iff.1 (insertion_defect F hσ dX dY hP hQ hno).1 a b, ?_⟩
  have op : ∀ c, T.Tri P Q c → c ∉ nonlow T := by
    intro c hc
    have fx : T.Tri P Q X := F.fx
    rcases fx.two F.fy F.xy hc with rfl | rfl <;> simp [nonlow] <;> omega
  have hd : T.Adj P Q := (show T.Tri P Q X from F.fx).adj
  have mP : P ∈ nonlow T := by simp [nonlow]; omega
  have mQ : Q ∈ nonlow T := by simp [nonlow]; omega
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨mP, mQ, hd, op⟩
  · exact ⟨mQ, mP, hd.symm4A, fun c hc => op c (by tri hc)⟩

/-! ### The rings: "Reproducing the table" -/

/-- The six cycle edges `01, 12, …, 50` of the ring around `A`. -/
def cyc : List (Fin 13 × Fin 13) := [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)]
/-- "Join `A` to the cycle", and put the third vertices `t` across the six edges. -/
def joinA (t : List (Fin 13)) : List (Finset (Fin 13)) :=
  cyc.map (fun e => {0, e.1, e.2}) ++ (cyc.zip t).map fun e => {e.1.1, e.1.2, e.2}
/-- "Fill the intervening triangles to the cycle `uvwxyz`, passing through `u` between `z` and `v` at
`0`": at the vertices `1, …, 5` the triangle on two successive different third vertices, and at `0`
the triangles `0zu`, `0uv`. -/
def fillA (t : List (Fin 13)) : List (Finset (Fin 13)) :=
  (([2, 3, 4, 5, 6] : List (Fin 13)).zip (t.zip t.tail)).filterMap (fun e =>
    if e.2.1 = e.2.2 then none else some {e.1, e.2.1, e.2.2}) ++ [{1, 12, 7}, {1, 7, 8}]
/-- The inside of the cycle `uvwxyz`: the triangles whose sides are cycle edges or diagonals. -/
def insideA (g : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  (powersetCard 3 {7, 8, 9, 10, 11, 12}).filter fun f => powersetCard 2 f ⊆
    {{7, 8}, {8, 9}, {9, 10}, {10, 11}, {11, 12}, {12, 7}} ∪ g
/-- the whole drawing -/
def ringA (t : List (Fin 13)) (g : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  (joinA t ++ fillA t).toFinset ∪ insideA g

/-- `F`: third vertices `v,v,w,x,y,z`, diagonals `uw, ux, uy`. -/
theorem draw_fan : ringA [8, 8, 9, 10, 11, 12] {{7, 9}, {7, 10}, {7, 11}} = ringFanFaces := by
  decide +kernel
/-- `O₁`: third vertices `v,v,w,x,y,z`, diagonals `uw, xz, ux`. -/
theorem draw_ears1 : ringA [8, 8, 9, 10, 11, 12] {{7, 9}, {10, 12}, {7, 10}} = ringEars1Faces := by
  decide +kernel
/-- `O₂`: third vertices `v,w,w,x,y,z`, diagonals `vx, yu, ux`. -/
theorem draw_ears2 : ringA [8, 9, 9, 10, 11, 12] {{8, 10}, {11, 7}, {7, 10}} = ringEars2Faces := by
  decide +kernel

/-- "Reject a seven not adjacent to another high or three independent highs." -/
def Rejected (L : Finset (Finset (Fin 13))) : Prop :=
  (∃ s, degF L s = 7 ∧ ∃ t, t ≠ s ∧ 6 ≤ degF L t ∧ ¬ adjF L s t) ∨
  ∃ a, 6 ≤ degF L a ∧ ∃ b, 6 ≤ degF L b ∧ a < b ∧ ¬ adjF L a b ∧
    ∃ c, 6 ≤ degF L c ∧ b < c ∧ ¬ adjF L a c ∧ ¬ adjF L b c
set_option synthInstance.maxHeartbeats 400000 in
instance (L : Finset (Finset (Fin 13))) : Decidable (Rejected L) := by
  unfold Rejected; infer_instance

/-- `xy` is a retained edge with opposites `p, q`: "edges joining vertices of degree at most five,
both opposites of degree at least five". -/
def Retained (L : Finset (Finset (Fin 13))) (x y p q : Fin 13) : Prop :=
  x < y ∧ degF L x ≤ 5 ∧ degF L y ≤ 5 ∧ p < q ∧ {x, y, p} ∈ L ∧ {x, y, q} ∈ L ∧
    5 ≤ degF L p ∧ 5 ≤ degF L q
instance (L : Finset (Finset (Fin 13))) (x y p q) : Decidable (Retained L x y p q) := by
  unfold Retained; infer_instance

/-- The candidates: retained and not rejected after undoing the flip. The list is complete and
contains nothing else. -/
def Candidates (L : Finset (Finset (Fin 13))) (l : List (Fin 13 × Fin 13)) : Prop :=
  ∀ x y, (x, y) ∈ l ↔ ∃ p q, Retained L x y p q ∧ ¬ Rejected (flipL L x y p q)
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
instance (L l) : Decidable (Candidates L l) := by unfold Candidates; infer_instance

/-- "The candidates before symmetry are `1v, 2w, 3w, 3x, 4x, 4y, 5z` in `F`". -/
theorem cand_fan : Candidates ringFanFaces
    [(2, 8), (3, 9), (4, 9), (4, 10), (5, 10), (5, 11), (6, 12)] := by decide +kernel
/-- "`5y` in `O₁`". -/
theorem cand_ears1 : Candidates ringEars1Faces [(6, 11)] := by decide +kernel
/-- "and `2w, yz` in `O₂`". -/
theorem cand_ears2 : Candidates ringEars2Faces [(3, 9), (11, 12)] := by decide +kernel

/-- `(A u)(1 z)(2 y)(3 x)(4 w)(5 v)` as a product of transpositions is `symF`, a symmetry of `F`
(`symF_faces`); it pairs `1v, 2w, 3w` with `5z, 4y, 4x`, and `3x` with itself. -/
theorem symF_eq : (∀ v, symF v = (Equiv.swap 0 7 * Equiv.swap 2 12 * Equiv.swap 3 11 *
    Equiv.swap 4 10 * Equiv.swap 5 9 * Equiv.swap 6 8 : Equiv.Perm (Fin 13)) v) ∧
    ({2, 8} : Finset (Fin 13)).image symF = {6, 12} ∧ ({3, 9} : Finset (Fin 13)).image symF = {5, 11} ∧
    ({4, 9} : Finset (Fin 13)).image symF = {5, 10} ∧ ({4, 10} : Finset (Fin 13)).image symF = {4, 10} := by
  decide +kernel
/-- `(A 0)(1 5)(2 z)(3 u)(4 v)(w y)` is `symO`, a symmetry of `O₂` (`symO_faces`); it takes `2w` to
`yz`. -/
theorem symO_eq : (∀ v, symO v = (Equiv.swap 0 1 * Equiv.swap 2 6 * Equiv.swap 3 12 *
    Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 9 11 : Equiv.Perm (Fin 13)) v) ∧
    ({3, 9} : Finset (Fin 13)).image symO = {11, 12} := by decide +kernel

/-- "In the third row every edge of the indicated set lies in one of `A45, A50, 45y, 4xy, 0uv, uxy`":
these are faces inside `S = A045uvxy` after `3w` is replaced by `2x`. -/
def sixTri : Finset (Finset (Fin 13)) :=
  {{0, 5, 6}, {0, 6, 1}, {5, 6, 11}, {5, 10, 11}, {1, 7, 8}, {7, 10, 11}}
theorem third_row_mem : sixTri ⊆ flipL ringFanFaces 4 9 3 10 := by decide +kernel
theorem third_row_sub : ∀ f ∈ sixTri, ∀ v ∈ f, v = 0 ∨ v = 1 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
    v = 10 ∨ v = 11 := by
  intro f hf
  simp only [sixTri, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem third_row : ∀ a ∈ ({0, 1, 5, 6, 7, 8, 10, 11} : Finset (Fin 13)),
    ∀ b ∈ ({0, 1, 5, 6, 7, 8, 10, 11} : Finset (Fin 13)), adjF (flipL ringFanFaces 4 9 3 10) a b →
    ∃ f ∈ sixTri, a ∈ f ∧ b ∈ f := by decide +kernel

/-- "Each listed set has `Z > 4Y₆ + 5Y₅`", the strict bound: in whole numbers ... -/
def BigZ (L : Finset (Finset (Fin 13))) (S : Finset (Fin 13)) : Prop :=
  5 * S.card + 4 ≤ ∑ v ∈ S, degF L v ∧ 46 * S.card + 28 ≤ 9 * ∑ v ∈ S, degF L v
instance (L S) : Decidable (BigZ L S) := by unfold BigZ; infer_instance
theorem listed_big : BigZ (flipL ringFanFaces 2 8 1 3) {0, 1, 3, 4, 6, 7, 8} ∧
    BigZ (flipL ringFanFaces 3 9 4 8) {0, 1, 6, 7, 8} ∧
    BigZ (flipL ringFanFaces 4 9 3 10) {0, 1, 5, 6, 7, 8, 10, 11} ∧
    BigZ (flipL ringFanFaces 4 10 5 9) {0, 1, 6, 7, 8, 9} ∧
    BigZ (flipL ringEars1Faces 6 11 5 12) {0, 1, 4, 5, 6, 7, 10, 12} ∧
    BigZ (flipL ringEars2Faces 3 9 2 4) {0, 1, 2, 10} := by decide +kernel
/-- ... and in any copy of the drawing. -/
theorem listed_Z {T : SphereTri 13} {L : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}
    (h : T.faces = L.image (·.image σ)) {S : Finset (Fin 13)} (hS : BigZ L S) :
    4 * Y 6 + 5 * Y 5 < Zsum T (S.image σ) := by
  have e1 : (S.image σ).card = S.card := card_image_of_injective _ σ.injective
  have e2 : ∑ v ∈ S.image σ, T.deg v = ∑ v ∈ S, degF L v := by
    rw [sum_image fun a _ b _ e => σ.injective e]
    exact sum_congr rfl fun v _ => deg_iso h v
  exact Zsum_gt (by rw [e1, e2]; exact hS.1) (by rw [e1, e2]; exact hS.2)

end Ch4A
end KeplerHand
