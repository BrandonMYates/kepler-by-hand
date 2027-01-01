module

public import KeplerHand.Ch4A.Moves
public import KeplerHand.Ch4A.OneDefect
public import KeplerHand.Contracts.Ch5

/-! Chapter 4, "A high edge with two low opposites" and "The ring cases" (`High13.tex`), as printed.
Such an edge `PQ` is flipped to the edge joining its low opposites `X, Y`, if possible with a low
vertex of degree three. Chapter 5 leaves the insertion or one of the three rings. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri Ch4A Ch4B
namespace Ch4A

/-! ### The insertion case: exactly one defect -/

/-- In the insertion only the inserted vertex is low, and there is no vertex of degree four. -/
theorem ins_low : ∀ v, degF insertionFaces v ≤ 4 → v = 0 := by decide +kernel
theorem ins_three : degF insertionFaces 0 = 3 := by decide +kernel
/-- "In the insertion case all three neighbors of the inserted vertex are high." -/
theorem ins_high : ∀ a b, {0, a, b} ∈ insertionFaces → 6 ≤ degF insertionFaces a := by decide +kernel
/-- Two adjacent vertices of degree five have "only [their] two facial common neighbors". -/
theorem ins_common : ∀ x, degF insertionFaces x = 5 → ∀ y, degF insertionFaces y = 5 →
    adjF insertionFaces x y → ∀ a, adjF insertionFaces a x → adjF insertionFaces a y →
    {x, y, a} ∈ insertionFaces := by decide +kernel

theorem ins_common' {T : SphereTri 13} {σ : Equiv.Perm (Fin 13)}
    (hσ : T.faces = insertionFaces.image (·.image σ)) {x y a : Fin 13} (dx : T.deg x = 5)
    (dy : T.deg y = 5) (h : T.Adj x y) (h1 : T.Adj a x) (h2 : T.Adj a y) : T.Tri x y a := by
  obtain ⟨x, rfl⟩ := σ.surjective x
  obtain ⟨y, rfl⟩ := σ.surjective y
  obtain ⟨a, rfl⟩ := σ.surjective a
  rw [deg_iso hσ] at dx dy
  exact (tri_iso hσ).2 (ins_common x dx y dy ((adj_iso hσ _ _).1 h) a ((adj_iso hσ _ _).1 h1)
    ((adj_iso hσ _ _).1 h2))

/-- If undoing a flip in the insertion gives `T`, and no high edge of `T` has two low opposites one
of which has degree three, then the set of all non-low vertices has the single defect `P Q`. -/
theorem insertion_defect {T : SphereTri 13} {P Q X Y : Fin 13} (F : T.CanFlip P Q X Y)
    {σ : Equiv.Perm (Fin 13)} (hσ : F.flip.faces = insertionFaces.image (·.image σ))
    (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q)
    (hno : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      T.deg c = 3 → 5 ≤ T.deg d) :
    SupportedBut T (univ.filter fun v => 5 ≤ T.deg v) P Q ∧
      (univ.filter fun v => 5 ≤ T.deg v).card = 10 := by
  have pq := F.pq; have xy := F.xy; have px := F.px; have py := F.py; have qx := F.qx
  have qy := F.qy
  have eP := F.deg_P; have eQ := F.deg_Q; have eX := F.deg_X; have eY := F.deg_Y
  have tX := T.three_le_deg X; have tY := T.three_le_deg Y
  -- `T₀` is the inserted vertex, the only low vertex after the flip
  have low : ∀ v, F.flip.deg v ≤ 4 → v = σ 0 := fun v hv => by
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [ins_low v (by rwa [deg_iso hσ] at hv)]
  have d0 : F.flip.deg (σ 0) = 3 := by rw [deg_iso hσ, ins_three]
  -- "`X, Y` must both have been fours"
  have nX : X ≠ σ 0 := fun e => by rw [← e] at d0; omega
  have nY : Y ≠ σ 0 := fun e => by rw [← e] at d0; omega
  have fX : F.flip.deg X = 5 := by by_contra h; exact nX (low X (by omega))
  have fY : F.flip.deg Y = 5 := by by_contra h; exact nY (low Y (by omega))
  have nP : P ≠ σ 0 := fun e => by rw [← e] at d0; omega
  have nQ : Q ≠ σ 0 := fun e => by rw [← e] at d0; omega
  -- "the third low `T` still has degree three"
  have e0 : T.deg (σ 0) = 3 := by
    rw [← F.deg_other nP.symm nQ.symm nX.symm nY.symm]; exact d0
  have lows : ∀ v, T.deg v ≤ 4 → v = X ∨ v = Y ∨ v = σ 0 := fun v hv => by
    by_cases h1 : v = X
    · exact .inl h1
    by_cases h2 : v = Y
    · exact .inr (.inl h2)
    refine .inr (.inr (low v ?_))
    by_cases h3 : v = P
    · subst h3; omega
    by_cases h4 : v = Q
    · subst h4; omega
    rw [F.deg_other h3 h4 h1 h2]; exact hv
  -- "Its neighbors are all high"
  have nb : ∀ a b, T.Tri (σ 0) a b → 5 ≤ T.deg a → 6 ≤ T.deg a := fun a b h ha => by
    have h' : F.flip.Tri (σ 0) a b :=
      (F.linkO nP.symm nQ.symm nX.symm nY.symm (by simp)).2 h
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    have := ins_high a b ((tri_iso hσ).1 h')
    rw [← deg_iso hσ] at this
    by_cases h3 : σ a = P
    · rw [h3]; omega
    by_cases h4 : σ a = Q
    · rw [h4]; omega
    rwa [F.deg_other h3 h4 (fun e => by rw [e] at ha; omega) (fun e => by rw [e] at ha; omega)]
      at this
  -- "before undoing the flip their edge had only its two facial common neighbors"
  have com : ∀ a, 5 ≤ T.deg a → T.Adj a X → T.Adj a Y → a = P ∨ a = Q := fun a ha h1 h2 => by
    have g1 : F.flip.Adj a X := F.adj_flip.2 (.inl ⟨h1, by rintro (⟨-, h⟩ | ⟨-, h⟩); exacts [qx h.symm, px h.symm]⟩)
    have g2 : F.flip.Adj a Y := F.adj_flip.2 (.inl ⟨h2, by rintro (⟨-, h⟩ | ⟨-, h⟩); exacts [qy h.symm, py h.symm]⟩)
    have g3 : F.flip.Adj X Y := F.adj_flip.2 (.inr (.inl ⟨rfl, rfl⟩))
    have n1 : F.flip.Tri X Y P := F.new1
    have n2 : F.flip.Tri X Y Q := F.new2
    refine n1.two n2 pq ?_
    exact ins_common' hσ fX fY g3 g1 g2
  have hcard : (univ.filter fun v => 5 ≤ T.deg v).card = 10 := by
    have h1 : (univ.filter fun v => ¬ 5 ≤ T.deg v) = {X, Y, σ 0} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun h => lows v (by omega), ?_⟩
      rintro (rfl | rfl | rfl) <;> omega
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 13))) (fun v => 5 ≤ T.deg v)
    rw [h1, card_insert_of_notMem (by simp [xy, nX]), card_pair nY, card_univ, Fintype.card_fin] at h2
    omega
  refine ⟨?_, hcard⟩
  intro a ha b hb hab
  have ha := (mem_filter.1 ha).2
  have hb := (mem_filter.1 hb).2
  obtain ⟨c, hc⟩ := hab.tri
  obtain ⟨d, hdc, hd, -⟩ := hc.other
  have use : ∀ c, T.Tri a b c → 5 ≤ T.deg c → ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧
      f ⊆ univ.filter fun v => 5 ≤ T.deg v := fun c hc h => by
    refine ⟨{a, b, c}, hc, by simp, by simp, fun u hu => ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simpa
  by_cases h1 : 5 ≤ T.deg c
  · exact .inr (use c hc h1)
  by_cases h2 : 5 ≤ T.deg d
  · exact .inr (use d hd h2)
  left
  -- "`T` cannot participate in any defect"
  have no0 : ∀ c d, T.Tri a b c → T.Tri a b d → c ≠ d → T.deg d ≤ 4 → c ≠ σ 0 := by
    rintro c d hc hd hcd h rfl
    have := hno a b _ d hc hd hcd (nb a b hc.rot.rot ha) (nb b a hc.rot.rot.swap hb) e0
    omega
  have hc0 := no0 c d hc hd hdc.symm (by omega)
  have hd0 := no0 d c hd hc hdc (by omega)
  have ab : a ≠ b := hab.1
  have fin : ∀ c d, T.Tri a b c → T.Tri a b d → c = X → d = Y →
      (a = P ∧ b = Q) ∨ (a = Q ∧ b = P) := by
    rintro _ _ hc hd rfl rfl
    have k1 := com a ha hc.rot.rot.adj.symm4A hd.rot.rot.adj.symm4A
    have k2 := com b hb hc.rot.adj hd.rot.adj
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    exacts [absurd rfl ab, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl ab]
  rcases lows c (by omega) with rc | rc | rc
  · rcases lows d (by omega) with rd | rd | rd
    exacts [absurd (rd.trans rc.symm) hdc, fin c d hc hd rc rd, absurd rd hd0]
  · rcases lows d (by omega) with rd | rd | rd
    exacts [fin d c hd hc rd rc, absurd (rd.trans rc.symm) hdc, absurd rd hd0]
  · exact absurd rc hc0

/-- At excess five, with three low vertices, the sum over all non-low vertices is `5Y₆ + 5Y₅`. -/
theorem nonlow_sum {T : SphereTri 13} (h5 : T.excess = 5)
    (hc : (univ.filter fun v => 5 ≤ T.deg v).card = 10) :
    Zsum T (univ.filter fun v => 5 ≤ T.deg v) = 5 * Y 6 + 5 * Y 5 := by
  have e2 : ∑ v ∈ univ.filter (fun v => 5 ≤ T.deg v), T.deg v = 55 := by
    have e1 : T.excess = ∑ v ∈ univ.filter (fun v => 5 ≤ T.deg v), (T.deg v - 5) := by
      unfold SphereTri.excess
      refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
      simp only [mem_filter, mem_univ, true_and] at hv; omega
    rw [sum_congr rfl fun v hv => show T.deg v = (T.deg v - 5) + 5 by
      have := (mem_filter.1 hv).2; omega, sum_add_distrib, ← e1, h5, sum_const, hc]; rfl
  have e3 : (∑ v ∈ univ.filter (fun v => 5 ≤ T.deg v), (T.deg v : ℝ)) = 55 := by exact_mod_cast e2
  unfold Zsum Y
  rw [sum_sub_distrib, ← sum_mul, e3, sum_const, hc]
  push_cast; ring

/-! ### The ring cases -/

/-- "Retain edges joining vertices of degree at most five, both opposites of degree at least five.
Undo the flip and reject a seven missing another high or three independent highs. The candidates
are" the pairs `X Y` of the list, each with its defect-free set `S`, for which `Z > 4Y₆ + 5Y₅`. -/
def RingTable (L : Finset (Finset (Fin 13))) (rows : List (Fin 13 × Fin 13 × Finset (Fin 13))) :
    Prop :=
  ∀ x, degF L x ≤ 5 → ∀ y, x < y → degF L y ≤ 5 → ∀ p, {x, y, p} ∈ L → 5 ≤ degF L p →
  ∀ q, {x, y, q} ∈ L → p ≠ q → 5 ≤ degF L q → Viol' (flipL L x y p q) ∨
    ∃ r ∈ rows, r.1 = x ∧ r.2.1 = y ∧ GoodL (flipL L x y p q) r.2.2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
instance (L : Finset (Finset (Fin 13))) (rows) : Decidable (RingTable L rows) := by
  unfold RingTable; infer_instance

/-- The symmetry `(A u)(1 z)(2 y)(3 x)(4 w)(5 v)` of `F`. -/
def symF : Fin 13 → Fin 13 := ![7, 1, 12, 11, 10, 9, 8, 0, 6, 5, 4, 3, 2]
/-- The symmetry `(A 0)(1 5)(2 z)(3 u)(4 v)(w y)` of `O₂`. -/
def symO : Fin 13 → Fin 13 := ![1, 0, 6, 12, 7, 8, 2, 4, 5, 11, 10, 9, 3]
theorem symF_faces : ringFanFaces.image (·.image symF) = ringFanFaces := by decide +kernel
theorem symO_faces : ringEars2Faces.image (·.image symO) = ringEars2Faces := by decide +kernel

/-- The rows of `F`: `1v`, `2w`, `3w`, `3x` with `S = A0235uv, A05uv, A045uvxy, A05uvw`, and the
images `5z`, `4y`, `4x` of the first three. (`0,…,5` are the labels `1,…,6`, `u,…,z` are `7,…,12`.) -/
theorem table_fan : RingTable ringFanFaces
    [(2, 8, {0, 1, 3, 4, 6, 7, 8}), (3, 9, {0, 1, 6, 7, 8}), (4, 9, {0, 1, 5, 6, 7, 8, 10, 11}),
     (4, 10, {0, 1, 6, 7, 8, 9}),
     (6, 12, ({0, 1, 3, 4, 6, 7, 8} : Finset (Fin 13)).image symF),
     (5, 11, ({0, 1, 6, 7, 8} : Finset (Fin 13)).image symF),
     (5, 10, ({0, 1, 5, 6, 7, 8, 10, 11} : Finset (Fin 13)).image symF)] := by decide +kernel
/-- The row of `O₁`: `5y` with `S = A0345uxz`. -/
theorem table_ears1 : RingTable ringEars1Faces
    [(6, 11, {0, 1, 4, 5, 6, 7, 10, 12})] := by decide +kernel
/-- The row of `O₂`: `2w` with `S = A01x`, and its image `yz`. -/
theorem table_ears2 : RingTable ringEars2Faces
    [(3, 9, {0, 1, 2, 10}), (11, 12, ({0, 1, 2, 10} : Finset (Fin 13)).image symO)] := by
  decide +kernel

/-- A set read off a face list is supported and has a large sum. -/
theorem goodL_of_iso {T : SphereTri 13} {L : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}
    (h : T.faces = L.image (·.image σ)) {S : Finset (Fin 13)} (hS : GoodL L S) :
    IsSupported T (S.image σ) ∧ T.GoodSum (S.image σ) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have key : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjF L a b → ∃ c ∈ S, {a, b, c} ∈ L := by
    intro a ha b hb hab hadj
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact h3 a ha b hb hl hadj
    · obtain ⟨-, f, hf, h4, h5⟩ := hadj
      obtain ⟨c, hc, hc'⟩ := h3 b hb a ha hl ⟨hab.symm, f, hf, h5, h4⟩
      exact ⟨c, hc, by rwa [insert_comm]⟩
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    obtain ⟨c, hc, hf⟩ := key a ha' b hb' (fun e => hab.1 (by rw [e])) ((adj_iso h _ _).1 hab)
    refine ⟨({a, b, c} : Finset (Fin 13)).image σ, (face_iff h _).2 hf, by simp, by simp, ?_⟩
    refine image_subset_image fun u hu => ?_
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · have e1 : (S.image σ).card = S.card := card_image_of_injective _ σ.injective
    have e2 : ∑ v ∈ S.image σ, T.deg v = ∑ v ∈ S, degF L v := by
      rw [sum_image fun a _ b _ e => σ.injective e]
      exact sum_congr rfl fun v _ => deg_iso h v
    unfold SphereTri.GoodSum
    rw [e1, e2]
    exact ⟨h1, .inl h2⟩

/-- Undoing the flip in a ring. -/
theorem ring_use {T : SphereTri 13} (hI : T.NoIndepThree)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {L : Finset (Finset (Fin 13))}
    {rows} (hL : RingTable L rows) {σ : Equiv.Perm (Fin 13)} {P Q X Y : Fin 13}
    (F : T.CanFlip P Q X Y) (hσ : F.flip.faces = L.image (·.image σ)) (hP : 6 ≤ T.deg P)
    (hQ : 6 ≤ T.deg Q) (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4) :
    ∃ S, IsSupported T S ∧ T.GoodSum S := by
  wlog hl : σ.symm X < σ.symm Y generalizing X Y
  · refine this F.symm' ?_ hY hX (lt_of_le_of_ne (not_lt.1 hl) fun e => F.xy (σ.symm.injective e.symm))
    rw [← hσ, CanFlip.flip_faces, CanFlip.flip_faces]
    exact CanFlip.flip_symm'
  obtain ⟨p, rfl⟩ := σ.surjective P
  obtain ⟨q, rfl⟩ := σ.surjective Q
  obtain ⟨x, rfl⟩ := σ.surjective X
  obtain ⟨y, rfl⟩ := σ.surjective Y
  simp only [Equiv.symm_apply_apply] at hl
  have d1 := F.deg_P; have d2 := F.deg_Q; have d3 := F.deg_X; have d4 := F.deg_Y
  rw [deg_iso hσ] at d1 d2 d3 d4
  have g := faces_back F hσ
  rcases hL x (by omega) y hl (by omega) p ((tri_iso hσ).1 F.new1) (by omega) q
    ((tri_iso hσ).1 F.new2) (fun e => F.pq (by rw [e])) (by omega) with h | ⟨r, -, -, -, h⟩
  · exact absurd h (not_viol' hI h7 g)
  · exact ⟨_, goodL_of_iso g h⟩

/-! ### A high edge with two low opposites -/

/-- the flip of `P Q` at excess five -/
theorem high_edge_flip (hR : ExcessThreeRings) {T : SphereTri 13} (h5 : T.excess = 5)
    (hI : T.NoIndepThree) (hs : ∀ v, T.deg v ≤ 7)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {P Q X Y : Fin 13}
    (hX : T.Tri P Q X) (hY : T.Tri P Q Y) (hXY : X ≠ Y) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q)
    (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) : (∃ S, IsSupported T S ∧ T.GoodSum S) ∨
      ∃ F : T.CanFlip P Q X Y, F.flip.IsoTo insertionFaces := by
  have F : T.CanFlip P Q X Y := canFlip_of_low hX hY hXY (by omega) (by omega) dX
  have E := F.excess_low dX dY
  rw [ite_eq_left hP, ite_eq_left hQ] at E
  have I := F.noIndep hI dX dY (by
    by_contra hc
    push Not at hc
    have := hs P
    have := hs Q
    exact F.pq (h7 P Q (by omega) (by omega)))
  rcases hR F.flip (by omega) I with h | ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩
  · exact .inr ⟨F, h⟩
  · exact .inl (ring_use hI h7 table_fan F h hP hQ dX dY)
  · exact .inl (ring_use hI h7 table_ears1 F h hP hQ dX dY)
  · exact .inl (ring_use hI h7 table_ears2 F h hP hQ dX dY)

/-- "A high edge with two low opposites": there is a set with no defect and `Z > 4Y₆ + 5Y₅`, or a
set with one defect and `Z = 5Y₆ + 5Y₅`. -/
theorem highEdge_text (hR : ExcessThreeRings) {T : SphereTri 13} (h5 : T.excess = 5)
    (hI : T.NoIndepThree) (hs : ∀ v, T.deg v ≤ 7)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {P Q X Y : Fin 13}
    (hX : T.Tri P Q X) (hY : T.Tri P Q Y) (hXY : X ≠ Y) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q)
    (dX : T.deg X ≤ 4) (dY : T.deg Y ≤ 4) : (∃ S, IsSupported T S ∧ T.GoodSum S) ∨
      ∃ S a b, SupportedBut T S a b ∧ 5 * KeplerHand.Y 6 + 5 * KeplerHand.Y 5 ≤ Zsum T S := by
  -- "If possible choose a flip involving a low of degree three."
  by_cases hno : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
      T.deg c = 3 → 5 ≤ T.deg d
  · rcases high_edge_flip hR h5 hI hs h7 hX hY hXY hP hQ dX dY with h | ⟨F, σ, hσ⟩
    · exact .inl h
    · obtain ⟨h1, h2⟩ := insertion_defect F hσ dX dY hP hQ hno
      exact .inr ⟨_, P, Q, h1, (nonlow_sum h5 h2).ge⟩
  · push Not at hno
    obtain ⟨a, b, c, d, hc, hd, hcd, ha, hb, dc, dd⟩ := hno
    rcases high_edge_flip hR h5 hI hs h7 hc hd hcd ha hb (by omega) (by omega) with h | ⟨F, σ, hσ⟩
    · exact .inl h
    · -- an insertion has no degree four
      exfalso
      have e := F.deg_X
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [deg_iso hσ] at e
      have := ins_low c (by omega)
      subst this
      have := ins_three
      omega

end Ch4A
end KeplerHand
