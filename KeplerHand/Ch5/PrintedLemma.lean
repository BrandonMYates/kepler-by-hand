module

public import KeplerHand.Ch5
public import KeplerHand.Tri.Delete

/-! **Lemma 5.1** (`lem:rings`, "The ring for three units of excess") in the words of the text.
"For `H = 3` on thirteen vertices, subject to the preceding exclusions, one of the following descriptions
holds." The preceding exclusion that is used is `T.NoIndepThree`: no independent set of vertices has
total excess three or more. In particular no degree is eight or more.

* First item: `InsertedInConstantFive`.
* Second item: `RingDescription`, one field for each clause. "Vertices" are elements of `Fin 13`; cycles of
  length six are indexed by `Fin 6`, whose addition is modulo six.

`lemma_rings_printed` is proved from `excessThreeRings` (Ch5.lean), which is the ring argument of the text.
There the graph is one of four explicit ones; the clauses are read off their face lists. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace Ch5Lemma

/-! ### First item -/

/-- `T` arises from the twelve-vertex triangulation `T'` by inserting the vertex `t` in the triangle `a b c`:
that triangle is replaced by the three triangles from `t` to its sides. The vertices of `T'` keep their
order as the vertices of `T` other than `t` (`Fin.succAbove`). -/
def InsertedIn (T' : SphereTri 12) (T : SphereTri 13) (t : Fin 13) (a b c : Fin 12) : Prop :=
  {a, b, c} ∈ T'.faces ∧
  T.faces = (T'.faces.erase {a, b, c}).image (·.image t.succAbove) ∪
    {{t, t.succAbove a, t.succAbove b}, {t, t.succAbove b, t.succAbove c}, {t, t.succAbove c, t.succAbove a}}

/-- "There is a degree-three vertex inserted in a triangle of a twelve-vertex triangulation of constant
degree five." -/
def InsertedInConstantFive (T : SphereTri 13) : Prop :=
  ∃ (T' : SphereTri 12) (t : Fin 13) (a b c : Fin 12),
    T.deg t = 3 ∧ (∀ v, T'.deg v = 5) ∧ InsertedIn T' T t a b c

/-! ### Second item -/

/-- `r 0, …, r 5` is the six-cycle link of `A`: its vertices are the neighbors of `A`, and `A` forms a
triangle with every two consecutive ones. -/
structure IsSixLink (T : SphereTri 13) (A : Fin 13) (r : Fin 6 → Fin 13) : Prop where
  distinct : Function.Injective r
  neighbors : ∀ v, T.Adj A v ↔ ∃ i, r i = v
  triangles : ∀ i, {A, r i, r (i + 1)} ∈ T.faces

/-- the triangles with all corners on the cycle `s` -/
def inside (T : SphereTri 13) (s : Fin 6 → Fin 13) : Finset (Finset (Fin 13)) :=
  T.faces.filter (· ⊆ univ.image s)

/-- `s 0, …, s 5` bounds a triangulated hexagon: four triangles with all corners on the cycle, one of them
on each side `s i, s (i+1)`; any other pair of corners is a diagonal, on two of the triangles, or is not
used. -/
structure IsTriangulatedHexagon (T : SphereTri 13) (s : Fin 6 → Fin 13) : Prop where
  distinct : Function.Injective s
  four : (inside T s).card = 4
  sides : ∀ i, ((inside T s).filter ({s i, s (i + 1)} ⊆ ·)).card = 1
  diagonals : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
    ((inside T s).filter ({s i, s j} ⊆ ·)).card = 0 ∨ ((inside T s).filter ({s i, s j} ⊆ ·)).card = 2

/-- the corner `s i` is an ear: one triangle cuts it off -/
def IsEar (T : SphereTri 13) (s : Fin 6 → Fin 13) (i : Fin 6) : Prop :=
  {s (i - 1), s i, s (i + 1)} ∈ T.faces

/-- The second item of the lemma. `r` is the link `R` of `A`, read from `B = r 0`, with `X = r x`; `t i` is
the exterior third vertex on the edge `r i, r (i+1)` of `R`; `s` is the hexagon `S`, read from `I = s 0`. -/
structure RingDescription (T : SphereTri 13) (A B X Y M I : Fin 13) (x : Fin 6) (r t s : Fin 6 → Fin 13) :
    Prop where
  /-- "There are two vertices `X, Y` of degree four." -/
  X_ne_Y : X ≠ Y
  fours : ∀ v, T.deg v = 4 ↔ v = X ∨ v = Y
  /-- "A vertex `A` of degree six …" -/
  degA : T.deg A = 6
  /-- "… has in its six-cycle link `R` …" -/
  link : IsSixLink T A r
  /-- "… exactly one high neighbor `B` (degree six) …" -/
  r_B : r 0 = B
  degB : T.deg B = 6
  oneHigh : ∀ i, 6 ≤ T.deg (r i) ↔ r i = B
  /-- "… and one neighbor `X` of degree four." -/
  r_X : r x = X
  oneFour : ∀ i, T.deg (r i) = 4 ↔ r i = X
  /-- "The remaining six vertices …" -/
  remaining : ∀ v, (∃ i, s i = v) ↔ v ≠ A ∧ ∀ i, r i ≠ v
  /-- "… form a triangulated hexagon `S` on the other side of `R`." The triangles inside `S` have no corner at
  `A` or on `R`. -/
  hexagon : IsTriangulatedHexagon T s
  /-- "Reading the outside faces on consecutive edges of `R`": the face on `r i, r (i+1)` that is not at `A` -/
  outside : ∀ i, {r i, r (i + 1), t i} ∈ T.faces ∧ t i ≠ A
  /-- "there is a merger `M` of the two exterior third vertices at `X`": they are the same vertex -/
  merger : t (x - 1) = M ∧ t x = M
  /-- "and a single intervening vertex `I` in the fan at `B`": between the two exterior third vertices at `B`
  the triangles at `B` are `t 5, I` and `I, t 0`, and `I` is not itself a third vertex -/
  fanB : {B, t 5, I} ∈ T.faces ∧ {B, I, t 0} ∈ T.faces ∧ t 5 ≠ t 0 ∧ ∀ i, t i ≠ I
  /-- the "four ordinary third vertices": those on the edges of `R` not at `X` are different from each other
  and from `M` -/
  ordinary : ∀ i j, i ≠ j → i ≠ x - 1 → i ≠ x → t i ≠ t j
  /-- "These and the four ordinary third vertices are the vertices of `S` in that cyclic order of
  construction": `S` is `I, t 0, …, t (x-1) = M = t x, …, t 5`. -/
  s_I : s 0 = I
  order : ∀ i, t i = s (i + if i < x then 1 else 0)
  /-- "The two ears of the hexagon are `M` and `Y`." -/
  M_ne_Y : M ≠ Y
  M_ear : ∃ i, s i = M
  Y_ear : ∃ i, s i = Y
  ears : ∀ i, IsEar T s i ↔ s i = M ∨ s i = Y

/-! ### Proof -/

theorem ins_deg0 : degF insertionFaces 0 = 3 := by decide +kernel
theorem ins_deg : ∀ i : Fin 13, i ≠ 0 →
    degF insertionFaces i = 5 + if i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0 := by decide +kernel
theorem ins_at0 : ∀ g ∈ insertionFaces, 0 ∈ g → g = {0, 1, 2} ∨ g = {0, 2, 3} ∨ g = {0, 3, 1} := by
  have e : insertionFaces.filter (0 ∈ ·) = {{0, 1, 2}, {0, 2, 3}, {0, 3, 1}} := by decide +kernel
  intro g hg h0
  have := e ▸ mem_filter.2 ⟨hg, h0⟩
  simpa only [mem_insert, mem_singleton] using this
theorem ins_mem : ({0, 1, 2} : Finset (Fin 13)) ∈ insertionFaces ∧ {0, 2, 3} ∈ insertionFaces ∧
    {0, 3, 1} ∈ insertionFaces ∧ {1, 2, 3} ∉ insertionFaces := by decide +kernel

theorem insertion_item {T : SphereTri 13} (h : T.IsoTo insertionFaces) : InsertedInConstantFive T := by
  obtain ⟨σ, h⟩ := h
  have F : ∀ i j k : Fin 13, ({σ i, σ j, σ k} : Finset (Fin 13)) ∈ T.faces ↔ {i, j, k} ∈ insertionFaces := by
    intro i j k
    rw [← SphereTri.face_iff h]; simp [image_insert]
  have d0 : T.deg (σ 0) = 3 := by rw [SphereTri.deg_iso h]; exact ins_deg0
  have hno : ({σ 1, σ 2, σ 3} : Finset (Fin 13)) ∉ T.faces := by rw [F]; exact ins_mem.2.2.2
  obtain ⟨T', hf, hdeg, -⟩ := T.exists_delete (t := σ 0) (a := σ 1) (b := σ 2) (c := σ 3) d0
    ((F _ _ _).2 ins_mem.1) ((F _ _ _).2 ins_mem.2.1) ((F _ _ _).2 ins_mem.2.2.1) hno
  have ex : ∀ i, i ≠ 0 → ∃ a, (σ 0).succAbove a = σ i := fun i hi =>
    Fin.exists_succAbove_eq fun e => hi (σ.injective e)
  obtain ⟨a, ha⟩ := ex 1 (by decide)
  obtain ⟨b, hb⟩ := ex 2 (by decide)
  obtain ⟨c, hc⟩ := ex 3 (by decide)
  have inj := image_injective (Fin.succAbove_right_injective (p := σ 0))
  have im : ∀ x y z : Fin 12, ({x, y, z} : Finset (Fin 12)).image (σ 0).succAbove =
      {(σ 0).succAbove x, (σ 0).succAbove y, (σ 0).succAbove z} := by intro x y z; simp [image_insert]
  have mem : ∀ g : Finset (Fin 12), g.card = 3 → (g ∈ T'.faces ↔
      g.image (σ 0).succAbove ∈ T.faces ∨ g.image (σ 0).succAbove = {σ 1, σ 2, σ 3}) := by
    intro g hg
    obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 hg
    rw [im]; exact hf x y z
  have habc : ({a, b, c} : Finset (Fin 12)).image (σ 0).succAbove = {σ 1, σ 2, σ 3} := by rw [im, ha, hb, hc]
  have three : ({a, b, c} : Finset (Fin 12)) ∈ T'.faces := by
    rw [hf, ha, hb, hc]; exact .inr rfl
  refine ⟨T', σ 0, a, b, c, d0, fun v => ?_, three, ?_⟩
  · have e := hdeg v
    obtain ⟨i, hi⟩ := σ.surjective ((σ 0).succAbove v)
    have i0 : i ≠ 0 := by rintro rfl; exact Fin.succAbove_ne _ _ hi.symm
    rw [← hi, SphereTri.deg_iso h] at e
    simp only [σ.injective.eq_iff] at e
    rw [ins_deg i i0] at e; omega
  · ext f
    simp only [mem_union, mem_image, mem_erase, mem_insert, mem_singleton, ha, hb, hc]
    constructor
    · intro hfT
      by_cases h0 : σ 0 ∈ f
      · right
        obtain ⟨g, hg, rfl⟩ := mem_image.1 (h ▸ hfT)
        have g0 : 0 ∈ g := (mem_image_perm σ g 0).1 h0
        rcases ins_at0 g hg g0 with rfl | rfl | rfl <;> simp [image_insert]
      · left
        have hcard := T.card_face f hfT
        have e : (univ.filter fun x => (σ 0).succAbove x ∈ f).image (σ 0).succAbove = f := by
          ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := σ 0) (by rintro rfl; exact h0 hy)
            exact ⟨x, hy, rfl⟩
        refine ⟨_, ⟨fun e' => hno ?_, (mem _ ?_).2 (.inl (e.symm ▸ hfT))⟩, e⟩
        · rw [← habc, ← e', e]; exact hfT
        · rw [← hcard, ← e, card_image_of_injective _ Fin.succAbove_right_injective, e]
    · rintro (⟨g, ⟨hne, hg⟩, rfl⟩ | rfl | rfl | rfl)
      · rcases (mem g (T'.card_face g hg)).1 hg with h' | h'
        · exact h'
        · exact absurd (inj (h'.trans habc.symm)) hne
      · exact (F _ _ _).2 ins_mem.1
      · exact (F _ _ _).2 ins_mem.2.1
      · exact (F _ _ _).2 ins_mem.2.2.1

/-- the labels of the ring graphs (Contracts/Ch5.lean): `A = 0`, `R_i = i + 1`, `S_i = i + 7` -/
def rL (i : Fin 6) : Fin 13 := ⟨i.1 + 1, by omega⟩
def sL (i : Fin 6) : Fin 13 := ⟨i.1 + 7, by omega⟩
def tL (x i : Fin 6) : Fin 13 := sL (i + if i < x then 1 else 0)
def insL (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) := L.filter (· ⊆ univ.image sL)

/-- the clauses of `RingDescription` for a face list, with `X = R_x`, `Y = S_y`: degrees and link -/
def ReadsA (L : Finset (Finset (Fin 13))) (x y : Fin 6) : Prop :=
  (∀ v, degF L v = 4 ↔ v = rL x ∨ v = sL y) ∧ degF L 0 = 6 ∧ (∀ v, adjF L 0 v ↔ ∃ i, rL i = v) ∧
    (∀ i, {0, rL i, rL (i + 1)} ∈ L) ∧ degF L (rL 0) = 6 ∧ (∀ i, 6 ≤ degF L (rL i) ↔ rL i = rL 0) ∧
    (∀ i, degF L (rL i) = 4 ↔ rL i = rL x)
/-- the hexagon -/
def ReadsB (L : Finset (Finset (Fin 13))) : Prop :=
  (insL L).card = 4 ∧ (∀ i, ((insL L).filter ({sL i, sL (i + 1)} ⊆ ·)).card = 1) ∧
    (∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → ((insL L).filter ({sL i, sL j} ⊆ ·)).card = 0 ∨
      ((insL L).filter ({sL i, sL j} ⊆ ·)).card = 2)
/-- the outside faces and the ears -/
def ReadsC (L : Finset (Finset (Fin 13))) (x y : Fin 6) : Prop :=
  (∀ i, {rL i, rL (i + 1), tL x i} ∈ L) ∧ (tL x (x - 1) = sL x ∧ tL x x = sL x) ∧
  ({rL 0, tL x 5, sL 0} ∈ L ∧ {rL 0, sL 0, tL x 0} ∈ L ∧ tL x 5 ≠ tL x 0 ∧ ∀ i, tL x i ≠ sL 0) ∧
  (∀ i j, i ≠ j → i ≠ x - 1 → i ≠ x → tL x i ≠ tL x j) ∧ sL x ≠ sL y ∧
  ∀ i, {sL (i - 1), sL i, sL (i + 1)} ∈ L ↔ sL i = sL x ∨ sL i = sL y
def Reads (L : Finset (Finset (Fin 13))) (x y : Fin 6) : Prop := ReadsA L x y ∧ ReadsB L ∧ ReadsC L x y

theorem reads_fan : Reads ringFanFaces 1 5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ReadsA; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsB; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsC; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem reads_ears1 : Reads ringEars1Faces 1 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ReadsA; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsB; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsC; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem reads_ears2 : Reads ringEars2Faces 2 5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ReadsA; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsB; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · unfold ReadsC; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ring_item {T : SphereTri 13} {L : Finset (Finset (Fin 13))} {x y : Fin 6} (h : T.IsoTo L)
    (hL : Reads L x y) : ∃ A B X Y M I x r t s, RingDescription T A B X Y M I x r t s := by
  obtain ⟨σ, h⟩ := h
  have F : ∀ i j k : Fin 13, ({σ i, σ j, σ k} : Finset (Fin 13)) ∈ T.faces ↔ {i, j, k} ∈ L := by
    intro i j k
    rw [← SphereTri.face_iff h]; simp [image_insert]
  have D := SphereTri.deg_iso h
  have E : ∀ {a b}, σ a = σ b ↔ a = b := σ.injective.eq_iff
  have rs : ∀ i j, rL i ≠ sL j := by decide
  have ri : Function.Injective rL := by decide
  have si : Function.Injective sL := by decide
  have r0 : ∀ i, rL i ≠ 0 := by decide
  have s0 : ∀ i, sL i ≠ 0 := by decide
  have rem : ∀ v : Fin 13, (∃ i, sL i = v) ↔ v ≠ 0 ∧ ∀ i, rL i ≠ v := by decide
  -- the triangles inside the hexagon
  have ins : inside T (fun i => σ (sL i)) = (insL L).image (·.image σ) := by
    have e : (univ.image fun i => σ (sL i)) = (univ.image sL).image σ := by rw [image_image]; rfl
    ext f
    simp only [inside, insL, mem_filter, mem_image (s := filter _ _), h, e]
    constructor
    · rintro ⟨hf, hs⟩
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
      exact ⟨g, ⟨hg, (image_subset_image_iff σ.injective).1 hs⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hs⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hg, image_subset_image hs⟩
  have cnt : ∀ a b : Fin 13, ((inside T fun i => σ (sL i)).filter ({σ a, σ b} ⊆ ·)).card =
      ((insL L).filter ({a, b} ⊆ ·)).card := by
    intro a b
    rw [ins, filter_image, card_image_of_injective _ (image_injective σ.injective)]
    congr 1; ext g; simp [insert_subset_iff]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3⟩, c1, c2, c3, c4, c5, c6⟩ := hL
  refine ⟨σ 0, σ (rL 0), σ (rL x), σ (sL y), σ (sL x), σ (sL 0), x, fun i => σ (rL i), fun i => σ (tL x i),
    fun i => σ (sL i), ?_⟩
  exact {
    X_ne_Y := fun e => rs _ _ (E.1 e)
    fours := fun v => by obtain ⟨v, rfl⟩ := σ.surjective v; rw [D, E, E]; exact a1 v
    degA := by rw [D]; exact a2
    link := ⟨σ.injective.comp ri, fun v => by
      obtain ⟨v, rfl⟩ := σ.surjective v
      rw [SphereTri.adj_iso h, a3]; simp only [E], fun i => (F _ _ _).2 (a4 i)⟩
    r_B := rfl
    degB := by rw [D]; exact a5
    oneHigh := fun i => by rw [D, E]; exact a6 i
    r_X := rfl
    oneFour := fun i => by rw [D, E]; exact a7 i
    remaining := fun v => by
      obtain ⟨v, rfl⟩ := σ.surjective v
      simp only [E, ne_eq]; exact rem v
    hexagon := ⟨σ.injective.comp si, by
      rw [ins, card_image_of_injective _ (image_injective σ.injective)]; exact b1,
      fun i => by rw [cnt]; exact b2 i, fun i j h1 h2 h3 => by rw [cnt]; exact b3 i j h1 h2 h3⟩
    outside := fun i => ⟨(F _ _ _).2 (c1 i), fun e => s0 _ (E.1 e)⟩
    merger := ⟨congrArg σ c2.1, congrArg σ c2.2⟩
    fanB := ⟨(F _ _ _).2 c3.1, (F _ _ _).2 c3.2.1, fun e => c3.2.2.1 (E.1 e), fun i e => c3.2.2.2 i (E.1 e)⟩
    ordinary := fun i j h1 h2 h3 e => c4 i j h1 h2 h3 (E.1 e)
    s_I := rfl
    order := fun _ => rfl
    M_ne_Y := fun e => c5 (E.1 e)
    M_ear := ⟨x, rfl⟩
    Y_ear := ⟨y, rfl⟩
    ears := fun i => by unfold IsEar; rw [F, E, E]; exact c6 i }

/-- **Lemma 5.1.** For `H = 3` on thirteen vertices, subject to the preceding exclusions, one of the two
descriptions holds. -/
theorem lemma_rings_printed (T : SphereTri 13) (hH : T.excess = 3) (hI : T.NoIndepThree) :
    InsertedInConstantFive T ∨
      ∃ A B X Y M I x r t s, RingDescription T A B X Y M I x r t s := by
  rcases excessThreeRings T hH hI with h | h | h | h
  · exact .inl (insertion_item h)
  · exact .inr (ring_item h reads_fan)
  · exact .inr (ring_item h reads_ears1)
  · exact .inr (ring_item h reads_ears2)

end Ch5Lemma
end KeplerHand
