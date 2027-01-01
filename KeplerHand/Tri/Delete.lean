module

public import KeplerHand.Tri.Flip

/-! Deleting a vertex of degree three and closing the triangle around it (part Ch4B).
Faces are written `{a, b, c} ∈ T.faces`, which is `T.Tri a b c` of `Ch4A/Link.lean` by definition.
That file is not imported: it and `Tri/Build.lean` both declare `SphereTri.link_closed`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
namespace Delete
variable {n : ℕ} {T : SphereTri (n + 1)} {t a b c : Fin (n + 1)}

/-- the faces after deletion, on the vertices other than `t` -/
def faces' (T : SphereTri (n + 1)) (t a b c : Fin (n + 1)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun f => f.image t.succAbove ∈ T.faces ∨ f.image t.succAbove = {a, b, c}

abbrev Tr {m : ℕ} (T : SphereTri m) (a b c : Fin m) : Prop := ({a, b, c} : Finset (Fin m)) ∈ T.faces

theorem ne3 {m : ℕ} {v a b c d : Fin m} (h : a ≠ v) (h1 : a ≠ c) (h2 : a ≠ d) :
    ({v, a, b} : Finset (Fin m)) ≠ {v, c, d} := fun e => by
  have : a ∈ ({v, c, d} : Finset (Fin m)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
theorem ne3' {m : ℕ} {v a b c d : Fin m} (h : b ≠ v) (h1 : b ≠ c) (h2 : b ≠ d) :
    ({v, a, b} : Finset (Fin m)) ≠ {v, c, d} := by
  rw [Finset.pair_comm a b]; exact ne3 h h1 h2

/-- a closed set of link vertices is everything -/
theorem closedAt {m : ℕ} (T : SphereTri m) {v : Fin m} {C : Set (Fin m)}
    (hC : ∀ a b, a ≠ v → b ≠ v → ({v, a, b} : Finset (Fin m)) ∈ T.faces → a ∈ C → b ∈ C) {a b : Fin m}
    (ha : a ≠ v) (hb : b ≠ v) (ha' : ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f) (hb' : ∃ f ∈ T.faces, v ∈ f ∧ b ∈ f)
    (hac : a ∈ C) : b ∈ C := by
  obtain ⟨w⟩ := (T.link_conn v).preconnected ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  have key : ∀ x y : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f},
      ((SimpleGraph.fromRel (fun a b : Fin m =>
        ({v, a, b} : Finset (Fin m)) ∈ T.faces ∧ a ≠ v ∧ b ≠ v)).induce
        {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}).Walk x y → x.1 ∈ C → y.1 ∈ C := by
    intro x y w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rename_i x y z _
      intro hx
      apply ih
      simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Function.Embedding.subtype_apply] at h
      refine hC x.1 y.1 x.2.1 y.2.1 ?_ hx
      rcases h.2 with h | h
      · exact h.1
      · rw [Finset.pair_comm]; exact h.1
  exact key _ _ w hac

structure Data (T : SphereTri (n + 1)) (t a b c : Fin (n + 1)) : Prop where
  deg : T.deg t = 3
  ab : Tr T t a b
  bc : Tr T t b c
  ca : Tr T t c a
  no : ¬ Tr T a b c

variable (h : Data T t a b c)
include h

theorem Data.ne : t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have := T.ne_of_face h.ab; have := T.ne_of_face h.bc; have := T.ne_of_face h.ca
  grind

theorem Data.at_t : T.faces.filter (t ∈ ·) = {{t, a, b}, {t, b, c}, {t, c, a}} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ne
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [Finset.mem_filter.2 ⟨h.ab, by simp⟩, Finset.mem_filter.2 ⟨h.bc, by simp⟩,
      Finset.mem_filter.2 ⟨h.ca, by simp⟩]
  · have := h.deg
    unfold SphereTri.deg at this
    rw [this, Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩]
    · exact ne3 h1.symm h4 h6
    · exact ne3' h2.symm h5 h4.symm
    · exact ne3 h2.symm h5 h4.symm

omit h in
theorem inj : Function.Injective (fun f : Finset (Fin n) => f.image t.succAbove) :=
  Finset.image_injective Fin.succAbove_right_injective

omit h in
theorem not_mem (f : Finset (Fin n)) : t ∉ f.image t.succAbove := by
  simp [Fin.succAbove_ne]

omit h in
theorem exists_pre {f : Finset (Fin (n + 1))} (hf : t ∉ f) : ∃ g : Finset (Fin n), g.image t.succAbove = f := by
  refine ⟨Finset.univ.filter fun x => t.succAbove x ∈ f, ?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hz
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (x := z) (y := t) (by rintro rfl; exact hf hz)
    exact ⟨x, hz, rfl⟩

theorem Data.image_faces : (faces' T t a b c).image (·.image t.succAbove) =
    insert {a, b, c} (T.faces.filter (t ∉ ·)) := by
  ext f
  simp only [faces', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨g, hg | hg, rfl⟩
    · exact .inr ⟨hg, not_mem g⟩
    · exact .inl hg
  · intro hf
    have : t ∉ f := by
      rcases hf with rfl | hf
      · have := h.ne; simp; tauto
      · exact hf.2
    obtain ⟨g, rfl⟩ := exists_pre this
    exact ⟨g, by tauto, rfl⟩

/-- counting faces before and after -/
theorem Data.count (p : Finset (Fin (n + 1)) → Prop) [DecidablePred p] :
    ((faces' T t a b c).filter fun f => p (f.image t.succAbove)).card +
      ((if p {t, a, b} then 1 else 0) + ((if p {t, b, c} then 1 else 0) + if p {t, c, a} then 1 else 0)) =
    (T.faces.filter p).card + if p {a, b, c} then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ne
  have e1 : ((faces' T t a b c).filter fun f => p (f.image t.succAbove)).card =
      ((insert {a, b, c} (T.faces.filter (t ∉ ·))).filter p).card := by
    rw [← h.image_faces, Finset.filter_image, Finset.card_image_of_injective _ inj]
  have hn : ({a, b, c} : Finset (Fin (n + 1))) ∉ T.faces.filter (t ∉ ·) := fun hh =>
    h.no (Finset.mem_filter.1 hh).1
  have e2 : ((T.faces.filter (t ∈ ·)).filter p).card =
      (if p {t, a, b} then 1 else 0) + ((if p {t, b, c} then 1 else 0) + if p {t, c, a} then 1 else 0) := by
    rw [h.at_t, Finset.card_filter, Finset.sum_insert, Finset.sum_pair]
    · exact ne3 h2.symm h5 h4.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne3 h1.symm h4 h6, ne3' h2.symm h5 h4.symm⟩
  have e3 := Finset.card_filter_add_card_filter_not (s := T.faces.filter p) (t ∈ ·)
  rw [Finset.filter_comm, Finset.filter_comm (p := p) (q := fun f => ¬ t ∈ f)] at e3
  rw [e1, ← e2, ← e3, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (fun hh => hn (Finset.mem_filter.1 hh).1)]; omega
  · omega

omit h in
theorem mem' {f : Finset (Fin n)} : f ∈ faces' T t a b c ↔
    f.image t.succAbove ∈ T.faces ∨ f.image t.succAbove = {a, b, c} := by simp [faces']

omit h in
theorem im3 (x y z : Fin n) : ({x, y, z} : Finset (Fin n)).image t.succAbove =
    {t.succAbove x, t.succAbove y, t.succAbove z} := by
  simp [Finset.image_insert]

theorem Data.card_face {f : Finset (Fin n)} (hf : f ∈ faces' T t a b c) : f.card = 3 := by
  rw [← Finset.card_image_of_injective f (Fin.succAbove_right_injective (p := t))]
  obtain ⟨-, -, -, h4, h5, h6⟩ := h.ne
  rcases mem'.1 hf with h | h
  · exact T.card_face _ h
  · rw [h]; exact Finset.card_eq_three.2 ⟨_, _, _, h4, h6, h5, rfl⟩

/-- two vertices of the closed triangle lie on a face with `t` -/
theorem Data.in_abc {u w : Fin (n + 1)} (hu : u = a ∨ u = b ∨ u = c) (hw : w = a ∨ w = b ∨ w = c) :
    ∃ f ∈ T.faces, u ∈ f ∧ w ∈ f := by
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  exacts [⟨_, h.ab, by simp, by simp⟩, ⟨_, h.ab, by simp, by simp⟩, ⟨_, h.ca, by simp, by simp⟩,
    ⟨_, h.ab, by simp, by simp⟩, ⟨_, h.bc, by simp, by simp⟩, ⟨_, h.bc, by simp, by simp⟩,
    ⟨_, h.ca, by simp, by simp⟩, ⟨_, h.bc, by simp, by simp⟩, ⟨_, h.ca, by simp, by simp⟩]

/-- a face with `t` has its other vertices among `a b c` -/
theorem Data.with_t {f : Finset (Fin (n + 1))} (hf : f ∈ T.faces) (ht : t ∈ f) {u : Fin (n + 1)}
    (hu : u ∈ f) (hut : u ≠ t) : u = a ∨ u = b ∨ u = c := by
  have : f ∈ T.faces.filter (t ∈ ·) := Finset.mem_filter.2 ⟨hf, ht⟩
  rw [h.at_t] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;> tauto

/-- two vertices are on a common face after the deletion exactly when they were before -/
theorem Data.common {x y : Fin n} : (∃ f ∈ faces' T t a b c, x ∈ f ∧ y ∈ f) ↔
    ∃ f ∈ T.faces, t.succAbove x ∈ f ∧ t.succAbove y ∈ f := by
  have mi : ∀ (z : Fin n) (f : Finset (Fin n)), t.succAbove z ∈ f.image t.succAbove ↔ z ∈ f :=
    fun z f => Fin.succAbove_right_injective.mem_finset_image
  constructor
  · rintro ⟨f, hf, hx, hy⟩
    rcases mem'.1 hf with h' | h'
    · exact ⟨_, h', (mi _ _).2 hx, (mi _ _).2 hy⟩
    · have hx := (mi _ _).2 hx
      have hy := (mi _ _).2 hy
      rw [h'] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      exact h.in_abc hx hy
  · rintro ⟨f, hf, hx, hy⟩
    by_cases ht : t ∈ f
    · have hx := h.with_t hf ht hx (Fin.succAbove_ne _ _)
      have hy := h.with_t hf ht hy (Fin.succAbove_ne _ _)
      obtain ⟨g, hg⟩ := exists_pre (t := t) (f := {a, b, c}) (by have := h.ne; simp; tauto)
      refine ⟨g, mem'.2 (.inr hg), ?_, ?_⟩ <;> rw [← mi, hg] <;> simpa
    · obtain ⟨g, rfl⟩ := exists_pre ht
      exact ⟨g, mem'.2 (.inl hf), (mi _ _).1 hx, (mi _ _).1 hy⟩

theorem Data.edge_two {f : Finset (Fin n)} (hf : f ∈ faces' T t a b c) {e : Finset (Fin n)} (he : e ⊆ f)
    (hc : e.card = 2) : ((faces' T t a b c).filter (e ⊆ ·)).card = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
  have key := h.count (fun g => t.succAbove x ∈ g ∧ t.succAbove y ∈ g)
  simp only [Fin.succAbove_right_injective.mem_finset_image] at key
  obtain ⟨g, hg, h1, h2⟩ := (h.common (x := x) (y := y)).1 ⟨f, hf, he (by simp), he (by simp)⟩
  have hne : t.succAbove x ≠ t.succAbove y := fun e => hxy (Fin.succAbove_right_injective e)
  have hT := T.edge_two g hg {t.succAbove x, t.succAbove y}
    (by simp [Finset.insert_subset_iff, h1, h2]) (Finset.card_pair hne)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hT ⊢
  rw [hT] at key
  have hx := Fin.succAbove_ne t x
  have hy := Fin.succAbove_ne t y
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  generalize t.succAbove x = u at *
  generalize t.succAbove y = w at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at key
  generalize ((faces' T t a b c).filter fun g => x ∈ g ∧ y ∈ g).card = N at *
  clear hT h1 h2 hg he hf hc h
  have : ((if (u = t ∨ u = a ∨ u = b) ∧ (w = t ∨ w = a ∨ w = b) then 1 else 0) +
      ((if (u = t ∨ u = b ∨ u = c) ∧ (w = t ∨ w = b ∨ w = c) then 1 else 0) +
        if (u = t ∨ u = c ∨ u = a) ∧ (w = t ∨ w = c ∨ w = a) then 1 else 0)) =
      if (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c) then 1 else 0 := by
    grind
  omega

omit h in
theorem face_iff (x y z : Fin n) : ({x, y, z} : Finset (Fin n)) ∈ faces' T t a b c ↔
    Tr T (t.succAbove x) (t.succAbove y) (t.succAbove z) ∨
      ({t.succAbove x, t.succAbove y, t.succAbove z} : Finset (Fin (n + 1))) = {a, b, c} := by
  rw [mem', im3]

theorem Data.link (x : Fin n) (C : Set (Fin n))
    (hC : ∀ y z, y ≠ x → z ≠ x → ({x, y, z} : Finset (Fin n)) ∈ faces' T t a b c → y ∈ C → z ∈ C)
    (y z : Fin n) (hy : y ≠ x) (hz : z ≠ x) (hy' : ∃ f ∈ faces' T t a b c, x ∈ f ∧ y ∈ f)
    (hz' : ∃ f ∈ faces' T t a b c, x ∈ f ∧ z ∈ f) (hyC : y ∈ C) : z ∈ C := by
  have inj' := Fin.succAbove_right_injective (p := t)
  have key : ∀ p q, p ≠ t.succAbove x → q ≠ t.succAbove x →
      ({t.succAbove x, p, q} : Finset (Fin (n + 1))) ∈ T.faces →
      ((∃ u ∈ C, u ≠ x ∧ p = t.succAbove u) ∨ (p = t ∧ ∃ u ∈ C, u ≠ x ∧ (t.succAbove u = a ∨ t.succAbove u = b ∨ t.succAbove u = c))) →
      ((∃ u ∈ C, u ≠ x ∧ q = t.succAbove u) ∨ (q = t ∧ ∃ u ∈ C, u ≠ x ∧ (t.succAbove u = a ∨ t.succAbove u = b ∨ t.succAbove u = c))) := by
    intro p q hp hq hf hpC
    by_cases hqt : q = t
    · subst hqt
      refine .inr ⟨rfl, ?_⟩
      rcases hpC with ⟨u, hu, hux, rfl⟩ | ⟨-, h'⟩
      · exact ⟨u, hu, hux, h.with_t hf (by simp) (by simp) (Fin.succAbove_ne _ _)⟩
      · exact h'
    obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq (x := q) (y := t) hqt
    have hwx : w ≠ x := fun e => hq (by rw [e])
    refine .inl ⟨w, ?_, hwx, rfl⟩
    rcases hpC with ⟨u, hu, hux, rfl⟩ | ⟨rfl, u, hu, hux, hu3⟩
    · exact hC u w hux hwx ((face_iff x u w).2 (.inl hf)) hu
    · by_cases huw : u = w
      · exact huw ▸ hu
      refine hC u w hux hwx ((face_iff x u w).2 (.inr ?_)) hu
      have h1 := h.with_t hf (by simp) (u := p.succAbove x) (by simp) (Fin.succAbove_ne _ _)
      have h2 := h.with_t hf (by simp) (u := p.succAbove w) (by simp) (Fin.succAbove_ne _ _)
      have n1 : p.succAbove u ≠ p.succAbove x := fun e => hux (inj' e)
      have n2 : p.succAbove w ≠ p.succAbove x := fun e => hwx (inj' e)
      have n3 : p.succAbove u ≠ p.succAbove w := fun e => huw (inj' e)
      generalize p.succAbove x = X at *
      generalize p.succAbove u = V at *
      generalize p.succAbove w = W at *
      clear hC hf hy' hz' h
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_eq_three.2 ⟨X, V, W, n1.symm, n2.symm, n3, rfl⟩]; exact Finset.card_le_three
  have hv := closedAt T (v := t.succAbove x)
    (C := {p | (∃ u ∈ C, u ≠ x ∧ p = t.succAbove u) ∨ (p = t ∧ ∃ u ∈ C, u ≠ x ∧ (t.succAbove u = a ∨ t.succAbove u = b ∨ t.succAbove u = c))})
    key (a := t.succAbove y) (b := t.succAbove z) (fun e => hy (inj' e)) (fun e => hz (inj' e))
    (h.common.1 hy') (h.common.1 hz') (.inl ⟨y, hyC, hy, rfl⟩)
  rcases hv with ⟨u, hu, -, e⟩ | ⟨e, -⟩
  · exact inj' e ▸ hu
  · exact absurd e (Fin.succAbove_ne _ _)

theorem Data.conn (C : Set (Fin n))
    (hC : ∀ x y, (∃ f ∈ faces' T t a b c, x ∈ f ∧ y ∈ f) → x ∈ C → y ∈ C) (x y : Fin n) (hx : x ∈ C) :
    y ∈ C := by
  have inj' := Fin.succAbove_right_injective (p := t)
  have hv := T.closed_all
    (C := {p | (∃ u ∈ C, p = t.succAbove u) ∨ (p = t ∧ ∃ u ∈ C, (t.succAbove u = a ∨ t.succAbove u = b ∨ t.succAbove u = c))})
    ?_ (a := t.succAbove x) (b := t.succAbove y) (.inl ⟨x, hx, rfl⟩)
  · rcases hv with ⟨u, hu, e⟩ | ⟨e, -⟩
    · exact inj' e ▸ hu
    · exact absurd e (Fin.succAbove_ne _ _)
  · rintro p q ⟨f, hf, hp, hq⟩ hpC
    by_cases hqt : q = t
    · subst hqt
      refine .inr ⟨rfl, ?_⟩
      rcases hpC with ⟨u, hu, rfl⟩ | ⟨-, h'⟩
      · exact ⟨u, hu, h.with_t hf hq hp (Fin.succAbove_ne _ _)⟩
      · exact h'
    obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq (x := q) (y := t) hqt
    refine .inl ⟨w, ?_, rfl⟩
    rcases hpC with ⟨u, hu, rfl⟩ | ⟨rfl, u, hu, hu3⟩
    · exact hC u w (h.common.2 ⟨f, hf, hp, hq⟩) hu
    · exact hC u w (h.common.2 (h.in_abc hu3 (h.with_t hf hp hq (Fin.succAbove_ne _ _)))) hu

/-- The triangulation left after deleting `t`. -/
def tri (h : Data T t a b c) : SphereTri n where
  faces := faces' T t a b c
  card_face _ hf := h.card_face hf
  edge_two _ hf _ he hc := h.edge_two hf he hc
  link_conn x := by
    refine link_conn_of_closed (fun _ hf => h.card_face hf) ?_ (h.link x)
    obtain ⟨p, q, -, -, -, hf⟩ := T.exists_face (t.succAbove x)
    obtain ⟨f, hf, h1, -⟩ := (h.common (x := x) (y := x)).2 ⟨_, hf, by simp, by simp⟩
    exact ⟨f, hf, h1⟩
  conn := by
    obtain ⟨x, -⟩ := Fin.exists_succAbove_eq (x := a) (y := t) h.ne.1.symm
    exact conn_of_closed x.pos h.conn
  card_faces := by
    have := h.count (fun _ => True)
    simp only [Finset.filter_true, ite_true] at this
    have := T.card_faces
    omega

end Delete

open Delete in
/-- Deleting the vertex `t` of degree three, whose neighbors are `a b c`. -/
theorem exists_delete {n : ℕ} (T : SphereTri (n + 1)) {t a b c : Fin (n + 1)} (hd : T.deg t = 3)
    (hab : ({t, a, b} : Finset (Fin (n + 1))) ∈ T.faces) (hbc : ({t, b, c} : Finset (Fin (n + 1))) ∈ T.faces) (hca : ({t, c, a} : Finset (Fin (n + 1))) ∈ T.faces) (hno : ({a, b, c} : Finset (Fin (n + 1))) ∉ T.faces) :
    ∃ T' : SphereTri n,
      (∀ x y z, ({x, y, z} : Finset (Fin n)) ∈ T'.faces ↔ ({t.succAbove x, t.succAbove y, t.succAbove z} : Finset (Fin (n + 1))) ∈ T.faces ∨
        ({t.succAbove x, t.succAbove y, t.succAbove z} : Finset (Fin (n + 1))) = {a, b, c}) ∧
      (∀ x, T'.deg x + (if t.succAbove x = a ∨ t.succAbove x = b ∨ t.succAbove x = c then 1 else 0) =
        T.deg (t.succAbove x)) ∧
      (∀ x y, T'.Adj x y ↔ T.Adj (t.succAbove x) (t.succAbove y)) := by
  have h : Data T t a b c := ⟨hd, hab, hbc, hca, hno⟩
  refine ⟨tri h, face_iff, fun x => ?_, fun x y => ?_⟩
  · have key := h.count (t.succAbove x ∈ ·)
    simp only [Fin.succAbove_right_injective.mem_finset_image] at key
    have hx := Fin.succAbove_ne t x
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
    change ((faces' T t a b c).filter (x ∈ ·)).card + _ = (T.faces.filter (t.succAbove x ∈ ·)).card
    generalize ((faces' T t a b c).filter (x ∈ ·)).card = N at *
    generalize (T.faces.filter (t.succAbove x ∈ ·)).card = M at *
    generalize t.succAbove x = u at *
    simp only [Finset.mem_insert, Finset.mem_singleton] at key
    clear h hd hab hbc hca hno
    by_cases a1 : u = a
    · subst a1; simp_all
    by_cases a2 : u = b
    · subst a2; simp_all
    by_cases a3 : u = c
    · subst a3; simp_all
    simp_all
  · exact and_congr (Fin.succAbove_right_injective.ne_iff (x := x) (y := y)).symm h.common

end SphereTri
end KeplerHand
