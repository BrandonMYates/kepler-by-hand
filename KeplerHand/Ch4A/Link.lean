module

public import KeplerHand.Graph.Basic

/-! Chapter 4, "How to choose the supported set": faces as ordered triples, and the link of a
vertex of degree five. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} (T : SphereTri n)

/-- `a b c` is a face. -/
def Tri (a b c : Fin n) : Prop := ({a, b, c} : Finset (Fin n)) ∈ T.faces

variable {T}
theorem Tri.rot {a b c : Fin n} (h : T.Tri a b c) : T.Tri b c a := by
  unfold Tri at *; convert h using 1; ext x; simp; tauto
theorem Tri.swap {a b c : Fin n} (h : T.Tri a b c) : T.Tri a c b := by
  unfold Tri at *; convert h using 1; ext x; simp; tauto
theorem Tri.ne {a b c : Fin n} (h : T.Tri a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have h3 := T.card_face _ h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := Finset.card_le_two (a := a) (b := c); simp at h3; omega
  · have := Finset.card_le_two (a := a) (b := b); simp at h3; omega
  · have := Finset.card_le_two (a := a) (b := b)
    rw [Finset.pair_comm b a] at h3; simp at h3; omega
theorem Tri.adj {a b c : Fin n} (h : T.Tri a b c) : T.Adj a b :=
  ⟨h.ne.1, _, h, by simp, by simp⟩
theorem Adj.tri {a b : Fin n} (h : T.Adj a b) : ∃ c, T.Tri a b c := by
  obtain ⟨hne, f, hf, ha, hb⟩ := h
  obtain ⟨c, -, -, rfl⟩ := T.face_eq_of_mem hf ha hb hne.symm
  exact ⟨c, hf⟩
theorem Adj.symm4A {a b : Fin n} (h : T.Adj a b) : T.Adj b a := by
  obtain ⟨c, hc⟩ := h.tri; exact hc.rot.rot.swap.rot.adj

/-- Two triples with the same first two entries and the same face agree. -/
theorem tri_cancel {a b c d : Fin n} (h : T.Tri a b c)
    (e : ({a, b, c} : Finset (Fin n)) = {a, b, d}) : c = d := by
  have : c ∈ ({a, b, d} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  have := h.ne; tauto

theorem Tri.other {a b c : Fin n} (h : T.Tri a b c) :
    ∃ d, d ≠ c ∧ T.Tri a b d ∧ ∀ e, T.Tri a b e → e = c ∨ e = d := by
  obtain ⟨h1, h2, h3⟩ := h.ne
  obtain ⟨d, -, -, hd, hf, hu⟩ := T.exists_other h1.symm h3.symm h2 h
  refine ⟨d, hd, hf, fun e he => ?_⟩
  rcases hu _ he (by simp) (by simp) with h | h
  · exact .inl (tri_cancel he h)
  · exact .inr (tri_cancel he h)

/-- An edge has only two opposite vertices. -/
theorem Tri.two {a b c d e : Fin n} (h : T.Tri a b c) (h' : T.Tri a b d) (hcd : c ≠ d)
    (he : T.Tri a b e) : e = c ∨ e = d := by
  obtain ⟨d', -, -, hu⟩ := h.other
  rcases hu d h' with r | r
  · exact absurd r.symm hcd
  · subst r; exact hu e he

/-- The link of a vertex is connected: a nonempty closed set of link vertices is everything. -/
theorem link_closed4A {v : Fin n} (A : Finset (Fin n)) {p q : Fin n} (hp : p ∈ A)
    (h0 : T.Tri v p q) (hA : ∀ a b, T.Tri v a b → a ∈ A → b ∈ A) :
    ∀ a b, T.Tri v a b → a ∈ A := by
  intro a b hab
  have hconn := T.link_conn v
  let P : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f} :=
    ⟨p, h0.ne.1.symm, _, h0, by simp, by simp⟩
  let X : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f} :=
    ⟨a, hab.ne.1.symm, _, hab, by simp, by simp⟩
  obtain ⟨w⟩ := hconn.preconnected P X
  have key : ∀ (x y : {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}),
      ((SimpleGraph.fromRel (fun a b : Fin n => ({v, a, b} : Finset (Fin n)) ∈ T.faces ∧
        a ≠ v ∧ b ≠ v)).induce {a | a ≠ v ∧ ∃ f ∈ T.faces, v ∈ f ∧ a ∈ f}).Walk x y →
      x.1 ∈ A → y.1 ∈ A := by
    intro x y w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hx
      apply ih
      rw [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact hA _ _ h hx
      · exact hA _ _ (Tri.swap h) hx
  exact key P X w hp

theorem deg_eq_card (v : Fin n) : T.deg v = (T.faces.filter (v ∈ ·)).card := rfl

/-- If all faces at `v` are among a list, the degree is at most its length. -/
theorem deg_le_of {v : Fin n} (l : List (Fin n × Fin n))
    (h : ∀ a b, T.Tri v a b → (a, b) ∈ l ∨ (b, a) ∈ l) : T.deg v ≤ l.length := by
  rw [deg_eq_card]
  calc _ ≤ (l.map fun p => ({v, p.1, p.2} : Finset (Fin n))).toFinset.card := by
        apply Finset.card_le_card
        intro f hf
        obtain ⟨hf, hv⟩ := Finset.mem_filter.1 hf
        have hc : 1 < f.card := by rw [T.card_face f hf]; norm_num
        obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne hc v
        obtain ⟨b, -, -, rfl⟩ := T.face_eq_of_mem hf hv ha hav
        rw [List.mem_toFinset, List.mem_map]
        rcases h a b hf with h | h
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, by rw [Finset.pair_comm]⟩
    _ ≤ _ := (List.toFinset_card_le _).trans (by simp)

/-- `p q r s t` is the link of `v`, in cyclic order. -/
structure Link5 (T : SphereTri n) (v p q r s t : Fin n) : Prop where
  pq : T.Tri v p q
  qr : T.Tri v q r
  rs : T.Tri v r s
  st : T.Tri v s t
  tp : T.Tri v t p
  nd : [p, q, r, s, t].Nodup

theorem Link5.rot {v p q r s t : Fin n} (h : T.Link5 v p q r s t) : T.Link5 v q r s t p :=
  ⟨h.qr, h.rs, h.st, h.tp, h.pq, by have := h.nd; simp at *; tauto⟩
theorem Link5.rev {v p q r s t : Fin n} (h : T.Link5 v p q r s t) : T.Link5 v q p t s r :=
  ⟨h.pq.swap, h.tp.swap, h.st.swap, h.rs.swap, h.qr.swap, by have := h.nd; simp at *; tauto⟩

/-- a neighbor of `p` in the link is one of the two next to it -/
theorem Link5.nb {v p q r s t a : Fin n} (h : T.Link5 v p q r s t) (ha : T.Tri v p a) :
    a = q ∨ a = t := h.pq.two h.tp.swap (by have := h.nd; simp at this; tauto) ha

theorem Link5.mem {v p q r s t a b : Fin n} (h : T.Link5 v p q r s t) (ha : T.Tri v a b) :
    a = p ∨ a = q ∨ a = r ∨ a = s ∨ a = t := by
  have := link_closed4A ({p, q, r, s, t} : Finset (Fin n)) (p := p) (by simp) h.pq (by
    intro a b hab ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · have := h.nb hab; tauto
    · have := h.rot.nb hab; tauto
    · have := h.rot.rot.nb hab; tauto
    · have := h.rot.rot.rot.nb hab; tauto
    · have := h.rot.rot.rot.rot.nb hab; tauto) a b ha
  simpa using this

theorem ne3 {v a b c d : Fin n} (h : a ≠ v) (h1 : a ≠ c) (h2 : a ≠ d) :
    ({v, a, b} : Finset (Fin n)) ≠ {v, c, d} := fun e => by
  have : a ∈ ({v, c, d} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
theorem ne3' {v a b c d : Fin n} (h : b ≠ v) (h1 : b ≠ c) (h2 : b ≠ d) :
    ({v, a, b} : Finset (Fin n)) ≠ {v, c, d} := by
  rw [Finset.pair_comm a b]; exact ne3 h h1 h2

/-- The link of a vertex of degree five, starting at any of its edges. -/
theorem exists_link5 {v p q : Fin n} (hd : T.deg v = 5) (h : T.Tri v p q) :
    ∃ r s t, T.Link5 v p q r s t := by
  obtain ⟨r, hrp, hr, ur⟩ := h.swap.other
  obtain ⟨s, hsq, hs, us⟩ := hr.swap.other
  have n1 := h.ne
  have n2 := hr.ne
  have n3 := hs.ne
  have hsp : s ≠ p := by
    rintro rfl
    have := deg_le_of [(s, q), (q, r), (r, s)] (v := v) (T := T) (by
      have hp := fun e (he : T.Tri v s e) => h.two hs.swap n2.2.1 he
      have cl := link_closed4A ({s, q, r} : Finset (Fin n)) (p := s) (by simp) h (by
        intro a b hab ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl
        · have := hp _ hab; tauto
        · have := ur _ hab; tauto
        · have := us _ hab; tauto)
      intro a b hab
      have ha := cl a b hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · rcases hp _ hab with rfl | rfl <;> simp
      · rcases ur _ hab with rfl | rfl <;> simp
      · rcases us _ hab with rfl | rfl <;> simp)
    simp at this; omega
  obtain ⟨t, htr, ht, ut⟩ := hs.swap.other
  have n4 := ht.ne
  have htq : t ≠ q := by
    rintro rfl
    rcases ur _ ht.swap with h | h
    · exact hsp h
    · exact n3.2.1 h.symm
  have htp : t ≠ p := by
    rintro rfl
    have := deg_le_of [(t, q), (q, r), (r, s), (s, t)] (v := v) (T := T) (by
      have hp := fun e (he : T.Tri v t e) => h.two ht.swap (Ne.symm hsq) he
      have cl := link_closed4A ({t, q, r, s} : Finset (Fin n)) (p := t) (by simp) h (by
        intro a b hab ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        · have := hp _ hab; tauto
        · have := ur _ hab; tauto
        · have := us _ hab; tauto
        · have := ut _ hab; tauto)
      intro a b hab
      have ha := cl a b hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rcases hp _ hab with rfl | rfl <;> simp
      · rcases ur _ hab with rfl | rfl <;> simp
      · rcases us _ hab with rfl | rfl <;> simp
      · rcases ut _ hab with rfl | rfl <;> simp)
    simp at this; omega
  have nd : [p, q, r, s, t].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨n1.2.1, hrp.symm, hsp.symm, htp.symm⟩, ⟨n2.2.1, hsq.symm, htq.symm⟩,
      ⟨n3.2.1, htr.symm⟩, n4.2.1⟩
  obtain ⟨u, hus, hu, uu⟩ := ht.swap.other
  by_cases hup : u = p
  · subst hup; exact ⟨r, s, t, h, hr, hs, ht, hu, nd⟩
  exfalso
  obtain ⟨z, hzq, hz, -⟩ := h.other
  -- six different faces
  have n5 := hu.ne
  have n6 := hz.ne
  have hur : u ≠ r := by
    rintro rfl
    rcases us _ hu.swap with h | h
    · exact htq h
    · exact n4.2.1 h.symm
  have b1 := n1.1.symm
  have b2 := n1.2.2.symm
  have b3 := n2.2.2.symm
  have b4 := n3.2.2.symm
  have b5 := n4.2.2.symm
  have b6 := n5.2.2.symm
  have b7 := n6.2.2.symm
  have c1 := n1.2.1
  have c2 := n2.2.1
  have c3 := n3.2.1
  have c4 := n4.2.1
  have c6 := n6.2.1.symm
  have key : ({{v, p, q}, {v, p, z}, {v, q, r}, {v, r, s}, {v, s, t}, {v, t, u}} :
      Finset (Finset (Fin n))).card ≤ T.deg v := by
    rw [deg_eq_card]
    refine Finset.card_le_card ?_
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rw [Finset.mem_filter]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨h, by simp⟩, ⟨hz, by simp⟩, ⟨hr, by simp⟩, ⟨hs, by simp⟩, ⟨ht, by simp⟩,
      ⟨hu, by simp⟩]
  rw [hd] at key
  have h6 : ({{v, p, q}, {v, p, z}, {v, q, r}, {v, r, s}, {v, s, t}, {v, t, u}} :
      Finset (Finset (Fin n))).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ne3 b4 c4 hus.symm
    · exact ⟨ne3 b3 c3 htr.symm, ne3 b3 htr.symm hur.symm⟩
    · exact ⟨ne3 b2 c2 hsq.symm, ne3 b2 hsq.symm htq.symm, ne3' b3 htr.symm hur.symm⟩
    · exact ⟨ne3 b1 c1 hrp.symm, ne3 b1 hrp.symm hsp.symm, ne3 b1 hsp.symm htp.symm,
        ne3 b1 htp.symm (Ne.symm hup)⟩
    · exact ⟨ne3' b2 c1.symm hzq.symm, ne3 b1 c1 hrp.symm, ne3 b1 hrp.symm hsp.symm,
        ne3 b1 hsp.symm htp.symm, ne3 b1 htp.symm (Ne.symm hup)⟩
  omega

end SphereTri
end KeplerHand
