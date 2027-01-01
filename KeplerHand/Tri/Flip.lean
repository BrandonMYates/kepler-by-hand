module

public import KeplerHand.Tri.Build

/-! The flip of an edge `P Q` with opposite vertices `X Y`, as a `SphereTri` (part Ch4B). -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ}

/-- `P Q` is an edge with opposite vertices `X, Y`, which are not joined. -/
structure CanFlip (T : SphereTri n) (P Q X Y : Fin n) : Prop where
  pq : P ≠ Q
  xy : X ≠ Y
  fx : ({P, Q, X} : Finset (Fin n)) ∈ T.faces
  fy : ({P, Q, Y} : Finset (Fin n)) ∈ T.faces
  nadj : ¬ T.Adj X Y

def flipFaces (T : SphereTri n) (P Q X Y : Fin n) : Finset (Finset (Fin n)) :=
  (T.faces \ {{P, Q, X}, {P, Q, Y}}) ∪ {{X, Y, P}, {X, Y, Q}}

theorem ne_of_face (T : SphereTri n) {a b c : Fin n} (h : ({a, b, c} : Finset (Fin n)) ∈ T.faces) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 := T.card_face _ h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
  · have : ∀ x y : Fin n, ({x, y} : Finset (Fin n)).card ≤ 2 := fun _ _ => Finset.card_le_two
    simp at h3
    first
    | (have := this a c; omega)
    | (have := this a b; omega)
    | (have := this b a; omega)

namespace CanFlip
variable {T : SphereTri n} {P Q X Y : Fin n} (h : T.CanFlip P Q X Y)
include h

theorem px : P ≠ X := (T.ne_of_face h.fx).2.1
theorem qx : Q ≠ X := (T.ne_of_face h.fx).2.2
theorem py : P ≠ Y := (T.ne_of_face h.fy).2.1
theorem qy : Q ≠ Y := (T.ne_of_face h.fy).2.2

theorem not_xy {f : Finset (Fin n)} (hf : f ∈ T.faces) (hx : X ∈ f) (hy : Y ∈ f) : False :=
  h.nadj ⟨h.xy, f, hf, hx, hy⟩

theorem old_ne : ({P, Q, X} : Finset (Fin n)) ≠ {P, Q, Y} := fun e => by
  have : X ∈ ({P, Q, Y} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e | e
  exacts [h.px e.symm, h.qx e.symm, h.xy e]
theorem new_ne : ({X, Y, P} : Finset (Fin n)) ≠ {X, Y, Q} := fun e => by
  have : P ∈ ({X, Y, Q} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e | e
  exacts [h.px e, h.py e, h.pq e]

/-- Counting faces with any property before and after the flip. -/
theorem card_filter (p : Finset (Fin n) → Prop) [DecidablePred p] :
    ((T.flipFaces P Q X Y).filter p).card + ((if p {P, Q, X} then 1 else 0) + if p {P, Q, Y} then 1 else 0) =
      (T.faces.filter p).card + ((if p {X, Y, P} then 1 else 0) + if p {X, Y, Q} then 1 else 0) := by
  have pr : ∀ a b : Finset (Fin n), a ≠ b → (({a, b} : Finset (Finset (Fin n))).filter p).card =
      (if p a then 1 else 0) + if p b then 1 else 0 := by
    intro a b hab
    rw [Finset.card_filter, Finset.sum_pair hab]
  rw [← pr _ _ h.old_ne, ← pr _ _ h.new_ne, flipFaces, Finset.filter_union, Finset.card_union_of_disjoint]
  · have hsub : ({{P, Q, X}, {P, Q, Y}} : Finset (Finset (Fin n))) ⊆ T.faces := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      exacts [h.fx, h.fy]
    have := Finset.card_filter_add_card_filter_not (s := T.faces.filter p)
      (· ∈ ({{P, Q, X}, {P, Q, Y}} : Finset (Finset (Fin n))))
    have e1 : (T.faces.filter p).filter (· ∈ ({{P, Q, X}, {P, Q, Y}} : Finset (Finset (Fin n)))) =
        ({{P, Q, X}, {P, Q, Y}} : Finset (Finset (Fin n))).filter p := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, a⟩, b⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨⟨hsub a, b⟩, a⟩
    have e2 : (T.faces.filter p).filter (¬ · ∈ ({{P, Q, X}, {P, Q, Y}} : Finset (Finset (Fin n)))) =
        (T.faces \ {{P, Q, X}, {P, Q, Y}}).filter p := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e1, e2] at this
    omega
  · rw [Finset.disjoint_left]
    intro f hf hf'
    have h1 := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hf).1).1
    have h2 := (Finset.mem_filter.1 hf').1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl <;> exact h.not_xy h1 (by simp) (by simp)

theorem mem_flip {f : Finset (Fin n)} : f ∈ T.flipFaces P Q X Y ↔
    (f ∈ T.faces ∧ f ≠ {P, Q, X} ∧ f ≠ {P, Q, Y}) ∨ f = {X, Y, P} ∨ f = {X, Y, Q} := by
  simp only [flipFaces, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or]

theorem card_face {f : Finset (Fin n)} (hf : f ∈ T.flipFaces P Q X Y) : f.card = 3 := by
  rcases h.mem_flip.1 hf with hf | rfl | rfl
  · exact T.card_face f hf.1
  · exact Finset.card_eq_three.2 ⟨_, _, _, h.xy, h.px.symm, h.py.symm, rfl⟩
  · exact Finset.card_eq_three.2 ⟨_, _, _, h.xy, h.qx.symm, h.qy.symm, rfl⟩

theorem symm : T.CanFlip Q P X Y where
  pq := h.pq.symm
  xy := h.xy
  fx := by rw [Finset.insert_comm]; exact h.fx
  fy := by rw [Finset.insert_comm]; exact h.fy
  nadj := h.nadj

theorem symm' : T.CanFlip P Q Y X where
  pq := h.pq
  xy := h.xy.symm
  fx := h.fy
  fy := h.fx
  nadj := fun ⟨_, f, hf, h1, h2⟩ => h.not_xy hf h2 h1

omit h in
theorem flip_symm : T.flipFaces Q P X Y = T.flipFaces P Q X Y := by
  rw [flipFaces, flipFaces, Finset.insert_comm Q P, Finset.insert_comm Q P,
    Finset.pair_comm ({X, Y, Q} : Finset (Fin n))]
omit h in
theorem flip_symm' : T.flipFaces P Q Y X = T.flipFaces P Q X Y := by
  rw [flipFaces, flipFaces, Finset.insert_comm Y X, Finset.insert_comm Y X,
    Finset.pair_comm ({P, Q, Y} : Finset (Fin n))]

/-- The two faces at the edge `P Q`. -/
theorem at_pq {f : Finset (Fin n)} (hf : f ∈ T.faces) (hp : P ∈ f) (hq : Q ∈ f) :
    f = {P, Q, X} ∨ f = {P, Q, Y} := by
  obtain ⟨c, _, _, _, _, hall⟩ := T.exists_other h.pq.symm h.px.symm h.qx h.fx
  rcases hall _ h.fy (by simp) (by simp) with e | e
  · exact absurd e.symm h.old_ne
  · rw [e]; exact hall f hf hp hq

omit h in
theorem trip_eq {v a b c d : Fin n} (hc : c ≠ v) (hd : d ≠ v) (hcd : c ≠ d)
    (e : ({v, a, b} : Finset (Fin n)) = {v, c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : c ∈ ({v, a, b} : Finset (Fin n)) := by rw [e]; simp
  have h2 : d ∈ ({v, a, b} : Finset (Fin n)) := by rw [e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  grind

theorem ite_eq {a b : Fin n} (hab : a ≠ b) (h1 : ¬(a = P ∧ b = Q)) (h2 : ¬(a = Q ∧ b = P))
    (h3 : ¬(a = X ∧ b = Y)) (h4 : ¬(a = Y ∧ b = X)) :
    ((if ({a, b} : Finset (Fin n)) ⊆ {P, Q, X} then 1 else 0) + if ({a, b} : Finset (Fin n)) ⊆ {P, Q, Y} then 1 else 0) =
      ((if ({a, b} : Finset (Fin n)) ⊆ {X, Y, P} then 1 else 0) + if ({a, b} : Finset (Fin n)) ⊆ {X, Y, Q} then 1 else 0) := by
  have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem edge_two {f : Finset (Fin n)} (hf : f ∈ T.flipFaces P Q X Y) {e : Finset (Fin n)} (he : e ⊆ f)
    (hc : e.card = 2) : ((T.flipFaces P Q X Y).filter (e ⊆ ·)).card = 2 := by
  have key := h.card_filter (e ⊆ ·)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  have ha : a ∈ f := he (by simp)
  have hb : b ∈ f := he (by simp)
  have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
  by_cases hXY : (a = X ∧ b = Y) ∨ (a = Y ∧ b = X)
  · have e1 : ({a, b} : Finset (Fin n)) = {X, Y} := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Finset.pair_comm _ _
    rw [e1] at key ⊢
    have h0 : (T.faces.filter (({X, Y} : Finset (Fin n)) ⊆ ·)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg hs
      exact h.not_xy hg (hs (by simp)) (hs (by simp))
    rw [h0] at key
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at key ⊢
    grind
  · have hPQ : ¬((a = P ∧ b = Q) ∨ (a = Q ∧ b = P)) := by
      intro hcon
      have hP : P ∈ f := by rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hQ : Q ∈ f := by rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases h.mem_flip.1 hf with ⟨h1, h2, h3⟩ | rfl | rfl
      · rcases h.at_pq h1 hP hQ with e | e
        exacts [h2 e, h3 e]
      all_goals
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP hQ
        grind
    push Not at hXY hPQ
    rw [h.ite_eq hab (by tauto) (by tauto) (by tauto) (by tauto)] at key
    have : ∃ g ∈ T.faces, a ∈ g ∧ b ∈ g := by
      rcases h.mem_flip.1 hf with h1 | rfl | rfl
      · exact ⟨f, h1.1, ha, hb⟩
      all_goals
        by_cases hY : a = Y ∨ b = Y
        · refine ⟨_, h.fy, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
          grind
        · refine ⟨_, h.fx, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
          grind
    obtain ⟨g, hg, h1, h2⟩ := this
    rw [T.edge_two g hg {a, b} (by simp [Finset.insert_subset_iff, h1, h2]) (Finset.card_pair hab)] at key
    omega

theorem old_mem {f : Finset (Fin n)} (hf : f ∈ T.faces) (h1 : P ∉ f ∨ Q ∉ f) :
    f ∈ T.flipFaces P Q X Y := by
  refine h.mem_flip.2 (Or.inl ⟨hf, ?_, ?_⟩) <;> rintro rfl <;> simp at h1

theorem new1 : ({X, Y, P} : Finset (Fin n)) ∈ T.flipFaces P Q X Y := h.mem_flip.2 (by tauto)
theorem new2 : ({X, Y, Q} : Finset (Fin n)) ∈ T.flipFaces P Q X Y := h.mem_flip.2 (by tauto)

/-- link closure at `P` -/
theorem linkP (C : Set (Fin n))
    (hC : ∀ a b, a ≠ P → b ≠ P → ({P, a, b} : Finset (Fin n)) ∈ T.flipFaces P Q X Y → a ∈ C → b ∈ C)
    {a b : Fin n} (ha : a ≠ P) (hb : b ≠ P) (ha' : ∃ f ∈ T.flipFaces P Q X Y, P ∈ f ∧ a ∈ f)
    (hb' : ∃ f ∈ T.flipFaces P Q X Y, P ∈ f ∧ b ∈ f) (hac : a ∈ C) : b ∈ C := by
  have hpq := h.pq; have hxy := h.xy; have hpx := h.px; have hpy := h.py; have hqx := h.qx; have hqy := h.qy
  have e1 : ({P, X, Y} : Finset (Fin n)) = {X, Y, P} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hXY : X ∈ C → Y ∈ C := hC X Y hpx.symm hpy.symm (e1 ▸ h.new1)
  have hYX : Y ∈ C → X ∈ C := hC Y X hpy.symm hpx.symm (by rw [Finset.pair_comm]; exact e1 ▸ h.new1)
  have hnb : ∀ z, z ≠ P → (∃ f ∈ T.flipFaces P Q X Y, P ∈ f ∧ z ∈ f) → z ≠ Q ∧ ∃ f ∈ T.faces, P ∈ f ∧ z ∈ f := by
    rintro z hz ⟨f, hf, h1, h2⟩
    rcases h.mem_flip.1 hf with ⟨h3, h4, h5⟩ | rfl | rfl
    · refine ⟨?_, f, h3, h1, h2⟩
      rintro rfl
      rcases h.at_pq h3 h1 h2 with e | e
      exacts [h4 e, h5 e]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact ⟨hqx.symm, _, h.fx, by simp, by simp⟩
      · exact ⟨hqy.symm, _, h.fy, by simp, by simp⟩
      · exact absurd rfl hz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      grind
  obtain ⟨haQ, ha''⟩ := hnb a ha ha'
  obtain ⟨hbQ, hb''⟩ := hnb b hb hb'
  have := T.link_closed_set (v := P) (C := {z | (z = Q ∧ X ∈ C) ∨ (z ≠ Q ∧ z ∈ C)}) ?_ ha hb ha'' hb''
    (Or.inr ⟨haQ, hac⟩)
  · rcases this with h | h
    exacts [absurd h.1 hbQ, h.2]
  · intro c d hc hd hf hcC
    by_cases hq : Q ∈ ({P, c, d} : Finset (Fin n))
    · rcases h.at_pq hf (by simp) hq with e | e
      · rcases trip_eq hpq.symm hpx.symm hqx e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Set.mem_ofPred_eq] at hcC ⊢ <;> tauto
      · rcases trip_eq hpq.symm hpy.symm hqy e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Set.mem_ofPred_eq] at hcC ⊢ <;> tauto
    · have := hC c d hc hd (h.old_mem hf (Or.inr hq))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp only [Set.mem_ofPred_eq] at hcC ⊢
      have := Ne.symm hq.2.1; have := Ne.symm hq.2.2
      tauto

omit h in
theorem two_of {c d : Fin n} (hpx : P ≠ X) (hqx : Q ≠ X) (hpq : P ≠ Q)
    (h1 : P ∈ ({X, c, d} : Finset (Fin n))) (h2 : Q ∈ ({X, c, d} : Finset (Fin n))) :
    (c = P ∧ d = Q) ∨ (c = Q ∧ d = P) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  grind

/-- link closure at `X` -/
theorem linkX (C : Set (Fin n))
    (hC : ∀ a b, a ≠ X → b ≠ X → ({X, a, b} : Finset (Fin n)) ∈ T.flipFaces P Q X Y → a ∈ C → b ∈ C)
    {a b : Fin n} (ha : a ≠ X) (hb : b ≠ X) (ha' : ∃ f ∈ T.flipFaces P Q X Y, X ∈ f ∧ a ∈ f)
    (hb' : ∃ f ∈ T.flipFaces P Q X Y, X ∈ f ∧ b ∈ f) (hac : a ∈ C) : b ∈ C := by
  have hpq := h.pq; have hxy := h.xy; have hpx := h.px; have hpy := h.py; have hqx := h.qx; have hqy := h.qy
  have hYP : Y ∈ C → P ∈ C := hC Y P hxy.symm hpx h.new1
  have hYQ : Y ∈ C → Q ∈ C := hC Y Q hxy.symm hqx h.new2
  have hPY : P ∈ C → Y ∈ C := hC P Y hpx hxy.symm (by rw [Finset.pair_comm]; exact h.new1)
  have hQY : Q ∈ C → Y ∈ C := hC Q Y hqx hxy.symm (by rw [Finset.pair_comm]; exact h.new2)
  have hnb : ∀ z, z ≠ X → z ≠ Y → (∃ f ∈ T.flipFaces P Q X Y, X ∈ f ∧ z ∈ f) → ∃ f ∈ T.faces, X ∈ f ∧ z ∈ f := by
    rintro z hz hzY ⟨f, hf, h1, h2⟩
    rcases h.mem_flip.1 hf with ⟨h3, h4, h5⟩ | rfl | rfl
    · exact ⟨f, h3, h1, h2⟩
    all_goals
      refine ⟨_, h.fx, by simp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      tauto
  have hcl : ∀ c d, c ≠ X → d ≠ X → ({X, c, d} : Finset (Fin n)) ∈ T.faces → c ∈ C → d ∈ C := by
    intro c d hc hd hf hcC
    by_cases hq : P ∈ ({X, c, d} : Finset (Fin n)) ∧ Q ∈ ({X, c, d} : Finset (Fin n))
    · obtain ⟨h1, h2⟩ := hq
      have := two_of hpx hqx hpq h1 h2
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact hC c d hc hd (h.old_mem hf (by tauto)) hcC
  have hP : ∃ f ∈ T.faces, X ∈ f ∧ P ∈ f := ⟨_, h.fx, by simp, by simp⟩
  have toP : P ∈ C := by
    by_cases haY : a = Y
    · exact hYP (haY ▸ hac)
    · exact T.link_closed_set hcl ha hpx (hnb a ha haY ha') hP hac
  by_cases hbY : b = Y
  · exact hbY ▸ hPY toP
  · exact T.link_closed_set hcl hpx hb hP (hnb b hb hbY hb') toP

theorem linkO {v : Fin n} (hvP : v ≠ P) (hvQ : v ≠ Q) (hvX : v ≠ X) (hvY : v ≠ Y) {f : Finset (Fin n)}
    (hv : v ∈ f) : f ∈ T.flipFaces P Q X Y ↔ f ∈ T.faces := by
  have : ∀ a b c : Fin n, v ≠ a → v ≠ b → v ≠ c → f ≠ {a, b, c} := by
    rintro a b c h1 h2 h3 rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; tauto
  rw [h.mem_flip]
  have h1 := this _ _ _ hvP hvQ hvX
  have h2 := this _ _ _ hvP hvQ hvY
  have h3 := this _ _ _ hvX hvY hvP
  have h4 := this _ _ _ hvX hvY hvQ
  tauto

theorem link_closed_set' (v : Fin n) (C : Set (Fin n))
    (hC : ∀ a b, a ≠ v → b ≠ v → ({v, a, b} : Finset (Fin n)) ∈ T.flipFaces P Q X Y → a ∈ C → b ∈ C)
    (a b : Fin n) (ha : a ≠ v) (hb : b ≠ v) (ha' : ∃ f ∈ T.flipFaces P Q X Y, v ∈ f ∧ a ∈ f)
    (hb' : ∃ f ∈ T.flipFaces P Q X Y, v ∈ f ∧ b ∈ f) (hac : a ∈ C) : b ∈ C := by
  by_cases hP : v = P
  · subst hP; exact h.linkP C hC ha hb ha' hb' hac
  by_cases hQ : v = Q
  · subst hQ; rw [← flip_symm] at hC ha' hb'; exact h.symm.linkP C hC ha hb ha' hb' hac
  by_cases hX : v = X
  · subst hX; exact h.linkX C hC ha hb ha' hb' hac
  by_cases hY : v = Y
  · subst hY; rw [← flip_symm'] at hC ha' hb'; exact h.symm'.linkX C hC ha hb ha' hb' hac
  have ho : ∀ f : Finset (Fin n), v ∈ f → (f ∈ T.flipFaces P Q X Y ↔ f ∈ T.faces) :=
    fun f hv => h.linkO hP hQ hX hY hv
  obtain ⟨f, hf, h1, h2⟩ := ha'
  obtain ⟨g, hg, h3, h4⟩ := hb'
  exact T.link_closed_set (fun c d hc hd hf => hC c d hc hd ((ho _ (by simp)).2 hf)) ha hb
    ⟨f, (ho f h1).1 hf, h1, h2⟩ ⟨g, (ho g h3).1 hg, h3, h4⟩ hac

theorem exists_face' (v : Fin n) : ∃ f ∈ T.flipFaces P Q X Y, v ∈ f := by
  by_cases hP : v = P
  · exact ⟨_, h.new1, by simp [hP]⟩
  by_cases hQ : v = Q
  · exact ⟨_, h.new2, by simp [hQ]⟩
  obtain ⟨a, b, -, -, -, hf⟩ := T.exists_face v
  by_cases hX : v = X
  · exact ⟨_, h.new1, by simp [hX]⟩
  by_cases hY : v = Y
  · exact ⟨_, h.new1, by simp [hY]⟩
  exact ⟨_, (h.linkO hP hQ hX hY (by simp)).2 hf, by simp⟩

/-- The flipped triangulation. -/
def flip : SphereTri n where
  faces := T.flipFaces P Q X Y
  card_face _ hf := h.card_face hf
  edge_two _ hf _ he hc := h.edge_two hf he hc
  link_conn v := link_conn_of_closed (fun _ hf => h.card_face hf) (h.exists_face' v) (h.link_closed_set' v)
  conn := by
    refine conn_of_closed P.pos fun C hC a b ha => T.closed_all (C := C) ?_ ha
    have hPX : ∀ {u w : Fin n}, u ∈ ({X, Y, P} : Finset (Fin n)) → w ∈ ({X, Y, P} : Finset (Fin n)) → u ∈ C → w ∈ C :=
      fun hu hw => hC _ _ ⟨_, h.new1, hu, hw⟩
    have hQX : ∀ {u w : Fin n}, u ∈ ({X, Y, Q} : Finset (Fin n)) → w ∈ ({X, Y, Q} : Finset (Fin n)) → u ∈ C → w ∈ C :=
      fun hu hw => hC _ _ ⟨_, h.new2, hu, hw⟩
    have hall : ∀ u w, (u = P ∨ u = Q ∨ u = X ∨ u = Y) → (w = P ∨ w = Q ∨ w = X ∨ w = Y) → u ∈ C → w ∈ C := by
      intro u w hu hw huC
      have hXC : X ∈ C := by
        rcases hu with rfl | rfl | rfl | rfl
        exacts [hPX (by simp) (by simp) huC, hQX (by simp) (by simp) huC, huC, hPX (by simp) (by simp) huC]
      rcases hw with rfl | rfl | rfl | rfl
      exacts [hPX (by simp) (by simp) hXC, hQX (by simp) (by simp) hXC, hXC, hPX (by simp) (by simp) hXC]
    rintro u w ⟨f, hf, h1, h2⟩ hu
    by_cases hq : P ∈ f ∧ Q ∈ f
    · rcases h.at_pq hf hq.1 hq.2 with rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        exact hall u w (by tauto) (by tauto) hu
    · exact hC u w ⟨f, h.old_mem hf (by tauto), h1, h2⟩ hu
  card_faces := by
    have := h.card_filter (fun _ => True)
    simp only [Finset.filter_true, ite_true] at this
    have := T.card_faces
    omega

theorem flip_faces : h.flip.faces = T.flipFaces P Q X Y := rfl

theorem deg_flip (v : Fin n) : h.flip.deg v + ((if v = P then 1 else 0) + if v = Q then 1 else 0) =
    T.deg v + ((if v = X then 1 else 0) + if v = Y then 1 else 0) := by
  have := h.card_filter (v ∈ ·)
  have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  simp only [deg, flip_faces]
  grind

theorem deg_P : h.flip.deg P + 1 = T.deg P := by
  have := h.deg_flip P
  simpa [h.pq, h.px, h.py] using this
theorem deg_Q : h.flip.deg Q + 1 = T.deg Q := by
  have := h.deg_flip Q
  simpa [h.pq.symm, h.qx, h.qy] using this
theorem deg_X : h.flip.deg X = T.deg X + 1 := by
  have := h.deg_flip X
  simpa [h.px.symm, h.qx.symm, h.xy] using this
theorem deg_Y : h.flip.deg Y = T.deg Y + 1 := by
  have := h.deg_flip Y
  simpa [h.py.symm, h.qy.symm, h.xy.symm] using this
theorem deg_other {v : Fin n} (h1 : v ≠ P) (h2 : v ≠ Q) (h3 : v ≠ X) (h4 : v ≠ Y) :
    h.flip.deg v = T.deg v := by
  have := h.deg_flip v
  simpa [h1, h2, h3, h4] using this

/-- After the flip `X Y` is an edge with opposites `P Q`, and flipping it gives back the old faces. -/
theorem nadj_flip : ¬ h.flip.Adj P Q := by
  rintro ⟨-, f, hf, h1, h2⟩
  have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
  rcases h.mem_flip.1 hf with ⟨h3, h4, h5⟩ | rfl | rfl
  · rcases h.at_pq h3 h1 h2 with e | e
    exacts [h4 e, h5 e]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    grind

theorem canFlip_back : h.flip.CanFlip X Y P Q where
  pq := h.xy
  xy := h.pq
  fx := h.new1
  fy := h.new2
  nadj := h.nadj_flip

theorem flip_back : h.flip.flipFaces X Y P Q = T.faces := by
  have h1 : ({X, Y, P} : Finset (Fin n)) ∉ T.faces := fun hf => h.not_xy hf (by simp) (by simp)
  have h2 : ({X, Y, Q} : Finset (Fin n)) ∉ T.faces := fun hf => h.not_xy hf (by simp) (by simp)
  ext f
  rw [h.canFlip_back.mem_flip, h.flip_faces, h.mem_flip]
  constructor
  · rintro (⟨h3 | h3 | h3, h4, h5⟩ | rfl | rfl)
    · exact h3.1
    · exact absurd h3 h4
    · exact absurd h3 h5
    · exact h.fx
    · exact h.fy
  · intro hf
    by_cases e1 : f = {P, Q, X}
    · tauto
    by_cases e2 : f = {P, Q, Y}
    · tauto
    refine Or.inl ⟨Or.inl ⟨hf, e1, e2⟩, ?_, ?_⟩ <;> rintro rfl <;> contradiction

/-- Adjacency after the flip: `P Q` is lost and `X Y` gained. -/
theorem adj_flip {a b : Fin n} : h.flip.Adj a b ↔
    (T.Adj a b ∧ ¬((a = P ∧ b = Q) ∨ (a = Q ∧ b = P))) ∨ (a = X ∧ b = Y) ∨ (a = Y ∧ b = X) := by
  have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
  constructor
  · rintro ⟨hab, f, hf, h1, h2⟩
    have hn : ¬((a = P ∧ b = Q) ∨ (a = Q ∧ b = P)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h.nadj_flip ⟨hab, f, hf, h1, h2⟩, h.nadj_flip ⟨hab.symm, f, hf, h2, h1⟩]
    by_cases hxy : (a = X ∧ b = Y) ∨ (a = Y ∧ b = X)
    · exact Or.inr hxy
    refine Or.inl ⟨⟨hab, ?_⟩, hn⟩
    rcases h.mem_flip.1 hf with h3 | rfl | rfl
    · exact ⟨f, h3.1, h1, h2⟩
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      by_cases hY : a = Y ∨ b = Y
      · refine ⟨_, h.fy, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        grind
      · refine ⟨_, h.fx, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        grind
  · rintro (⟨⟨hab, f, hf, h1, h2⟩, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hab, ?_⟩
      by_cases hq : P ∈ f ∧ Q ∈ f
      · have hf' : a ∈ ({P, Q, X, Y} : Finset (Fin n)) ∧ b ∈ ({P, Q, X, Y} : Finset (Fin n)) := by
          rcases h.at_pq hf hq.1 hq.2 with rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢ <;> tauto
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf'
        by_cases hQ : a = Q ∨ b = Q
        · refine ⟨_, h.new2, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind
        · refine ⟨_, h.new1, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind
      · exact ⟨f, h.old_mem hf (by tauto), h1, h2⟩
    · exact ⟨h.xy, _, h.new1, by simp, by simp⟩
    · exact ⟨h.xy.symm, _, h.new1, by simp, by simp⟩

end CanFlip
end SphereTri
end KeplerHand
