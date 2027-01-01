module

public import KeplerHand.Tri.Cycle

/-! The ring at a high vertex `U` (Chapter 5, used in Chapter 4 on twelve vertices).
`r` is the link of `U` and `w i` the third vertex outside on the edge `r i, r (i+1)`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

/-- `perm h` proves a face from the same face `h` in another order. -/
macro "perm " h:term : tactic => `(tactic| first
  | with_reducible exact $h | with_reducible exact Tri.rot $h | with_reducible exact Tri.rot (Tri.rot $h) | with_reducible exact Tri.swap $h
  | with_reducible exact Tri.rot (Tri.swap $h) | with_reducible exact Tri.rot (Tri.rot (Tri.swap $h)))

theorem Tri.last {a b c d e : Fin n} (h1 : T.Tri a b c) (h2 : T.Tri a b d) (hcd : c ≠ d)
    (h : T.Tri a b e) (hec : e ≠ c) : e = d := (h1.two h2 hcd h).resolve_left hec

theorem Adj.ne {a b : Fin n} (h : T.Adj a b) : a ≠ b := h.1

/-- Four faces closing around `v`. -/
theorem deg_le_fourB {v a b c d : Fin n} (h1 : T.Tri v a b) (h2 : T.Tri v b c) (h3 : T.Tri v c d)
    (h4 : T.Tri v d a) (hac : a ≠ c) (hbd : b ≠ d) : T.deg v ≤ 4 := by
  have cl := link_closed4A ({a, b, c, d} : Finset (Fin n)) (p := a) (by simp) h1 (by
    intro x y hxy hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · have := h1.two h4.swap hbd hxy; tauto
    · have := h1.swap.two h2 hac hxy; tauto
    · have := h2.swap.two h3 hbd hxy; tauto
    · have := h3.swap.two h4 (Ne.symm hac) hxy; tauto)
  refine deg_le_of [(a, b), (b, c), (c, d), (d, a)] fun x y hxy => ?_
  have hx := cl x y hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rcases h1.two h4.swap hbd hxy with rfl | rfl <;> simp
  · rcases h1.swap.two h2 hac hxy with rfl | rfl <;> simp
  · rcases h2.swap.two h3 hbd hxy with rfl | rfl <;> simp
  · rcases h3.swap.two h4 (Ne.symm hac) hxy with rfl | rfl <;> simp

theorem deg_le_threeB {v a b c : Fin n} (h1 : T.Tri v a b) (h2 : T.Tri v b c) (h3 : T.Tri v c a) :
    T.deg v ≤ 3 := by
  have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne
  have cl := link_closed4A ({a, b, c} : Finset (Fin n)) (p := a) (by simp) h1 (by
    intro x y hxy hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · have := h1.two h3.swap n2.2.1 hxy; tauto
    · have := h1.swap.two h2 n3.2.1.symm hxy; tauto
    · have := h2.swap.two h3 n1.2.1.symm hxy; tauto)
  refine deg_le_of [(a, b), (b, c), (c, a)] fun x y hxy => ?_
  have hx := cl x y hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rcases h1.two h3.swap n2.2.1 hxy with rfl | rfl <;> simp
  · rcases h1.swap.two h2 n3.2.1.symm hxy with rfl | rfl <;> simp
  · rcases h2.swap.two h3 n1.2.1.symm hxy with rfl | rfl <;> simp

/-- Two vertices opposite an edge are not joined, for a flag triangulation of minimal degree four. -/
theorem Flag.opp (hF : T.Flag) (h4 : ∀ v, 4 ≤ T.deg v) {a b c d : Fin n} (h : T.Tri a b c)
    (h' : T.Tri a b d) (hcd : c ≠ d) : ¬ T.Adj c d := fun hc => by
  have h1 : T.Tri a c d := hF _ _ _ h.swap.adj hc h'.swap.adj
  have := deg_le_threeB h h1 h'.swap
  have := h4 a; omega

/-- The link of a vertex of degree four, from two consecutive faces. -/
theorem link4B {v p q s : Fin n} (hd : T.deg v = 4) (h1 : T.Tri v p q) (h2 : T.Tri v q s) (hps : p ≠ s) :
    ∃ x, T.Tri v s x ∧ T.Tri v x p ∧ x ≠ q := by
  obtain ⟨c, hc, c0, c1⟩ := exists_cyc hd h1
  have f1 : T.Tri v (c 1) (c 2) := hc.face 1
  have f2 : T.Tri v (c 2) (c 3) := hc.face 2
  have f3 : T.Tri v (c 3) (c 0) := hc.face 3
  rw [c1] at f1; rw [c0] at f3
  have e : s = c 2 := h1.swap.last f1 (fun e => by
    rw [← c0] at e; exact absurd (hc.inj e) (by decide)) h2 hps.symm
  exact ⟨c 3, e ▸ f2, f3, fun e => by rw [← c1] at e; exact absurd (hc.inj e) (by decide)⟩

theorem close4 {v a b c d : Fin n} (hd : T.deg v = 4) (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (hac : a ≠ c) (hbd : b ≠ d) : T.Tri v d a := by
  obtain ⟨x, h4, h5, hx⟩ := link4B hd h1 h2 hac
  rwa [h2.swap.last h3 hbd h4 hx] at h5

/-- A path of six vertices in the link gives degree at least five; its first five close up at degree five. -/
theorem path5 {v a b c d : Fin n} (hd : T.deg v = 5) (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (hac : a ≠ c) (hbd : b ≠ d) : ∃ e, T.Tri v d e ∧ T.Tri v e a ∧ e ≠ c := by
  obtain ⟨c', d', e, L⟩ := exists_link5 hd h1
  have nd := L.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain rfl : c = c' := h1.swap.last L.qr (by tauto) h2 hac.symm
  obtain rfl : d = d' := h2.swap.last L.rs (by tauto) h3 hbd.symm
  exact ⟨e, L.st, L.tp, by tauto⟩

theorem close5 {v a b c d e : Fin n} (hd : T.deg v = 5) (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (h4 : T.Tri v d e) (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) : T.Tri v e a := by
  obtain ⟨x, h5, h6, hx⟩ := path5 hd h1 h2 h3 hac hbd
  rwa [h3.swap.last h4 hce h5 hx] at h6

theorem close6 {v a b c d e f : Fin n} (hd : T.deg v = 6) (h1 : T.Tri v a b) (h2 : T.Tri v b c)
    (h3 : T.Tri v c d) (h4 : T.Tri v d e) (h5 : T.Tri v e f) (hac : a ≠ c) (hbd : b ≠ d)
    (hce : c ≠ e) (hdf : d ≠ f) : T.Tri v f a := by
  obtain ⟨p, hp, p0, p1⟩ := exists_cyc hd h1
  have f1 : T.Tri v (p 1) (p 2) := hp.face 1
  have f2 : T.Tri v (p 2) (p 3) := hp.face 2
  have f3 : T.Tri v (p 3) (p 4) := hp.face 3
  have f4 : T.Tri v (p 4) (p 5) := hp.face 4
  have f5 : T.Tri v (p 5) (p 0) := hp.face 5
  have ne : ∀ i j : ZMod 6, i ≠ j → p i ≠ p j := fun i j h e => h (hp.inj e)
  rw [p1] at f1; rw [p0] at f5
  obtain rfl : c = p 2 := h1.swap.last f1 (by rw [← p0]; exact ne _ _ (by decide)) h2 hac.symm
  obtain rfl : d = p 3 := h2.swap.last f2 (by rw [← p1]; exact ne _ _ (by decide)) h3 hbd.symm
  obtain rfl : e = p 4 := h3.swap.last f3 (ne _ _ (by decide)) h4 hce.symm
  obtain rfl : f = p 5 := h4.swap.last f4 (ne _ _ (by decide)) h5 hdf.symm
  exact f5

structure Ring (T : SphereTri n) (U : Fin n) {d : ℕ} (r w : ZMod d → Fin n) : Prop where
  cyc : T.Cyc U r
  rim : ∀ i, T.Tri (r i) (r (i + 1)) (w i)
  wU : ∀ i, w i ≠ U

theorem exists_ring {U a b : Fin n} {d : ℕ} (hd : T.deg U = d) (h : T.Tri U a b) :
    ∃ r w : ZMod d → Fin n, T.Ring U r w := by
  obtain ⟨r, hr, -, -⟩ := exists_cyc hd h
  have : ∀ i, ∃ x, x ≠ U ∧ T.Tri (r i) (r (i + 1)) x := fun i => by
    obtain ⟨x, h1, h2, -⟩ := (hr.face i).rot.other
    exact ⟨x, h1, h2⟩
  choose w h1 h2 using this
  exact ⟨r, w, hr, h2, h1⟩

theorem zne {d : ℕ} (i : ZMod d) (k : ℕ) (h0 : 0 < k) (hk : k < d) : i + (k : ZMod d) ≠ i := by
  intro e
  have : ((k : ℕ) : ZMod d) = 0 := by linear_combination e
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd h0 this; omega

namespace Ring
variable {U : Fin n} {d : ℕ} {r w : ZMod d → Fin n}

theorem rot (h : T.Ring U r w) (k : ZMod d) : T.Ring U (fun i => r (i + k)) fun i => w (i + k) where
  cyc := h.cyc.rot k
  rim i := by have := h.rim (i + k); rwa [show i + k + 1 = i + 1 + k by ring] at this
  wU i := h.wU _

theorem refl (h : T.Ring U r w) : T.Ring U (fun i => r (-i)) fun i => w (-i - 1) where
  cyc := h.cyc.refl
  rim i := by
    have := (h.rim (-i - 1)).rot.swap.rot.rot
    rw [show -i - 1 + 1 = -i by ring, show -i - 1 = -(i + 1) by ring] at this
    rw [show -i - 1 = -(i + 1) by ring]
    perm this
  wU i := h.wU _

/-- all faces on the rim edge -/
theorem at_rim (h : T.Ring U r w) (i : ZMod d) {x : Fin n} (hx : T.Tri (r i) (r (i + 1)) x) :
    x = U ∨ x = w i := (h.cyc.face i).rot.two (h.rim i) (h.wU i).symm hx

theorem w_ne_r (h : T.Ring U r w) (hF : T.Flag) (hd : 4 ≤ d) (i j : ZMod d) : w i ≠ r j := by
  intro e
  have h1 := h.rim i
  have a1 : T.Adj (r i) (r j) := e ▸ h1.swap.adj
  have a2 : T.Adj (r (i + 1)) (r j) := e ▸ h1.rot.adj
  have k1 := zne i 1 (by omega) (by omega)
  have k2 := zne i 2 (by omega) (by omega)
  have k3 := zne i 3 (by omega) (by omega)
  push_cast at k1 k2 k3
  rcases h.cyc.chord hF a1 with e1 | e1 <;> rcases h.cyc.chord hF a2 with e2 | e2
  · rw [e1] at e2; exact k1 (by linear_combination -e2)
  · rw [e1] at e2; exact k1 (by linear_combination -e2)
  · exact k3 (by linear_combination -e1 - e2)
  · exact k1 (by linear_combination e2 - e1)

/-- If `w i` meets `r (i+2)`, then `r (i+1)` has degree four and `w (i+1) = w i`. -/
theorem next (h : T.Ring U r w) (hF : T.Flag) (i : ZMod d)
    (ha : T.Adj (w i) (r (i + 1 + 1))) : w (i + 1) = w i := by
  have h1 := hF _ _ _ (h.rim i).rot.adj ha (h.cyc.face (i + 1)).rot.adj
  rcases h.at_rim _ h1.swap with e | e
  · exact absurd e (h.wU i)
  · exact e.symm

theorem merge_deg (h : T.Ring U r w) (hd : 3 ≤ d) (i : ZMod d) (e : w (i + 1) = w i) :
    T.deg (r (i + 1)) ≤ 4 := by
  have k2 := zne i 2 (by omega) (by omega)
  push_cast at k2
  have h1 := h.cyc.face i
  have h2 := h.cyc.face (i + 1)
  have h3 := h.rim i
  have h4 := h.rim (i + 1)
  rw [e] at h4
  exact deg_le_fourB (a := r i) (b := U) (c := r (i + 1 + 1)) (d := w i) (by perm h1) (by perm h2) (by perm h4) (by perm h3)
    (fun e => k2 (by have := h.cyc.inj e; linear_combination -this)) (h.wU i).symm

/-- Degree four at `r (i+1)` merges the two thirds. -/
theorem deg_merge (h : T.Ring U r w) (hd : 3 ≤ d) (i : ZMod d) (h4 : T.deg (r (i + 1)) = 4) :
    w (i + 1) = w i := by
  have k2 := zne i 2 (by omega) (by omega)
  push_cast at k2
  have hne : r i ≠ r (i + 1 + 1) := fun e => k2 (by have := h.cyc.inj e; linear_combination -this)
  obtain ⟨s, h1, h2, h3⟩ := link4B (p := r i) (q := U) (s := r (i + 1 + 1)) h4 (by perm h.cyc.face i) (by perm h.cyc.face (i + 1)) hne
  rcases h.at_rim _ h1 with e | e
  · exact absurd e h3
  rcases h.at_rim i (x := s) (by perm h2) with e' | e'
  · exact absurd e' h3
  · rw [← e, ← e']

/-- Two thirds coincide only at a vertex of degree four between them, or when they are far apart
and have degree at least six. -/
theorem coin (h : T.Ring U r w) (hF : T.Flag) (hd : 6 ≤ d) (h4 : ∀ v, 4 ≤ T.deg v)
    (hlow : ∀ i, T.deg (r i) = 4 → T.deg (r (i + 1)) ≠ 4) {i j : ZMod d} (e : w i = w j) (hij : i ≠ j) :
    (j = i + 1 ∧ T.deg (r j) = 4) ∨ (i = j + 1 ∧ T.deg (r i) = 4) ∨
      (6 ≤ T.deg (w i) ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ j ≠ i + 1 + 1 ∧ i ≠ j + 1 + 1) := by
  have two : ∀ i j : ZMod d, w i = w j → j = i + 1 + 1 → False := by
    rintro i j e rfl
    have a1 : T.Adj (w i) (r (i + 1 + 1)) := by rw [e]; exact (h.rim (i + 1 + 1)).rot.rot.adj
    have e1 := h.next hF i a1
    have e2 : w (i + 1 + 1) = w (i + 1) := by rw [e1, e]
    have d1 := h.merge_deg (by omega) i e1
    have d2 := h.merge_deg (by omega) (i + 1) e2
    exact hlow _ (le_antisymm d1 (h4 _)) (le_antisymm d2 (h4 _))
  by_cases h1 : j = i + 1
  · subst h1
    exact .inl ⟨rfl, le_antisymm (h.merge_deg (by omega) i e.symm) (h4 _)⟩
  by_cases h2 : i = j + 1
  · subst h2
    exact .inr (.inl ⟨rfl, le_antisymm (h.merge_deg (by omega) j e) (h4 _)⟩)
  have h3 : j ≠ i + 1 + 1 := fun x => two i j e x
  have h5 : i ≠ j + 1 + 1 := fun x => two j i e.symm x
  refine .inr (.inr ⟨?_, h1, h2, h3, h5⟩)
  -- the two arcs at `w i` are not adjacent
  have n1 : ¬ T.Adj (r (i + 1)) (r j) := fun a => by
    rcases h.cyc.chord hF a with x | x
    · exact h3 x
    · exact hij (add_right_cancel x)
  have n2 : ¬ T.Adj (r (i + 1)) (r (j + 1)) := fun a => by
    rcases h.cyc.chord hF a with x | x
    · exact h1 (add_right_cancel x)
    · exact h2 (add_right_cancel x)
  have n3 : ¬ T.Adj (r j) (r i) := fun a => by
    rcases h.cyc.chord hF a with x | x
    · exact h2 x
    · exact h1 x
  have n4 : ¬ T.Adj (r (j + 1)) (r i) := fun a => by
    rcases h.cyc.chord hF a with x | x
    · exact h5 x
    · exact hij (add_right_cancel x).symm
  have hi := h.rim i
  have hj := h.rim j
  rw [← e] at hj
  by_contra hlt
  obtain ⟨m, hm⟩ : ∃ m, T.deg (w i) = m := ⟨_, rfl⟩
  have := h4 (w i)
  obtain ⟨c, hc, c0, c1⟩ := exists_cyc (a := r i) (b := r (i + 1)) hm (by perm hi)
  obtain ⟨k, hk⟩ := hc.all (r j) (r (j + 1)) (by perm hj)
  have f := fun k => (hc.face k).rot.adj
  have m45 : m = 4 ∨ m = 5 := by omega
  rcases m45 with rfl | rfl
  · fin_cases k <;> rcases hk with ⟨g1, g2⟩ | ⟨g1, g2⟩
    all_goals
      first
      | exact n1 (by rw [g1, ← c1]; exact f 1)
      | exact n2 (by rw [g2, ← c1]; exact f 1)
      | exact n3 (by rw [g1, ← c0]; exact f 3)
      | exact n4 (by rw [g2, ← c0]; exact f 3)
      | exact hij (h.cyc.inj (by rw [g1, ← c0]; rfl))
      | exact h2 (h.cyc.inj (by rw [g2, ← c0]; rfl))
      | exact h1 (h.cyc.inj (by rw [g1, ← c1]; rfl))
      | exact hij (add_right_cancel (h.cyc.inj (by rw [g2, ← c1]; rfl)))
  · fin_cases k <;> rcases hk with ⟨g1, g2⟩ | ⟨g1, g2⟩
    all_goals
      first
      | exact n1 (by rw [g1, ← c1]; exact f 1)
      | exact n2 (by rw [g2, ← c1]; exact f 1)
      | exact n3 (by rw [g1, ← c0]; exact f 4)
      | exact n4 (by rw [g2, ← c0]; exact f 4)
      | exact hij (h.cyc.inj (by rw [g1, ← c0]; rfl))
      | exact h2 (h.cyc.inj (by rw [g2, ← c0]; rfl))
      | exact h1 (h.cyc.inj (by rw [g1, ← c1]; rfl))
      | exact hij (add_right_cancel (h.cyc.inj (by rw [g2, ← c1]; rfl)))

/-- At a vertex of the link of degree five the two thirds are joined. -/
theorem wedge (h : T.Ring U r w) (hd : 3 ≤ d) (i : ZMod d) (h5 : T.deg (r (i + 1)) = 5) :
    T.Tri (r (i + 1)) (w i) (w (i + 1)) := by
  have k2 := zne i 2 (by omega) (by omega)
  push_cast at k2
  have f1 := h.cyc.face i
  have f2 := h.cyc.face (i + 1)
  obtain ⟨a, b, c, L⟩ := exists_link5 (v := r (i + 1)) (p := r i) (q := U) h5 (by perm f1)
  have nd := L.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  have e : a = r (i + 1 + 1) := by
    have g : T.Tri (r (i + 1)) U (r (i + 1 + 1)) := by perm f2
    rcases L.rot.nb g with e | e
    · exact e.symm
    · exact absurd (by have := h.cyc.inj e; linear_combination this) k2
  subst e
  have e1 := (h.at_rim (i + 1) (x := b) (by perm L.rs)).resolve_left (by tauto)
  have e2 := (h.at_rim i (x := c) (by perm L.tp)).resolve_left (by tauto)
  rw [← e1, ← e2]
  perm L.st

/-- All neighbors of a degree-five vertex of the link. -/
theorem nb5 (h : T.Ring U r w) (hd : 3 ≤ d) (i : ZMod d) (h5 : T.deg (r (i + 1)) = 5) {x : Fin n}
    (hx : T.Adj (r (i + 1)) x) : x = U ∨ x = r i ∨ x = r (i + 1 + 1) ∨ x = w i ∨ x = w (i + 1) := by
  have k2 := zne i 2 (by omega) (by omega)
  push_cast at k2
  have f1 := h.cyc.face i
  have f2 := h.cyc.face (i + 1)
  obtain ⟨a, b, c, L⟩ := exists_link5 (v := r (i + 1)) (p := r i) (q := U) h5 (by perm f1)
  have nd := L.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  have e : a = r (i + 1 + 1) := by
    have g : T.Tri (r (i + 1)) U (r (i + 1 + 1)) := by perm f2
    rcases L.rot.nb g with e | e
    · exact e.symm
    · exact absurd (by have := h.cyc.inj e; linear_combination this) k2
  subst e
  have e1 := (h.at_rim (i + 1) (x := b) (by perm L.rs)).resolve_left (by tauto)
  have e2 := (h.at_rim i (x := c) (by perm L.tp)).resolve_left (by tauto)
  obtain ⟨y, hy⟩ := hx.tri
  have := L.mem hy
  rw [← e1, ← e2]; tauto

/-- All neighbors of a degree-four vertex of the link. -/
theorem nb4 (h : T.Ring U r w) (hd : 3 ≤ d) (i : ZMod d) (h4 : T.deg (r (i + 1)) = 4) {x : Fin n}
    (hx : T.Adj (r (i + 1)) x) : x = U ∨ x = r i ∨ x = r (i + 1 + 1) ∨ x = w i := by
  have k2 := zne i 2 (by omega) (by omega)
  push_cast at k2
  have hne : r i ≠ r (i + 1 + 1) := fun e => k2 (by have := h.cyc.inj e; linear_combination -this)
  have e := h.deg_merge hd i h4
  have f1 := h.cyc.face i
  have f2 := h.cyc.face (i + 1)
  have f3 := h.rim i
  have f4 := h.rim (i + 1)
  rw [e] at f4
  have g1 : T.Tri (r (i + 1)) (r i) U := by perm f1
  have g2 : T.Tri (r (i + 1)) U (r (i + 1 + 1)) := by perm f2
  have g4 : T.Tri (r (i + 1)) (w i) (r i) := by perm f3
  have cl := link_closed4A ({r i, U, r (i + 1 + 1), w i} : Finset (Fin n)) (p := r i) (by simp) g1 (by
    intro x y hxy hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · have := g1.two g4.swap (h.wU i).symm hxy; tauto
    · have := g1.swap.two g2 hne hxy; tauto
    · have := g2.swap.two f4 (h.wU i).symm hxy; tauto
    · have := f4.swap.two g4 hne.symm hxy; tauto)
  obtain ⟨y, hy⟩ := hx.tri
  have := cl x y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

/-- `U`, the link and the thirds at vertices of the link that are not low. -/
def known [NeZero d] (T : SphereTri n) (U : Fin n) (r w : ZMod d → Fin n) : Finset (Fin n) :=
  insert U ((Finset.univ.filter fun i => ¬ T.deg (r i) = 4).image w ∪ Finset.univ.image r)

theorem known_card [NeZero d] (h : T.Ring U r w) (hF : T.Flag) (hd : 6 ≤ d)
    (hw : ∀ i j, w i = w j → i ≠ j → T.deg (r i) = 4 ∨ T.deg (r j) = 4) :
    (known T U r w).card + (Finset.univ.filter fun i => T.deg (r i) = 4).card = 2 * d + 1 := by
  have c1 : (Finset.univ.filter fun i => ¬ T.deg (r i) = 4).card =
      ((Finset.univ.filter fun i => ¬ T.deg (r i) = 4).image w).card := by
    rw [Finset.card_image_of_injOn]
    intro i hi j hj e
    by_contra hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rcases hw i j e hij with h | h
    exacts [hi h, hj h]
  have c2 : (Finset.univ.image r).card = d := by
    rw [Finset.card_image_of_injective _ h.cyc.inj, Finset.card_univ, ZMod.card]
  have c3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod d))) (fun i => T.deg (r i) = 4)
  rw [Finset.card_univ, ZMod.card] at c3
  have dj : Disjoint ((Finset.univ.filter fun i => ¬ T.deg (r i) = 4).image w) (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 hx'
    exact h.w_ne_r hF (by omega) i j e.symm
  have c4 := Finset.card_union_of_disjoint dj
  have hU : U ∉ (Finset.univ.filter fun i => ¬ T.deg (r i) = 4).image w ∪ Finset.univ.image r := by
    rw [Finset.mem_union, not_or]
    constructor
    · intro hx
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 hx
      exact h.wU i e
    · intro hx
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 hx
      exact (h.cyc.adj i).1 e.symm
  have c5 := Finset.card_insert_of_notMem hU
  unfold known
  omega

theorem mem_known [NeZero d] {x : Fin n} (hx : x ∈ known T U r w) :
    x = U ∨ (∃ i, x = r i) ∨ ∃ i, T.deg (r i) ≠ 4 ∧ x = w i := by
  simp only [known, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  rcases hx with h | ⟨i, h1, h2⟩ | ⟨i, h⟩
  · exact .inl h
  · exact .inr (.inr ⟨i, h1, h2.symm⟩)
  · exact .inr (.inl ⟨i, h.symm⟩)

end Ring
end SphereTri
end KeplerHand
