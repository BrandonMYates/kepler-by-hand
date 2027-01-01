module

public import KeplerHand.Ch4A.SmallDisks
public import KeplerHand.Contracts.Ch4AText

/-! Chapter 4, "A pentagon of high vertices" and "Two ways to fill a pentagon" (`High13.tex`).

`C` is the chordless five-cycle of high vertices, all of degree six, `S` and `S'` its two sides, with `r` and
`r'` interior vertices of degree four or five.
* `Pent.edge_side`: every edge of the cycle has one opposite vertex on either side.
* `Pent.small`: a side with at most one four, together with the cycle, is the required set.
* `Leaf`: an interior vertex with one neighbor in its interior graph. `Pent.exists_mid`: the block it
  supports; `Pent.mid_only`: "a vertex inside a block sees only the leaf on that side".
* `Pent.path3`: three interior vertices form a path. `Pent.leaf4`, `Pent.leaf5`: a leaf exists for four and five.
* `Pent.middle4`: the middle of the path, at degree four, supports no edge of the cycle.
* `Pent.clash`: two low leaves with blocks sharing an edge give a high edge with two low opposites.
* `Pent.case35`, `Pent.good35`: sizes three and five. `Pent.case44`: both sides of size four.
* `pentagonGood`: the statement. No hypotheses. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

/-! ### Neighbors in a set -/

theorem k_two_third {A : Finset (Fin n)} {v x y z : Fin n} (h : T.k A v = 2) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (ax : T.Adj v x) (ay : T.Adj v y) (az : T.Adj v z) (hxy : x ≠ y) : z = x ∨ z = y := by
  classical
  by_contra hcon
  push Not at hcon
  rw [k_eq_card] at h
  have : ({x, y, z} : Finset (Fin n)).card ≤ 2 := by
    rw [← h]; refine card_le_card fun w hw => ?_
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [*]
  rw [card_eq_three.2 ⟨x, y, z, hxy, hcon.1.symm, hcon.2.symm, rfl⟩] at this
  omega

theorem k_one {A : Finset (Fin n)} {v : Fin n} (h : T.k A v = 1) :
    ∃ s ∈ A, T.Adj v s ∧ ∀ x ∈ A, T.Adj v x → x = s := by
  classical
  rw [k_eq_card] at h
  obtain ⟨s, hs⟩ := card_eq_one.1 h
  have : s ∈ A.filter (T.Adj v) := by rw [hs]; simp
  rw [mem_filter] at this
  refine ⟨s, this.1, this.2, fun x hx hv => ?_⟩
  have : x ∈ A.filter (T.Adj v) := mem_filter.2 ⟨hx, hv⟩
  rw [hs] at this; simpa using this

theorem k_eq_one {A : Finset (Fin n)} {v s : Fin n} (hs : s ∈ A) (hv : T.Adj v s)
    (h : ∀ x ∈ A, T.Adj v x → x = s) : T.k A v = 1 := by
  classical
  rw [k_eq_card, card_eq_one]
  refine ⟨s, ?_⟩
  ext x; simp only [mem_filter, mem_singleton]
  exact ⟨fun hx => h x hx.1 hx.2, by rintro rfl; exact ⟨hs, hv⟩⟩

theorem k_full {A : Finset (Fin n)} {v : Fin n} (h : A.card ≤ T.k A v) : ∀ x ∈ A, T.Adj v x := by
  classical
  rw [k_eq_card] at h
  have := eq_of_subset_of_card_le (filter_subset (T.Adj v) A) h
  intro x hx; rw [← this] at hx; exact (mem_filter.1 hx).2

/-- three opposite vertices of one edge -/
theorem Tri.no_three {a b x y z : Fin n} (hx : T.Tri a b x) (hy : T.Tri a b y) (hz : T.Tri a b z)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : False := by
  rcases hx.two hy h1 hz with h | h
  exacts [h2 h.symm, h3 h.symm]

/-- a cycle of three in the link is the link -/
theorem deg_three_of {v x y z : Fin n} (h1 : T.Tri v x y) (h2 : T.Tri v y z) (h3 : T.Tri v z x) :
    T.deg v ≤ 3 := by
  have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne
  have cl := link_closed4A ({x, y, z} : Finset (Fin n)) (p := x) (by simp) h1 (by
    intro a b hab ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · have := h1.two h3.swap n2.2.1 hab; tauto
    · have := h1.swap.two h2 n3.2.1.symm hab; tauto
    · have := h3.two h2.swap n1.2.1 hab; tauto)
  refine deg_le_of [(x, y), (y, z), (z, x)] fun a b hab => ?_
  have ca := cl a b hab
  have cb := cl b a hab.swap
  have := hab.ne
  simp only [mem_insert, mem_singleton] at ca cb
  rcases ca with rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl <;> simp at * 

/-- a cycle of four in the link is the link -/
theorem deg_four_of {v x y z w : Fin n} (h1 : T.Tri v x y) (h2 : T.Tri v y z) (h3 : T.Tri v z w)
    (h4 : T.Tri v w x) (hxz : x ≠ z) (hyw : y ≠ w) : T.deg v ≤ 4 := by
  have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne; have n4 := h4.ne
  have cl := link_closed4A ({x, y, z, w} : Finset (Fin n)) (p := x) (by simp) h1 (by
    intro a b hab ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · have := h1.two h4.swap hyw hab; tauto
    · have := h1.swap.two h2 hxz hab; tauto
    · have := h2.swap.two h3 hyw hab; tauto
    · have := h3.swap.two h4 hxz.symm hab; tauto)
  refine deg_le_of [(x, y), (y, z), (z, w), (w, x)] fun a b hab => ?_
  have ca := cl a b hab
  have cb := cl b a hab.swap
  have e1 : ¬ T.Tri v x z := fun h => h1.no_three h4.swap h hyw n2.2.1 n3.2.1.symm
  have e2 : ¬ T.Tri v y w := fun h => h1.swap.no_three h2 h hxz n4.2.1.symm n3.2.1
  have := hab.ne
  simp only [mem_insert, mem_singleton] at ca cb
  rcases ca with rfl | rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl this.2.1
    | exact absurd hab e1
    | exact absurd hab.swap e1
    | exact absurd hab e2
    | exact absurd hab.swap e2
    | simp

/-- in a flag triangulation a vertex joined to a whole face lies in a tetrahedron -/
theorem Flag.deg_three (hF : T.Flag) {v x y z : Fin n} (h1 : T.Adj v x) (h2 : T.Adj v y)
    (h3 : T.Adj v z) (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : T.Adj x z) : T.deg v ≤ 3 :=
  deg_three_of (hF v x y h1 hxy h2) (hF v y z h2 hyz h3) (hF v z x h3 hxz.symm h1)

/-! ### The cycle and its two sides -/

/-- The data of "Two ways to fill a pentagon". The last field: no high edge has two low opposites. -/
structure Pent (T : SphereTri n) (C S S' : Finset (Fin n)) : Prop where
  flag : T.Flag
  side : T.Side S
  side' : T.Side S'
  cover : ∀ x, x ∈ C ∨ x ∈ S ∨ x ∈ S'
  disj : ∀ x ∈ S, x ∉ S'
  offC : ∀ x ∈ C, x ∉ S ∧ x ∉ S'
  nadj : ∀ a ∈ S, ∀ b ∈ S', ¬ T.Adj a b
  see : ∀ c ∈ C, ∃ a ∈ S, T.Adj c a
  see' : ∀ c ∈ C, ∃ a ∈ S', T.Adj c a
  two : ∀ c ∈ C, T.k C c = 2
  noTri : ∀ a b c, a ∈ C → b ∈ C → c ∈ C → ¬ T.Tri a b c
  y : T.facesMeet S 1 = 5
  y' : T.facesMeet S' 1 = 5
  card : C.card = 5
  six : ∀ c ∈ C, T.deg c = 6
  low : ∀ x ∉ C, T.deg x = 4 ∨ T.deg x = 5
  edge : ∀ a b c d, T.Tri a b c → T.Tri a b d → c ≠ d → 6 ≤ T.deg a → 6 ≤ T.deg b →
    5 ≤ T.deg c ∨ 5 ≤ T.deg d

namespace Pent
variable {C S S' : Finset (Fin n)}

theorem symm (h : T.Pent C S S') : T.Pent C S' S :=
  ⟨h.flag, h.side', h.side, fun x => (h.cover x).imp_right Or.symm, fun x hx hx' => h.disj x hx' hx,
    fun x hx => (h.offC x hx).symm, fun a ha b hb hab => h.nadj b hb a ha hab.symm, h.see', h.see,
    h.two, h.noTri, h.y', h.y, h.card, h.six, h.low, h.edge⟩

theorem nbr (h : T.Pent C S S') {a x : Fin n} (ha : a ∈ S) (hx : T.Adj a x) : x ∈ S ∨ x ∈ C := by
  rcases h.cover x with h1 | h1 | h1
  · exact .inr h1
  · exact .inl h1
  · exact absurd hx (h.nadj a ha x h1)

theorem nC (h : T.Pent C S S') {a : Fin n} (ha : a ∈ S) : a ∉ C := fun hc => (h.offC a hc).1 ha

/-- An edge of the cycle has an opposite vertex in `S`. -/
theorem edge_side (h : T.Pent C S S') {c c' : Fin n} (hc : c ∈ C) (hc' : c' ∈ C) (hcc : T.Adj c c') :
    ∃ a ∈ S, T.Tri c c' a := by
  by_contra hno
  push Not at hno
  -- two faces at `c` with one corner in `S`
  obtain ⟨s0, hs0, hcs0⟩ := h.see c hc
  have hw := T.one_le_w S c (T.k_pos.2 ⟨s0, hs0, hcs0⟩) (rim_k_lt_deg (h.offC c' hc').1 hcc)
  have h2 := T.cnt_out S c (h.offC c hc).1
  have key : ∀ f ∈ T.faces.filter (fun f => c ∈ f ∧ (f ∩ S).card = 1), ∃ s ∈ S, ∃ z ∈ C, z ≠ c' ∧
      T.Tri c z s ∧ f = {c, z, s} := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨hfT, hcf, h1⟩ := hf
    obtain ⟨s, hs⟩ := card_eq_one.1 h1
    have hs' : s ∈ f ∩ S := by rw [hs]; simp
    rw [mem_inter] at hs'
    have hsc : s ≠ c := by rintro rfl; exact (h.offC s hc).1 hs'.2
    obtain ⟨z, hzc, hzs, rfl⟩ := T.face_eq_of_mem hfT hcf hs'.1 hsc
    have t1 : T.Tri c s z := hfT
    have hz : z ∈ C := by
      refine (h.nbr hs'.2 t1.rot.adj).resolve_left fun hz => hzs ?_
      have : z ∈ ({c, s, z} : Finset (Fin n)) ∩ S := mem_inter.2 ⟨by simp, hz⟩
      rw [hs] at this; simpa using this
    refine ⟨s, hs'.2, z, hz, ?_, t1.swap, by rw [pair_comm]⟩
    rintro rfl
    exact hno s hs'.2 t1.swap
  have h3 : 1 < (T.faces.filter (fun f => c ∈ f ∧ (f ∩ S).card = 1)).card := by
    have : T.cnt S 1 c = (T.faces.filter (fun f => c ∈ f ∧ (f ∩ S).card = 1)).card := rfl
    omega
  obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 h3
  obtain ⟨s, hs, z, hz, hzc, t1, e1⟩ := key f hf
  obtain ⟨s1, hs1, z1, hz1, hzc1, t2, e2⟩ := key g hg
  have hzz : z1 = z := (k_two_third (h.two c hc) hc' hz hz1 hcc t1.adj t2.adj hzc.symm).resolve_left hzc1
  subst hzz
  have hss : s ≠ s1 := by rintro rfl; exact hfg (e1.trans e2.symm)
  obtain ⟨d, hd⟩ := hcc.tri
  have cl := link_closed4A (insert z1 S) (p := z1) (by simp) t1 (by
    intro a b hab ha
    rw [mem_insert] at ha ⊢
    rcases ha with rfl | ha
    · rcases t1.two t2 hss hab with rfl | rfl <;> exact .inr (by assumption)
    · rcases h.nbr ha hab.rot.adj with h4 | h4
      · exact .inr h4
      · rcases k_two_third (h.two c hc) hc' hz h4 hcc t1.adj hab.swap.adj hzc.symm with rfl | rfl
        · exact absurd hab.swap (hno a ha)
        · exact .inl rfl) c' d hd
  rw [mem_insert] at cl
  exact cl.elim (fun e => hzc e.symm) (h.offC c' hc').1

/-- All opposite vertices in `S` of an edge of the cycle agree. -/
theorem edge_unique (h : T.Pent C S S') {c c' a b : Fin n} (hc : c ∈ C) (hc' : c' ∈ C)
    (ha : a ∈ S) (hb : b ∈ S) (h1 : T.Tri c c' a) (h2 : T.Tri c c' b) : a = b := by
  obtain ⟨x, hx, h3⟩ := h.symm.edge_side hc hc' h1.adj
  by_contra hab
  exact h1.no_three h2 h3 hab (fun e => h.disj a ha (e ▸ hx)) (fun e => h.disj b hb (e ▸ hx))

/-! ### The set in the case of a side with at most one four -/

theorem goodSum (h : T.Pent C S S') {A : Finset (Fin n)} (hA : ∀ x ∈ A, x ∉ C) :
    ∑ v ∈ C ∪ A, T.deg v = 30 + ∑ v ∈ A, T.deg v ∧ (C ∪ A).card = 5 + A.card := by
  have hd : Disjoint C A := disjoint_right.2 hA
  rw [sum_union hd, card_union_of_disjoint hd, h.card, sum_congr rfl h.six, sum_const, h.card]
  exact ⟨rfl, rfl⟩

theorem supported_all (h : T.Pent C S S') : ∀ a ∈ C ∪ S, ∀ b ∈ C ∪ S, T.Adj a b →
    ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧ f ⊆ C ∪ S := by
  have key : ∀ a ∈ S, ∀ b ∈ C ∪ S, T.Adj a b → ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧ f ⊆ C ∪ S := by
    intro a ha b _ hab
    obtain ⟨d, hd⟩ := hab.tri
    refine ⟨_, hd, by simp, by simp, fun x hx => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_union]
    rcases hx with rfl | rfl | rfl
    exacts [.inr ha, (h.nbr ha hab).symm, (h.nbr ha hd.swap.adj).symm]
  intro a ha b hb hab
  rcases mem_union.1 ha with ha' | ha'
  · rcases mem_union.1 hb with hb' | hb'
    · obtain ⟨s, hs, t⟩ := h.edge_side ha' hb' hab
      refine ⟨_, t, by simp, by simp, fun x hx => ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [ha, hb, mem_union_right _ hs]
    · obtain ⟨f, h1, h2, h3, h4⟩ := key b hb' a ha hab.symm
      exact ⟨f, h1, h3, h2, h4⟩
  · exact key a ha' b hb hab

/-! ### Leaves -/

/-- an interior vertex with the only interior neighbor `s` -/
def Leaf (T : SphereTri n) (S : Finset (Fin n)) (l s : Fin n) : Prop :=
  l ∈ S ∧ s ∈ S ∧ T.Adj l s ∧ ∀ x ∈ S, T.Adj l x → x = s

/-- `m` is inside the block of `l`, between `p` and `q` -/
def Mid (T : SphereTri n) (C : Finset (Fin n)) (l p m q : Fin n) : Prop :=
  p ∈ C ∧ m ∈ C ∧ q ∈ C ∧ p ≠ q ∧ T.Tri l p m ∧ T.Tri l m q

/-- the edge from a leaf to the cycle is on a face with an edge of the cycle -/
theorem leaf_edge (h : T.Pent C S S') {l s p : Fin n} (hl : Leaf T S l s) (hp : T.Adj l p) :
    ∃ q ∈ C, T.Tri l p q := by
  obtain ⟨x, hx⟩ := hp.tri
  obtain ⟨y, hyx, hy, -⟩ := hx.other
  rcases h.nbr hl.1 hx.swap.adj with h1 | h1
  · rcases h.nbr hl.1 hy.swap.adj with h2 | h2
    · exact absurd ((hl.2.2.2 y h2 hy.swap.adj).trans (hl.2.2.2 x h1 hx.swap.adj).symm) hyx
    · exact ⟨y, h2, hy⟩
  · exact ⟨x, h1, hx⟩

theorem exists_mid (h : T.Pent C S S') {l s : Fin n} (hl : Leaf T S l s) (h4 : 4 ≤ T.deg l) :
    ∃ p m q, Mid T C l p m q ∧ (5 ≤ T.deg l → ∃ q', Mid T C l m q q') := by
  obtain ⟨p, hp⟩ := hl.2.2.1.tri
  have inC : ∀ x, T.Adj l x → x ≠ s → x ∈ C := fun x hx hxs =>
    (h.nbr hl.1 hx).resolve_left fun hS => hxs (hl.2.2.2 x hS hx)
  have hpC := inC p hp.swap.adj hp.ne.2.1.symm
  obtain ⟨m, hms, hm, -⟩ := hp.swap.other
  have hmC := inC m hm.swap.adj hms
  obtain ⟨q, hqp, hq, -⟩ := hm.swap.other
  have hqs : q ≠ s := by
    rintro rfl
    have := deg_three_of hp hm hq; omega
  have hqC := inC q hq.swap.adj hqs
  refine ⟨p, m, q, ⟨hpC, hmC, hqC, hqp.symm, hm, hq⟩, fun h5 => ?_⟩
  obtain ⟨q', hqm, hq', -⟩ := hq.swap.other
  have hqs' : q' ≠ s := by
    rintro rfl
    have := deg_four_of hp hm hq hq' hms.symm hqp.symm; omega
  exact ⟨q', hmC, hqC, inC q' hq'.swap.adj hqs', hqm.symm, hq, hq'⟩

/-- "A vertex inside a block sees only the leaf on that side." -/
theorem mid_only (h : T.Pent C S S') {l p m q : Fin n} (hl : l ∈ S) (hm : Mid T C l p m q) :
    ∀ x ∈ S, T.Adj m x → x = l := by
  obtain ⟨hp, hmC, hq, hpq, t1, t2⟩ := hm
  intro x hx hmx
  by_contra hxl
  obtain ⟨d, hd⟩ := hmx.tri
  have cl := link_closed4A (S.erase l) (p := x) (mem_erase.2 ⟨hxl, hx⟩) hd (by
    intro a b hab ha
    rw [mem_erase] at ha ⊢
    rcases h.nbr ha.2 hab.rot.adj with h1 | h1
    · refine ⟨?_, h1⟩
      rintro rfl
      rcases t1.swap.two t2 hpq hab.rot.rot with e | e
      · exact h.nC ha.2 (e ▸ hp)
      · exact h.nC ha.2 (e ▸ hq)
    · exfalso
      rcases k_two_third (h.two m hmC) hp hq h1 t1.rot.rot.swap.adj t2.rot.adj hab.swap.adj hpq with rfl | rfl
      · exact ha.1 (h.edge_unique hmC hp ha.2 hl hab.swap t1.rot.rot.swap)
      · exact ha.1 (h.edge_unique hmC hq ha.2 hl hab.swap t2.rot)) l p t1.rot.rot
  exact (mem_erase.1 cl).1 rfl

/-- the inside of a block sees all but one of its interior neighbors on the other side -/
theorem mid_k (h : T.Pent C S S') {l p m q : Fin n} (hl : l ∈ S) (hm : Mid T C l p m q) :
    T.k S' m = 3 := by
  have h1 : T.k S m = 1 := k_eq_one hl hm.2.2.2.2.1.rot.rot.adj (h.mid_only hl hm)
  have h2 := h.two m hm.2.1
  have h3 := h.six m hm.2.1
  have d1 : Disjoint C S := disjoint_left.2 fun x hx => (h.offC x hx).1
  have d2 : Disjoint (C ∪ S) S' := disjoint_left.2 fun x hx => by
    rcases mem_union.1 hx with hx | hx
    exacts [(h.offC x hx).2, h.disj x hx]
  have h4 : C ∪ S ∪ S' = univ := by
    ext x; have := h.cover x; simp only [mem_union, mem_univ, iff_true]; tauto
  have h5 := T.k_union _ _ m d2
  rw [h4, k_univ, T.k_union _ _ m d1] at h5
  omega

/-- A leaf of degree five has two middles in its block, both joined to all but one of the vertices
opposite: impossible when there are at most four of these. -/
theorem leaf_low (h : T.Pent C S S') (h' : S'.card ≤ 4) {l s : Fin n} (hl : Leaf T S l s) : T.deg l = 4 := by
  classical
  rcases h.low l (h.nC hl.1) with h4 | h5
  · exact h4
  exfalso
  obtain ⟨p, m, q, h1, h2⟩ := h.exists_mid hl (by omega)
  obtain ⟨q', h2⟩ := h2 (by omega)
  have k1 := h.mid_k hl.1 h1
  have k2 := h.mid_k hl.1 h2
  replace k1 : (S'.filter (T.Adj m)).card = 3 := by rw [← k1]; exact (T.k_eq_card S' m).symm
  replace k2 : (S'.filter (T.Adj q)).card = 3 := by rw [← k2]; exact (T.k_eq_card S' q).symm
  have h3 : 1 < ((S'.filter (T.Adj m)) ∩ (S'.filter (T.Adj q))).card := by
    have e1 := card_union_add_card_inter (S'.filter (T.Adj m)) (S'.filter (T.Adj q))
    have e2 := card_le_card (union_subset (filter_subset (T.Adj m) S') (filter_subset (T.Adj q) S'))
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h3
  simp only [mem_inter, mem_filter] at hx hy
  have a := h1.2.2.2.2.2.rot
  have := h.symm.edge_unique h1.2.1 h1.2.2.1 hx.1.1 hy.1.1
    (h.flag m q x a.adj hx.2.2 hx.1.2) (h.flag m q y a.adj hy.2.2 hy.1.2)
  exact hxy this

/-- Two low leaves whose blocks share an edge. -/
theorem clash (h : T.Pent C S S') {l s p m q l' s' : Fin n} (hl : Leaf T S l s) (hm : Mid T C l p m q)
    (hl' : Leaf T S' l' s') (hml : T.Adj m l') (h4 : T.deg l = 4) (h4' : T.deg l' = 4) : False := by
  obtain ⟨c, hc, t⟩ := h.symm.leaf_edge hl' hml.symm
  have t1 : T.Tri m c l' := t.rot
  obtain ⟨a, ha, t2⟩ := h.edge_side hm.2.1 hc t1.adj
  have := h.mid_only hl.1 hm a ha t2.swap.adj
  subst this
  have := h.edge m c a l' t2 t1 (fun e => h.disj a ha (e ▸ hl'.1)) (h.six m hm.2.1).ge (h.six c hc).ge
  omega

/-! ### Counts on a side -/

/-- (A1): `t = 2r - 2 - δ`, and `r - 1 - δ` interior faces -/
theorem count (h : T.Pent C S S') : T.facesMeet S 3 + T.dfc S + 1 = S.card ∧
    ∑ v ∈ S, T.k S v + 2 * T.dfc S + 4 = 4 * S.card := by
  have h1 := h.side.count eulerSides
  have h2 := h.side.edges eulerSides
  have h3 := T.sum_k S
  have h4 : ∑ v ∈ S, T.deg v + T.dfc S = 5 * S.card := by
    unfold dfc
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
    exact sum_eq_card_nsmul fun v hv => by have := h.low v (h.nC hv); omega
  have := h.y
  omega

theorem exists_face (S : Finset (Fin n)) (h : 0 < T.facesMeet S 3) : ∃ f ∈ T.faces, f ⊆ S := by
  obtain ⟨f, hf⟩ := card_pos.1 h
  obtain ⟨hf, h3⟩ := mem_filter.1 hf
  exact ⟨f, hf, inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left
    (by rw [h3, T.card_face f hf]))⟩

theorem face_k {f : Finset (Fin n)} (hf : f ∈ T.faces) : ∑ v ∈ f, T.k f v = 6 := by
  classical
  rw [show 6 = f.card • 2 by rw [T.card_face f hf]; rfl]
  refine sum_eq_card_nsmul fun v hv => ?_
  rw [k_eq_card]
  have : f.filter (T.Adj v) = f.erase v := by
    ext x; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.1.symm, h.1⟩, fun h => ⟨h.2, adj_of_face hf hv h.2 h.1.symm⟩⟩
  rw [this, card_erase_of_mem hv, T.card_face f hf]

theorem leaf_of_k (h : T.k S l = 1) (hl : l ∈ S) : ∃ s, Leaf T S l s := by
  obtain ⟨s, h1, h2, h3⟩ := k_one h
  exact ⟨s, hl, h1, h2, h3⟩

/-- Four vertices: a triangle with a leaf. -/
theorem leaf4 (h : T.Pent C S S') (hc : S.card = 4) (hd : T.dfc S = 2) :
    ∃ l s f, Leaf T S l s ∧ f ∈ T.faces ∧ f ⊆ S ∧ l ∉ f ∧ insert l f = S := by
  obtain ⟨h1, h2⟩ := h.count
  obtain ⟨f, hf, hfS⟩ := exists_face (T := T) S (by omega)
  have h3 : (S \ f).card = 1 := by rw [card_sdiff_of_subset hfS, T.card_face f hf]; omega
  obtain ⟨l, hl⟩ := card_eq_one.1 h3
  have hl' : l ∈ S \ f := by rw [hl]; simp
  rw [mem_sdiff] at hl'
  have h4 := sum_k_split (T := T) (disjoint_sdiff (s := f) (t := S)) (union_sdiff_of_subset hfS)
  have h5 : S = f ∪ {l} := by rw [← hl, union_sdiff_of_subset hfS]
  have h6 : T.k {l} l = 0 := T.k_zero.2 fun a ha hh => by rw [mem_singleton] at ha; exact hh.1 ha.symm
  have h7 : T.k S l = T.k f l + T.k {l} l := by
    conv_lhs => rw [h5]
    exact T.k_union _ _ l (disjoint_singleton_right.2 hl'.2)
  rw [hl, face_k hf, sum_singleton, sum_singleton] at h4
  obtain ⟨s, hs⟩ := leaf_of_k (T := T) (S := S) (l := l) (by omega) hl'.1
  exact ⟨l, s, f, hs, hf, hfS, hl'.2, by rw [h5, union_comm]; rfl⟩

theorem k_ge {A B : Finset (Fin n)} {v : Fin n} (hB : B ⊆ A) (h : ∀ b ∈ B, T.Adj v b) : B.card ≤ T.k A v := by
  classical
  rw [k_eq_card]
  exact card_le_card fun x hx => mem_filter.2 ⟨hB hx, h x hx⟩

/-- Five vertices with two interior faces: these share an edge, and the fifth vertex is a leaf. -/
theorem leaf5 (h : T.Pent C S S') (hc : S.card = 5) (hd : T.dfc S = 2) : ∃ l s, Leaf T S l s := by
  obtain ⟨h1, h2⟩ := h.count
  have h3 : 1 < (T.faces.filter fun f => (f ∩ S).card = 3).card := by
    have : T.facesMeet S 3 = (T.faces.filter fun f => (f ∩ S).card = 3).card := rfl
    omega
  obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 h3
  have sub : ∀ f ∈ T.faces.filter (fun f => (f ∩ S).card = 3), f ∈ T.faces ∧ f ⊆ S := fun f hf => by
    obtain ⟨hf, h3⟩ := mem_filter.1 hf
    exact ⟨hf, inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left
      (by rw [h3, T.card_face f hf]))⟩
  obtain ⟨hf, hfS⟩ := sub f hf
  obtain ⟨hg, hgS⟩ := sub g hg
  have cf := T.card_face f hf
  have cg := T.card_face g hg
  have e1 := card_union_add_card_inter f g
  have e2 := card_le_card (union_subset hfS hgS)
  have e3 : (f ∩ g).card < 3 := by
    by_contra hcon
    have a1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := f) (s₂ := g)) (by omega)
    have a2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := f) (s₂ := g)) (by omega)
    exact hfg (a1.symm.trans a2)
  have adjf : ∀ {x y}, x ∈ f → y ∈ f → x ≠ y → T.Adj x y := fun h1 h2 h3 => adj_of_face hf h1 h2 h3
  have adjg : ∀ {x y}, x ∈ g → y ∈ g → x ≠ y → T.Adj x y := fun h1 h2 h3 => adj_of_face hg h1 h2 h3
  by_cases h12 : (f ∩ g).card = 2
  · -- a common edge
    have hU : (f ∪ g) ⊆ S := union_subset hfS hgS
    have cU : (f ∪ g).card = 4 := by omega
    have h10 : 10 ≤ ∑ v ∈ f ∪ g, T.k (f ∪ g) v := by
      have b1 : ∀ v ∈ f ∪ g, 2 + (if v ∈ f ∩ g then 1 else 0) ≤ T.k (f ∪ g) v := by
        intro v hv
        by_cases hv' : v ∈ f ∩ g
        · rw [ite_eq_left hv']
          change 3 ≤ _
          have : ((f ∪ g).erase v).card = 3 := by rw [card_erase_of_mem hv, cU]
          rw [← this]
          refine k_ge (erase_subset _ _) fun b hb => ?_
          rw [mem_erase, mem_union] at hb
          rw [mem_inter] at hv'
          rcases hb.2 with hb' | hb'
          exacts [adjf hv'.1 hb' hb.1.symm, adjg hv'.2 hb' hb.1.symm]
        · rw [ite_eq_right hv']
          rcases mem_union.1 hv with hv1 | hv1
          · have : (f.erase v).card = 2 := by rw [card_erase_of_mem hv1, cf]
            rw [add_zero, ← this]
            exact k_ge ((erase_subset _ _).trans subset_union_left) fun b hb =>
              adjf hv1 (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
          · have : (g.erase v).card = 2 := by rw [card_erase_of_mem hv1, cg]
            rw [add_zero, ← this]
            exact k_ge ((erase_subset _ _).trans subset_union_right) fun b hb =>
              adjg hv1 (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      refine le_trans (le_of_eq ?_) (sum_le_sum b1)
      rw [sum_add_distrib, sum_const, cU, ← sum_filter, sum_const, filter_mem_eq_inter,
        inter_eq_right.2 (inter_subset_left.trans subset_union_left), h12]; rfl
    have h5 : (S \ (f ∪ g)).card = 1 := by rw [card_sdiff_of_subset hU]; omega
    obtain ⟨l, hl⟩ := card_eq_one.1 h5
    have hl' : l ∈ S \ (f ∪ g) := by rw [hl]; simp
    rw [mem_sdiff] at hl'
    have h4 := sum_k_split (T := T) (disjoint_sdiff (s := f ∪ g) (t := S)) (union_sdiff_of_subset hU)
    have h5 : S = (f ∪ g) ∪ {l} := by rw [← hl, union_sdiff_of_subset hU]
    have h6 : T.k {l} l = 0 := T.k_zero.2 fun a ha hh => by rw [mem_singleton] at ha; exact hh.1 ha.symm
    have h7 : T.k S l = T.k (f ∪ g) l + T.k {l} l := by
      conv_lhs => rw [h5]
      exact T.k_union _ _ l (disjoint_singleton_right.2 hl'.2)
    rw [hl, sum_singleton, sum_singleton] at h4
    have h8 := h.side.1.k_pos (by omega) hl'.1
    obtain ⟨s, hs⟩ := leaf_of_k (T := T) (S := S) (l := l) (by omega) hl'.1
    exact ⟨l, s, hs⟩
  · -- a common vertex: it would see four internal and at least two boundary neighbors
    exfalso
    have h11 : (f ∩ g).card = 1 := by omega
    obtain ⟨o, ho⟩ := card_eq_one.1 h11
    have ho' : o ∈ f ∩ g := by rw [ho]; simp
    rw [mem_inter] at ho'
    have hU : f ∪ g = S := eq_of_subset_of_card_le (union_subset hfS hgS) (by omega)
    have hoS := hfS ho'.1
    have k4 : 4 ≤ T.k S o := by
      have : (S.erase o).card = 4 := by rw [card_erase_of_mem hoS, hc]
      rw [← this]
      refine k_ge (erase_subset _ _) fun b hb => ?_
      rw [mem_erase, ← hU, mem_union] at hb
      rcases hb.2 with hb' | hb'
      exacts [adjf ho'.1 hb' hb.1.symm, adjg ho'.2 hb' hb.1.symm]
    have q2 : T.q S o ≤ T.facesMeet S 3 := by
      rw [← T.cnt_three S o hoS]
      exact card_le_card fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
    have w1 := T.k_eq S o
    have w2 := T.k_eq Sᶜ o
    have w3 := T.w_compl S o
    have w4 := T.k_compl S o
    have := h.low o (h.nC hoS)
    omega

/-- Three vertices: a path. -/
theorem path3 (h : T.Pent C S S') (hc : S.card = 3) (hd : T.dfc S = 2) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {b, a, c} ∧ Leaf T S a b ∧ Leaf T S c b := by
  obtain ⟨-, h2⟩ := h.count
  have pos : ∀ v ∈ S, 0 < T.k S v := fun v hv => h.side.1.k_pos (by omega) hv
  obtain ⟨b, hb, hb2⟩ : ∃ b ∈ S, 2 ≤ T.k S b := by
    by_contra hcon
    push Not at hcon
    have := sum_le_card_nsmul S (fun v => T.k S v) 1 fun v hv => by have := hcon v hv; omega
    rw [smul_eq_mul] at this; omega
  have he : (S.erase b).card = 2 := by rw [card_erase_of_mem hb, hc]
  obtain ⟨a, c, hac, hS⟩ := card_eq_two.1 he
  have ha : a ∈ S.erase b := by rw [hS]; simp
  have hc' : c ∈ S.erase b := by rw [hS]; simp
  have hSS : S = {b, a, c} := by rw [← insert_erase hb, hS]
  rw [mem_erase] at ha hc'
  have hk : T.k (S.erase b) b = T.k S b := by
    classical
    rw [k_eq_card, k_eq_card]; congr 1; ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2⟩⟩
  have full := k_full (T := T) (A := S.erase b) (v := b) (by omega)
  have hsum : ∑ v ∈ S, T.k S v = T.k S b + (T.k S a + T.k S c) := by
    rw [← add_sum_erase S _ hb, hS, sum_pair hac]
  have p1 := pos a ha.2
  have p2 := pos c hc'.2
  have lf : ∀ x ∈ S, x ≠ b → T.k S x = 1 → Leaf T S x b := by
    intro x hx hxb h1
    obtain ⟨s, hs⟩ := leaf_of_k (T := T) h1 hx
    have hxb' : T.Adj x b := (full x (mem_erase.2 ⟨hxb, hx⟩)).symm
    have := hs.2.2.2 b hb hxb'
    rwa [← this] at hs
  exact ⟨a, b, c, ha.1, hac, hc'.1.symm, hSS, lf a ha.2 ha.1 (by omega), lf c hc'.2 hc'.1 (by omega)⟩

/-- The middle of the path supports no edge of the cycle when it has degree four. -/
theorem middle4 (h : T.Pent C S S') {a b c : Fin n} (hac : a ≠ c) (hS : S = {b, a, c})
    (ha : Leaf T S a b) (hc : Leaf T S c b) (h4 : T.deg b = 4) {p q : Fin n} (hp : p ∈ C) (hq : q ∈ C) :
    ¬ T.Tri b p q := by
  intro t
  have hb : b ∈ S := ha.2.1
  have nac : ¬ T.Adj a c := fun e => hc.2.2.1.1 (ha.2.2.2 c hc.1 e)
  have k2 : T.k S b = 2 := by
    classical
    rw [k_eq_card, ← card_pair hac]; congr 1; ext x
    rw [mem_filter, hS]; simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · exact absurd rfl h2.1
      · exact h1
    · rintro (rfl | rfl)
      exacts [⟨by simp, ha.2.2.1.symm⟩, ⟨by simp, hc.2.2.1.symm⟩]
  have kC : T.k C b = 2 := by
    have d1 : Disjoint S C := disjoint_left.2 fun x hx => h.nC hx
    have e0 : T.k S' b = 0 := T.k_zero.2 fun x hx => h.nadj b hb x hx
    have d2 : Disjoint (S ∪ C) S' := disjoint_left.2 fun x hx => by
      rcases mem_union.1 hx with hx | hx
      exacts [h.disj x hx, (h.offC x hx).2]
    have hU : S ∪ C ∪ S' = univ := by
      ext x; have := h.cover x; simp only [mem_union, mem_univ, iff_true]; tauto
    have h5 := T.k_union _ _ b d2
    rw [hU, k_univ, T.k_union _ _ b d1] at h5
    omega
  -- the other opposite vertex of `b p` is `a` or `c`
  have key : ∀ x y : Fin n, x ∈ C → y ∈ C → T.Tri b x y → ∃ z, (z = a ∨ z = c) ∧ T.Tri b x z := by
    intro x y hx hy t
    obtain ⟨z, hzy, hz, -⟩ := t.other
    refine ⟨z, ?_, hz⟩
    rcases h.nbr hb hz.swap.adj with h1 | h1
    · rw [hS] at h1; simp only [mem_insert, mem_singleton] at h1
      exact h1.resolve_left hz.ne.2.2.symm
    · rcases k_two_third kC hx hy h1 t.adj t.swap.adj hz.swap.adj t.ne.2.1 with e | e
      · exact absurd e.symm hz.ne.2.1
      · exact absurd e hzy
  obtain ⟨z, hz, t1⟩ := key p q hp hq t
  obtain ⟨z', hz', t2⟩ := key q p hq hp t.swap
  by_cases e : z = z'
  · subst e
    have := deg_three_of t t2 t1.swap; omega
  -- the edge from `b` to `z`
  have zS : z ∈ S := by rw [hS]; rcases hz with rfl | rfl <;> simp
  have hzz : ¬ T.Adj z z' := by
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    exacts [absurd rfl e, nac, fun e => nac e.symm, absurd rfl e]
  obtain ⟨d, hdp, t3, -⟩ := t1.swap.other
  rcases h.nbr hb t3.swap.adj with h1 | h1
  · have : d = z' := by
      rw [hS] at h1; simp only [mem_insert, mem_singleton] at h1
      have h1 := h1.resolve_left t3.ne.2.2.symm
      have := t3.ne.2.1
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> tauto
    subst this
    exact hzz t3.rot.adj
  · rcases k_two_third kC hp hq h1 t.adj t.swap.adj t3.swap.adj t.ne.2.1 with r | r
    · exact hdp r
    · subst r
      exact t.swap.no_three t2 t3.swap (fun r => h.nC (S := S) (a := p) (by
        rw [r, hS]; rcases hz' with rfl | rfl <;> simp) hp) t1.ne.2.1 (Ne.symm e)

theorem supported_leaves (h : T.Pent C S S') {a b c : Fin n} (hac : a ≠ c) (hS : S = {b, a, c})
    (ha : Leaf T S a b) (hc : Leaf T S c b) (h4 : T.deg b = 4) :
    ∀ x ∈ C ∪ {a, c}, ∀ y ∈ C ∪ {a, c}, T.Adj x y → ∃ f ∈ T.faces, x ∈ f ∧ y ∈ f ∧ f ⊆ C ∪ {a, c} := by
  have nac : ¬ T.Adj a c := fun e => hc.2.2.1.1 (ha.2.2.2 c hc.1 e)
  have key : ∀ x, (x = a ∨ x = c) → ∀ y ∈ C, T.Adj x y →
      ∃ f ∈ T.faces, x ∈ f ∧ y ∈ f ∧ f ⊆ C ∪ {a, c} := by
    intro x hx y hy hxy
    have hl : Leaf T S x b := by rcases hx with rfl | rfl <;> assumption
    obtain ⟨q, hq, t⟩ := h.leaf_edge hl hxy
    refine ⟨_, t, by simp, by simp, fun z hz => ?_⟩
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_union, mem_insert, mem_singleton]
    rcases hz with rfl | rfl | rfl <;> tauto
  intro x hx y hy hxy
  simp only [mem_union, mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · obtain ⟨s, hs, t⟩ := h.edge_side hx hy hxy
      have hsb : s ≠ b := by rintro rfl; exact h.middle4 hac hS ha hc h4 hx hy t.rot.rot
      rw [hS] at hs; simp only [mem_insert, mem_singleton] at hs
      refine ⟨_, t, by simp, by simp, fun z hz => ?_⟩
      simp only [mem_insert, mem_singleton] at hz
      simp only [mem_union, mem_insert, mem_singleton]
      rcases hz with rfl | rfl | rfl <;> tauto
    · obtain ⟨f, h1, h2, h3, h4⟩ := key y hy x hx hxy.symm
      exact ⟨f, h1, h3, h2, h4⟩
  · rcases hy with hy | hy
    · exact key x hx y hy hxy
    · exfalso
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hxy.1 rfl, nac hxy, nac hxy.symm, hxy.1 rfl]

/-! ### The cases -/

/-- "Sizes three and five." -/
theorem case35 (h : T.Pent C S S') (h3 : S.card = 3) (h5 : S'.card = 5) (d : T.dfc S = 2)
    (d' : T.dfc S' = 2) : ∃ a c, a ≠ c ∧ a ∈ S ∧ c ∈ S ∧ T.deg a + T.deg c = 9 ∧
      ∀ x ∈ C ∪ {a, c}, ∀ y ∈ C ∪ {a, c}, T.Adj x y →
        ∃ f ∈ T.faces, x ∈ f ∧ y ∈ f ∧ f ⊆ C ∪ {a, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, hS, ha, hc⟩ := h.path3 h3 d
  have hd : (5 - T.deg b) + ((5 - T.deg a) + (5 - T.deg c)) = 2 := by
    rw [← d, dfc, hS, sum_insert (by simp [hab.symm, hbc]), sum_pair hac]
  have la := h.low a (h.nC ha.1)
  have lc := h.low c (h.nC hc.1)
  rcases h.low b (h.nC ha.2.1) with h4 | h4
  · exact ⟨a, c, hac, ha.1, hc.1, by omega, h.supported_leaves hac hS ha hc h4⟩
  exfalso
  obtain ⟨l, s, hl⟩ := h.symm.leaf5 h5 d'
  have l4 := h.symm.leaf_low (by omega) hl
  obtain ⟨p, m, q, hm, -⟩ := h.symm.exists_mid hl (by omega)
  have hk := h.symm.mid_k hl.1 hm
  exact h.symm.clash hl hm ha (k_full (by omega) a ha.1) l4 (by omega)

/-- "Both sides of size four." -/
theorem case44 (h : T.Pent C S S') (h4 : S.card = 4) (h4' : S'.card = 4) (d : T.dfc S = 2)
    (d' : T.dfc S' = 2) : False := by
  obtain ⟨l, s, -, hl, -⟩ := h.leaf4 h4 d
  obtain ⟨l', s', f, hl', hf, hfS, hlf, hU⟩ := h.symm.leaf4 h4' d'
  have e1 := h.leaf_low (by omega) hl
  have e2 := h.symm.leaf_low (by omega) hl'
  obtain ⟨p, m, q, hm, -⟩ := h.exists_mid hl (by omega)
  refine h.clash hl hm hl' ?_ e1 e2
  by_contra hno
  have hk := h.mid_k hl.1 hm
  have hk' : T.k S' m = T.k f m := by
    classical
    rw [k_eq_card, k_eq_card, ← hU, filter_insert, ite_eq_right hno]
  have full := k_full (T := T) (A := f) (v := m) (by rw [T.card_face f hf]; omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (T.card_face f hf)
  have := h.flag.deg_three (full x (by simp)) (full y (by simp)) (full z (by simp))
    (adj_of_face hf (by simp) (by simp) hxy) (adj_of_face hf (by simp) (by simp) hyz)
    (adj_of_face hf (by simp) (by simp) hxz)
  have := h.six m hm.2.1
  omega

end Pent
end SphereTri

open SphereTri

/-- A side with at most one four, with the cycle. -/
theorem Pent.small {T : SphereTri 13} {C S S' : Finset (Fin 13)} (h : T.Pent C S S')
    (hc : S.card + S'.card = 8) (hd : T.dfc S + T.dfc S' = 4) (h1 : T.dfc S ≤ 1) :
    ∃ S, IsSupported T S ∧ T.GoodSum S := by
  have a1 := h.count
  have a2 := h.symm.count
  obtain ⟨g1, g2⟩ := h.goodSum (A := S) fun x hx => h.nC hx
  have h4 : ∑ v ∈ S, T.deg v + T.dfc S = 5 * S.card := by
    unfold dfc
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
    exact sum_eq_card_nsmul fun v hv => by have := h.low v (h.nC hv); omega
  refine ⟨C ∪ S, h.supported_all, ?_, .inl ?_⟩ <;> rw [g1, g2] <;> omega

theorem Pent.good35 {T : SphereTri 13} {C S S' : Finset (Fin 13)} (h : T.Pent C S S')
    (h3 : S.card = 3) (h5 : S'.card = 5) (d : T.dfc S = 2) (d' : T.dfc S' = 2) :
    ∃ S, IsSupported T S ∧ T.GoodSum S := by
  obtain ⟨a, c, hac, ha, hc, h9, hs⟩ := h.case35 h3 h5 d d'
  obtain ⟨g1, g2⟩ := h.goodSum (A := {a, c}) fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [h.nC ha, h.nC hc]
  rw [sum_pair hac] at g1
  rw [card_pair hac] at g2
  refine ⟨C ∪ {a, c}, hs, ?_, .inl ?_⟩ <;> rw [g1, g2] <;> omega

theorem pentagonGood : PentagonGood := by
  intro T C hT hdeg hF hC h5 hole htri hedge
  obtain ⟨S, S', hS, hS', hd, hU, hn, y, y', hsee⟩ := SphereTri.holeSides 13 T C hole
  rw [h5] at y y'
  have hmem : ∀ x, x ∈ S ∨ x ∈ S' ↔ x ∉ C := fun x => by rw [← mem_union, hU, mem_compl]
  have h : T.Pent C S S' :=
    { flag := hF, side := hS, side' := hS'
      cover := fun x => by
        by_cases hx : x ∈ C
        exacts [.inl hx, .inr ((hmem x).2 hx)]
      disj := fun x hx => disjoint_left.1 hd hx
      offC := fun x hx => ⟨fun hs => (hmem x).1 (.inl hs) hx, fun hs => (hmem x).1 (.inr hs) hx⟩
      nadj := hn
      see := fun c hc => (hsee c hc).1
      see' := fun c hc => (hsee c hc).2
      two := hole.two, noTri := htri, y := y, y' := y', card := h5
      six := fun c hc => (hC c).1 hc
      low := fun x hx => by
        have := hdeg x
        have : T.deg x ≠ 6 := fun e => hx ((hC x).2 e)
        omega
      edge := hedge }
  have hc : S.card + S'.card = 8 := by
    rw [← card_union_of_disjoint hd, hU, card_compl, h5, Fintype.card_fin]
  have hdef : T.dfc S + T.dfc S' = 4 := by
    have h1 := T.excess_add
    have h2 : T.dfc S + T.dfc S' = T.dfc Cᶜ := by rw [← hU]; exact (sum_union hd).symm
    have h3 : T.dfc C + T.dfc Cᶜ = ∑ v, (5 - T.deg v) := sum_add_sum_compl _ _
    have h4 : T.dfc C = 0 := sum_eq_zero fun v hv => by have := (hC v).1 hv; omega
    omega
  by_cases d1 : T.dfc S ≤ 1
  · exact Pent.small h hc hdef d1
  by_cases d2 : T.dfc S' ≤ 1
  · exact Pent.small h.symm (by omega) (by omega) d2
  have a1 := h.count.1
  have a2 := h.symm.count.1
  have : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases this with r | r | r
  · exact Pent.good35 h r (by omega) (by omega) (by omega)
  · exact (h.case44 r (by omega) (by omega) (by omega)).elim
  · exact Pent.good35 h.symm (by omega) r (by omega) (by omega)

end KeplerHand
