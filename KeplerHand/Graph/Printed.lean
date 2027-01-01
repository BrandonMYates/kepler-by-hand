module

public import KeplerHand.Graph.PrintedRing
public import KeplerHand.Graph.Degrees
public import KeplerHand.Graph.Three

/-! Section 2.9, the ring `S` in the cases where the paper lists it: the pentagon on thirteen
vertices, the hexagon on fourteen vertices, the table of neighbors at `H = 3` with the vertex inside
`S`, and the octagon at `H = 4`. The lists are read off by going round the link, as in the text. -/

@[expose] public section

open scoped BigOperators
open Classical
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {a v : Fin n}

/-! ### One step round the link -/

/-- the third vertex on the exterior side of a link edge -/
theorem Good.third (h : T.Good a) {p : Fin n} (hp : T.F a v p) :
    ∃ e ∈ T.out a, T.F v p e := by
  have hv := hp.adj
  have hp' : T.F v p a := by fx hp
  obtain ⟨e, hea, he⟩ := hp'.other
  refine ⟨e, mem_E.2 ⟨hea, fun hae => ?_⟩, he⟩
  have h6 : T.F v e a := Four14.of_mem (h.tri v e a he.swap.adj hae.symm hv.symm)
  have := Four14.closes3 (by fx hp : T.F v a p) he h6
  have := h.four v
  omega

/-- the neighbors of `v` of degree six, in order: `a, p, m, j, k, q` -/
theorem step6 (hd : T.deg v = 6) {p q m : Fin n} (hp : T.F v a p) (hq : T.F v a q) (hpq : p ≠ q)
    (hm : T.F v p m) (hma : m ≠ a) : ∃ j k, T.F v m j ∧ T.F v j k ∧ T.F v k q ∧
      (j ≠ a ∧ k ≠ a ∧ j ≠ p ∧ j ≠ q) ∧ ∀ z, T.Adj v z → z = a ∨ z = p ∨ z = m ∨ z = j ∨ z = k ∨ z = q := by
  obtain ⟨c, d, e, g, h1, h2, h3, h4, h5, hn, hall⟩ := link6 hd hp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain rfl : c = m := hp.swap.uniq h1 hm (Ne.symm hn.1.2.1) hma
  obtain rfl : g = q := hp.uniq h5.swap hq (Ne.symm hn.2.1.2.2.2) hpq.symm
  refine ⟨d, e, h2, h3, h4, ⟨Ne.symm hn.1.2.2.1, Ne.symm hn.1.2.2.2.1, Ne.symm hn.2.1.2.1,
    hn.2.2.2.1.2⟩, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := Four14.exF hz
  have hzf : z ∈ ({v, z, w} : Finset (Fin n)) := by simp
  have hzv := hw.ne₁
  rcases hall _ hw.mem (by simp) with h | h | h | h | h | h <;> rw [h] at hzf <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzf <;> tauto

/-- the neighbors of `v` of degree five, in order: `a, p, k, l, q` -/
theorem step5 (hd : T.deg v = 5) {p q k : Fin n} (hp : T.F v a p) (hq : T.F v a q) (hpq : p ≠ q)
    (hk : T.F v p k) (hka : k ≠ a) : ∃ l, T.F v k l ∧ T.F v l q ∧ l ≠ a ∧
      ∀ z, T.Adj v z → z = a ∨ z = p ∨ z = k ∨ z = l ∨ z = q := by
  obtain ⟨c, d, e, h1, h2, h3, h4, n1, n2, n3, n4, n5, hall⟩ := Four14.lk5 hd hp
  obtain rfl : c = k := hp.swap.uniq h1 hk n1.symm hka
  obtain rfl : e = q := hp.uniq h4.swap hq n4.symm hpq.symm
  refine ⟨d, h2, h3, n2.symm, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := Four14.exF hz
  rcases hall z w hw with h | h | h | h | h | h | h | h | h | h <;> rw [h.1] <;> simp

/-! ### Thirteen vertices: the pentagon; fourteen vertices, `H = 2`: the hexagon -/

/-- `n = 13`, `H = 2`: around a high vertex `a` the cycle `S` is a pentagon with one vertex `i`
inside, joined to all of `S`; the merger `b` has degree six, is not adjacent to `a`, and `a`, `b` are
opposite in the link of the vertex `x` of degree four. -/
theorem thirteen_ring {T : SphereTri 13} (h : T.excess = 2) {a : Fin 13} (ha : 6 ≤ T.deg a) :
    T.deg a = 6 ∧ (T.ring a).card = 5 ∧
    (∃ i ∈ T.out a, T.out a = insert i (T.ring a) ∧ i ∉ T.ring a ∧ ∀ z ∈ T.ring a, T.Adj i z) ∧
    ∃ x b, T.deg x = 4 ∧ T.Adj a x ∧ b ∈ T.ring a ∧ T.deg b = 6 ∧ ¬ T.Adj a b ∧
      ∃ p q, p ≠ q ∧ T.F x a p ∧ T.F x p b ∧ T.F x b q ∧ T.F x q a := by
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) ≤ 1 := by omega
  have hG := good_of_low noSep fourCycle (.inl rfl) hlow a
  have hU := (low_one hlow).2
  have hEc := card_E (T := T) (a := a)
  have hd7 := T.deg_le_excess a
  have h2 : 2 ≤ (T.out a).card := by omega
  have hA := hG.A2 hU h2
  have hrc := hG.ring_card eulerSides h2
  have hlt := hG.ring_lt eulerSides hU h2
  have hlb := T.low_link a
  have hdec : ∑ v ∈ T.lk a, T.deg v + ∑ v ∈ T.lk a, (5 - T.deg v)
      = 5 * T.deg a + ∑ v ∈ T.lk a, (T.deg v - 5) := by
    rw [← card_R, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  have hd : T.deg a = 6 := by omega
  have hr5 : (T.ring a).card = 5 := by omega
  have hsub : T.ring a ⊆ T.out a := Finset.filter_subset _ _
  -- the exception is on the link
  obtain ⟨x, hx, hx4⟩ : ∃ x ∈ T.lk a, T.deg x = 4 := by
    by_contra hcon
    push Not at hcon
    have : ∑ v ∈ T.lk a, (5 - T.deg v) = 0 := Finset.sum_eq_zero fun v hv => by
      have := hcon v hv; have := hG.four v; omega
    omega
  have hax := mem_R.1 hx
  have hout5 : ∀ e ∈ T.out a, 5 ≤ T.deg e := fun e he => by
    by_contra hlt'
    have := hG.four e
    have : e = x := hU e x (by omega) hx4
    exact (mem_E.1 he).2 (this ▸ hax)
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset hsub]; omega : 0 < (T.out a \ T.ring a).card)
  obtain ⟨hio, hir⟩ := Finset.mem_sdiff.1 hi
  have hins : T.out a = insert i (T.ring a) := by
    symm; apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hio hsub
    · rw [Finset.card_insert_of_notMem hir]; omega
  have hi0 : T.k (T.star a) i = 0 := by
    by_contra h0; exact hir (Finset.mem_filter.2 ⟨hio, by omega⟩)
  have hiadj : ∀ z ∈ T.ring a, T.Adj i z := by
    have h3 := T.deg_split a i
    have h4 := hout5 i hio
    have h5 : (T.out a).filter (T.Adj i) ⊆ T.ring a := by
      intro z hz
      obtain ⟨hz, hiz⟩ := Finset.mem_filter.1 hz
      rw [hins] at hz
      exact (Finset.mem_insert.1 hz).resolve_left hiz.1.symm
    have h6 : T.k (T.out a) i = ((T.out a).filter (T.Adj i)).card := T.k_eq_card _ _
    have h7 := Finset.eq_of_subset_of_card_le h5 (by omega)
    intro z hz; rw [← h7] at hz; exact (Finset.mem_filter.1 hz).2
  refine ⟨hd, hr5, ⟨i, hio, hins, hir, hiadj⟩, ?_⟩
  obtain ⟨p, q, b, hp, hq, hpq, hpb, hqb, hbo, -, hbn⟩ := hG.merger (fun x y _ _ => hU x y) hax hx4
  have hb3 : 3 ≤ T.k (T.star a) b := by
    rw [k_eq_card, ← Finset.card_eq_three.2 ⟨p, x, q, hp.ne₃.symm, hpq, hq.ne₃, rfl⟩]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    have hay : T.Adj a y := by
      rcases hy with rfl | rfl | rfl
      exacts [hp.swap.adj, hax, hq.swap.adj]
    exact Finset.mem_filter.2 ⟨mem_N.2 (.inr hay), (hbn y hay).2 hy⟩
  have hbr : b ∈ T.ring a := Finset.mem_filter.2 ⟨hbo, by omega⟩
  refine ⟨x, b, hx4, hax, hbr, ?_, (mem_E.1 hbo).2, p, q, hpq, by fx hp, hpb, hqb.swap, by fx hq⟩
  -- the merger: three neighbors on the link, two on `S`, and `i`
  have h3 := T.deg_split a b
  have h4 : T.w (T.out a) b = 1 := hG.w_ring eulerSides h2 hbr
  have h5 : 3 ≤ T.k (T.out a) b := by
    have h6 := (hG.ring_cycle hU h2).2.1 b hbr
    have h9 := Finset.card_insert_of_notMem (a := i)
      (s := (T.ring a).filter fun v => T.Adj b v ∧ T.s (T.out a) b v = 1)
      (fun h' => hir (Finset.mem_filter.1 h').1)
    rw [h6] at h9
    rw [k_eq_card, show 3 = 2 + 1 from rfl, ← h9]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨hio, (hiadj b hbr).symm⟩
    · obtain ⟨hz, h7, -⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hsub hz, h7⟩
  have h8 : T.deg b + T.deg a ≤ T.excess + 10 := by
    have hab : a ≠ b := (mem_E.1 hbo).1.symm
    have := Finset.sum_le_sum_of_subset (f := fun v => T.deg v - 5) (Finset.subset_univ {a, b})
    rw [Finset.sum_pair hab] at this
    unfold excess; omega
  omega

/-- `n = 14`, `H = 2`: the cycle `S` of a high vertex `a` is a hexagon with one vertex inside, the
other high vertex, joined to all six vertices of `S`. -/
theorem fourteen_ring {T : SphereTri 14} (h : T.excess = 2) {a : Fin 14} (ha : 6 ≤ T.deg a) :
    T.deg a = 6 ∧ (T.ring a).card = 6 ∧ ∃ i ∈ T.out a, T.out a = insert i (T.ring a) ∧
      i ∉ T.ring a ∧ T.deg i = 6 ∧ ∀ z ∈ T.ring a, T.Adj i z := by
  obtain ⟨p, q, hpq, dp, dq, ho, nadj, hno⟩ := appA14Two T h
  obtain ⟨b, dap, db, hab, nab, hno'⟩ : ∃ b, T.deg a = 6 ∧ T.deg b = 6 ∧ a ≠ b ∧ ¬ T.Adj a b ∧
      ∀ v, ¬ (T.Adj v a ∧ T.Adj v b) := by
    by_cases e : a = p
    · subst e; exact ⟨q, dp, dq, hpq, nadj, hno⟩
    · by_cases e' : a = q
      · subst e'
        exact ⟨p, dq, dp, hpq.symm, fun h => nadj h.symm, fun v h => hno v ⟨h.2, h.1⟩⟩
      · have := ho a e e'; omega
  have hEc := card_E (T := T) (a := a)
  have hbo : b ∈ T.out a := mem_E.2 ⟨hab.symm, nab⟩
  have hb0 : T.k (T.star a) b = 0 := T.k_zero.2 fun y hy hby => by
    rcases mem_N.1 hy with rfl | hy
    · exact nab hby.symm
    · exact hno' y ⟨hy.symm, hby.symm⟩
  have hbr : b ∉ T.ring a := fun h' => by have := (Finset.mem_filter.1 h').2; omega
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) ≤ 1 := by omega
  have hG := good_of_low noSep fourCycle (.inr rfl) hlow a
  have hrc := hG.ring_card eulerSides (by omega)
  have hsum : ∑ v ∈ T.lk a, T.deg v = 5 * T.deg a := by
    have : ∀ v ∈ T.lk a, T.deg v = 5 := by
      intro v hv
      have hv := mem_R.1 hv
      have h1 : v ≠ b := fun e => nab (e ▸ hv)
      have h2 := hv.1.symm
      by_cases e : v = p
      · subst e
        by_cases e' : a = q
        · subst e'; exact absurd hv.symm nadj
        · have := ho a (fun e => h2 e.symm) e'; omega
      · by_cases e' : v = q
        · subst e'
          by_cases e'' : a = p
          · subst e''; exact absurd hv nadj
          · have := ho a e'' (fun e => h2 e.symm); omega
        · exact ho v e e'
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_R, smul_eq_mul, mul_comm]
  have hr6 : (T.ring a).card = 6 := by omega
  have hins : T.out a = insert b (T.ring a) := by
    symm; apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hbo (Finset.filter_subset _ _)
    · rw [Finset.card_insert_of_notMem hbr]; omega
  refine ⟨dap, hr6, b, hbo, hins, hbr, db, ?_⟩
  have h3 := T.deg_split a b
  have h5 : (T.out a).filter (T.Adj b) ⊆ T.ring a := by
    intro z hz
    obtain ⟨hz, hiz⟩ := Finset.mem_filter.1 hz
    rw [hins] at hz
    exact (Finset.mem_insert.1 hz).resolve_left hiz.1.symm
  have h6 : T.k (T.out a) b = ((T.out a).filter (T.Adj b)).card := T.k_eq_card _ _
  have h7 := Finset.eq_of_subset_of_card_le h5 (by omega)
  intro z hz; rw [← h7] at hz; exact (Finset.mem_filter.1 hz).2

/-! ### `H = 3`, a joined pair: the table of neighbors -/

variable (T) in
/-- The link of `a` in the order `x, b, y, d, e, f`, the cycle `S = (m, j, k, l, q, p)`, and the
printed table of the neighbors of each member of `S` on the link:
`m: f,x,b`; `j: b`; `k: b,y`; `l: y,d`; `q: d,e`; `p: e,f`. (`q` is the `N` of the paper.) -/
structure JoinedRing (a x b y d e f m j k l q p : Fin n) : Prop where
  link : T.F a x b ∧ T.F a b y ∧ T.F a y d ∧ T.F a d e ∧ T.F a e f ∧ T.F a f x
  nodup : [x, b, y, d, e, f].Nodup
  only : ∀ r, T.Adj a r ↔ r = x ∨ r = b ∨ r = y ∨ r = d ∨ r = e ∨ r = f
  ring : T.ring a = {m, j, k, l, q, p}
  card : (T.ring a).card = 6
  cycle : T.Adj m j ∧ T.Adj j k ∧ T.Adj k l ∧ T.Adj l q ∧ T.Adj q p ∧ T.Adj p m
  table : ∀ r, T.Adj a r → (T.Adj m r ↔ r = f ∨ r = x ∨ r = b) ∧ (T.Adj j r ↔ r = b) ∧
    (T.Adj k r ↔ r = b ∨ r = y) ∧ (T.Adj l r ↔ r = y ∨ r = d) ∧ (T.Adj q r ↔ r = d ∨ r = e) ∧
    (T.Adj p r ↔ r = e ∨ r = f)

/-- the table read by columns from its rows -/
private theorem table6 (A : Fin n → Fin n → Prop) {x b y d e f m j k l q p : Fin n}
    (h1 : [x, b, y, d, e, f].Nodup) (h2 : [m, j, k, l, q, p].Nodup)
    (t1 : A x m ↔ m = m) (t2 : A x j ↔ j = m) (t3 : A x k ↔ k = m) (t4 : A x l ↔ l = m) (t5 : A x q ↔ q = m) (t6 : A x p ↔ p = m)
    (t7 : A b m ↔ m = m ∨ m = j ∨ m = k) (t8 : A b j ↔ j = m ∨ j = j ∨ j = k) (t9 : A b k ↔ k = m ∨ k = j ∨ k = k) (t10 : A b l ↔ l = m ∨ l = j ∨ l = k) (t11 : A b q ↔ q = m ∨ q = j ∨ q = k) (t12 : A b p ↔ p = m ∨ p = j ∨ p = k)
    (t13 : A y m ↔ m = k ∨ m = l) (t14 : A y j ↔ j = k ∨ j = l) (t15 : A y k ↔ k = k ∨ k = l) (t16 : A y l ↔ l = k ∨ l = l) (t17 : A y q ↔ q = k ∨ q = l) (t18 : A y p ↔ p = k ∨ p = l)
    (t19 : A d m ↔ m = l ∨ m = q) (t20 : A d j ↔ j = l ∨ j = q) (t21 : A d k ↔ k = l ∨ k = q) (t22 : A d l ↔ l = l ∨ l = q) (t23 : A d q ↔ q = l ∨ q = q) (t24 : A d p ↔ p = l ∨ p = q)
    (t25 : A e m ↔ m = q ∨ m = p) (t26 : A e j ↔ j = q ∨ j = p) (t27 : A e k ↔ k = q ∨ k = p) (t28 : A e l ↔ l = q ∨ l = p) (t29 : A e q ↔ q = q ∨ q = p) (t30 : A e p ↔ p = q ∨ p = p)
    (t31 : A f m ↔ m = p ∨ m = m) (t32 : A f j ↔ j = p ∨ j = m) (t33 : A f k ↔ k = p ∨ k = m) (t34 : A f l ↔ l = p ∨ l = m) (t35 : A f q ↔ q = p ∨ q = m) (t36 : A f p ↔ p = p ∨ p = m)
    (r : Fin n) (hr : r = x ∨ r = b ∨ r = y ∨ r = d ∨ r = e ∨ r = f) :
    (A r m ↔ r = f ∨ r = x ∨ r = b) ∧ (A r j ↔ r = b) ∧ (A r k ↔ r = b ∨ r = y) ∧
    (A r l ↔ r = y ∨ r = d) ∧ (A r q ↔ r = d ∨ r = e) ∧ (A r p ↔ r = e ∨ r = f) := by
  have h1' := List.nodup_reverse.2 h1
  have h2' := List.nodup_reverse.2 h2
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at h1 h2 h1' h2'
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [t1, t2, t3, t4, t5, t6]; simp [h1, h2, h1', h2']
  · rw [t7, t8, t9, t10, t11, t12]; simp [h1, h2, h1', h2']
  · rw [t13, t14, t15, t16, t17, t18]; simp [h1, h2, h1', h2']
  · rw [t19, t20, t21, t22, t23, t24]; simp [h1, h2, h1', h2']
  · rw [t25, t26, t27, t28, t29, t30]; simp [h1, h2, h1', h2']
  · rw [t31, t32, t33, t34, t35, t36]; simp [h1, h2, h1', h2']

theorem joined_ring (hG : T.Good a) (hU : T.OneLow) (h2 : 2 ≤ (T.out a).card) (ha : T.deg a = 6)
    {x b : Fin n} (hX : T.F a x b) (hx : T.deg x = 4) (hb : T.deg b = 6)
    (h5 : ∀ v, T.Adj a v → v ≠ x → v ≠ b → T.deg v = 5) :
    ∃ y d e f m j k l q p, T.JoinedRing a x b y d e f m j k l q p := by
  obtain ⟨y, d, e, f, A2, A3, A4, A5, A6, nA, hall⟩ := link6 ha hX
  have nA' := nA
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nA
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7, a8, a9⟩, ⟨a10, a11, a12⟩, ⟨a13, a14⟩, a15⟩ := nA
  have only : ∀ r, T.Adj a r ↔ r = x ∨ r = b ∨ r = y ∨ r = d ∨ r = e ∨ r = f := by
    intro r; constructor
    · intro hr
      obtain ⟨w, hw⟩ := Four14.exF hr
      have hzf : r ∈ ({a, r, w} : Finset (Fin n)) := by simp
      have hzv := hw.ne₁
      rcases hall _ hw.mem (by simp) with h | h | h | h | h | h <;> rw [h] at hzf <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzf <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [hX.adj, A2.adj, A3.adj, A4.adj, A5.adj, A6.adj]
  -- once round the link
  obtain ⟨p', q', m, hp', hq', hpq', hm1, hm2, hmo, hxm, -⟩ := hG.merger (fun x y _ _ => hU x y) hX.adj hx
  have hxbm : T.F x b m ∧ T.F x f m := by
    have h6 : p' = b ∨ p' = f := by
      by_cases e : p' = b
      · exact .inl e
      · exact .inr (hX.uniq hp' A6.swap e (Ne.symm a9))
    have h7 : q' = b ∨ q' = f := by
      by_cases e : q' = b
      · exact .inl e
      · exact .inr (hX.uniq hq' A6.swap e (Ne.symm a9))
    rcases h6 with rfl | rfl <;> rcases h7 with rfl | rfl
    · exact absurd rfl hpq'
    · exact ⟨hm1, hm2⟩
    · exact ⟨hm2, hm1⟩
    · exact absurd rfl hpq'
  obtain ⟨hxb, hxf⟩ := hxbm
  have hma := (mem_E.1 hmo).1
  obtain ⟨j, k, b1, b2, b3, ⟨hja, hka, hjx, hjy⟩, Nb⟩ := step6 hb (p := x) (q := y) (by fx hX)
    (by fx A2) a2 (by fx hxb : T.F b x m) hma
  have hay := A3.adj; have had := A4.adj; have hae := A5.adj; have haf := A6.adj
  have hax := hX.adj; have hab := A2.adj
  obtain ⟨l, y1, y2, hla, Ny⟩ := step5 (h5 y hay (Ne.symm a2) (Ne.symm a6)) (p := b) (q := d)
    (by fx A2) (by fx A3) a7 (by fx b3 : T.F y b k) hka
  obtain ⟨q, d1, d2, hqa, Nd⟩ := step5 (h5 d had (Ne.symm a3) (Ne.symm a7)) (p := y) (q := e)
    (by fx A3) (by fx A4) a11 (by fx y2 : T.F d y l) hla
  obtain ⟨p, e1, e2, hpa, Ne'⟩ := step5 (h5 e hae (Ne.symm a4) (Ne.symm a8)) (p := d) (q := f)
    (by fx A4) (by fx A5) a14 (by fx d2 : T.F e d q) hqa
  obtain ⟨m', f1, f2, hm'a, Nf⟩ := step5 (h5 f haf (Ne.symm a5) (Ne.symm a9)) (p := e) (q := x)
    (by fx A5) (by fx A6) (Ne.symm a4) (by fx e2 : T.F f e p) hpa
  obtain rfl : m' = m := (by fx A6 : T.F f x a).uniq f2.swap (by fx hxf : T.F f x m) hm'a hma
  -- the six vertices are outside the star
  have outE : ∀ {r z w}, T.F a r z → T.F r z w → w ≠ a → w ∈ T.out a := by
    intro r z w h1 h2 h3
    obtain ⟨w', h4, h5⟩ := hG.third h1
    have : w' = w := (by fx h1 : T.F r z a).uniq h5 h2 (mem_E.1 h4).1 h3
    exact this ▸ h4
  have ok : k ∈ T.out a := outE A2 b3.swap hka
  have ol : l ∈ T.out a := outE A3 y2.swap hla
  have oq : q ∈ T.out a := outE A4 d2.swap hqa
  have op : p ∈ T.out a := outE A5 e2.swap hpa
  have oj : j ∈ T.out a := by
    refine mem_E.2 ⟨hja, fun haj => ?_⟩
    have h6 : T.F a b j := Four14.of_mem (hG.tri a b j hab b2.adj haj)
    exact hjx (A2.uniq h6 hX.swap hjy a2)
  have nout : ∀ {z u}, z ∈ T.out a → T.Adj a u → z ≠ u := fun h1 h2 e => (mem_E.1 h1).2 (e ▸ h2)
  have na : ∀ {z}, z ∈ T.out a → z ≠ a := fun h1 => (mem_E.1 h1).1
  have Mx : ∀ z ∈ T.out a, T.Adj x z ↔ z = m' := fun z hz =>
    ⟨hxm z hz, fun e => e ▸ hxb.swap.adj⟩
  have Mb : ∀ z ∈ T.out a, T.Adj b z ↔ z = m' ∨ z = j ∨ z = k := fun z hz =>
    ⟨fun h => by
      rcases Nb z h with h | h | h | h | h | h
      exacts [absurd h (na hz), absurd h (nout hz hax), .inl h, .inr (.inl h), .inr (.inr h),
        absurd h (nout hz hay)], by
      rintro (rfl | rfl | rfl); exacts [b1.adj, b2.adj, b3.adj]⟩
  have five : ∀ {r u v s t}, T.Adj a u → T.Adj a v → T.Adj r s → T.Adj r t →
      (∀ z, T.Adj r z → z = a ∨ z = u ∨ z = s ∨ z = t ∨ z = v) →
      ∀ z ∈ T.out a, T.Adj r z ↔ z = s ∨ z = t := fun h1 h2 h3 h4 hN z hz =>
    ⟨fun h => by
      rcases hN z h with h | h | h | h | h
      exacts [absurd h (na hz), absurd h (nout hz h1), .inl h, .inr h, absurd h (nout hz h2)], by
      rintro (rfl | rfl) <;> assumption⟩
  have My := five hab had y1.adj y2.adj Ny
  have Md := five hay hae d1.adj d2.adj Nd
  have Me := five had haf e1.adj e2.adj Ne'
  have Mf := five hae hax f1.adj f2.adj Nf
  -- the ring has six vertices
  have hcard : (T.ring a).card = 6 := by
    have h6 := hG.ring_card eulerSides h2
    rw [← Finset.add_sum_erase _ _ (mem_R.2 hax), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨Ne.symm a1, mem_R.2 hab⟩), Finset.sum_congr rfl fun v hv => by
        obtain ⟨h7, h8⟩ := Finset.mem_erase.1 hv
        obtain ⟨h9, h10⟩ := Finset.mem_erase.1 h8
        exact h5 v (mem_R.1 h10) h9 h7, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_erase.2 ⟨Ne.symm a1, mem_R.2 hab⟩), Finset.card_erase_of_mem (mem_R.2 hax),
      card_R, ha, hx, hb] at h6
    simp only [smul_eq_mul] at h6
    omega
  have hsub : T.ring a ⊆ {m', j, k, l, q, p} := by
    intro z hz
    obtain ⟨hz, h6⟩ := Finset.mem_filter.1 hz
    obtain ⟨r, hr, hzr⟩ := T.k_pos.1 h6
    rcases mem_N.1 hr with rfl | hr
    · exact absurd hzr.symm (mem_E.1 hz).2
    rcases (only r).1 hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(Mx z hz).1 hzr.symm]; simp
    · rcases (Mb z hz).1 hzr.symm with h | h | h <;> rw [h] <;> simp
    · rcases (My z hz).1 hzr.symm with h | h <;> rw [h] <;> simp
    · rcases (Md z hz).1 hzr.symm with h | h <;> rw [h] <;> simp
    · rcases (Me z hz).1 hzr.symm with h | h <;> rw [h] <;> simp
    · rcases (Mf z hz).1 hzr.symm with h | h <;> rw [h] <;> simp
  have hring := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact Finset.card_le_six)
  have hnd : [m', j, k, l, q, p].Nodup := by
    have h6 : (({m', j, k, l, q, p} : Multiset (Fin n)).toFinset).card = 6 := by
      rw [← hcard, hring]; congr 1; ext z; simp
    exact Multiset.toFinset_card_eq_card_iff_nodup.1 h6
  refine ⟨y, d, e, f, m', j, k, l, q, p, ⟨hX, A2, A3, A4, A5, A6⟩, nA', only, hring, hcard,
    ⟨b1.adj', b2.adj', y1.adj', d1.adj', e1.adj', f1.adj'⟩, fun r hr => ?_⟩
  have comm : ∀ u v, T.Adj u v ↔ T.Adj v u := fun u v => ⟨Adj.symm, Adj.symm⟩
  rw [comm m' r, comm j r, comm k r, comm l r, comm q r, comm p r]
  exact table6 (T.Adj · ·) nA' hnd (Mx _ hmo) (Mx _ oj) (Mx _ ok) (Mx _ ol) (Mx _ oq)
    (Mx _ op) (Mb _ hmo) (Mb _ oj) (Mb _ ok) (Mb _ ol) (Mb _ oq) (Mb _ op) (My _ hmo) (My _ oj)
    (My _ ok) (My _ ol) (My _ oq) (My _ op) (Md _ hmo) (Md _ oj) (Md _ ok) (Md _ ol) (Md _ oq)
    (Md _ op) (Me _ hmo) (Me _ oj) (Me _ ok) (Me _ ol) (Me _ oq) (Me _ op) (Mf _ hmo) (Mf _ oj)
    (Mf _ ok) (Mf _ ol) (Mf _ oq) (Mf _ op) r ((only r).1 hr)

/-- the number of neighbors on the link, from the list of them -/
theorem k_star_of {z : Fin n} (hz : z ∈ T.out a) {s : Finset (Fin n)} (hs : ∀ r ∈ s, T.Adj a r)
    (h : ∀ r, T.Adj a r → (T.Adj z r ↔ r ∈ s)) : T.k (T.star a) z = s.card := by
  rw [k_eq_card]; congr 1; ext r
  rw [Finset.mem_filter, mem_N]
  constructor
  · rintro ⟨rfl | hr, hzr⟩
    · exact absurd hzr.symm (mem_E.1 hz).2
    · exact (h r hr).1 hzr
  · intro hr; exact ⟨.inr (hs r hr), (h r (hs r hr)).2 hr⟩

/-- `n = 14`, `H = 3`, a joined pair `a, b` of high vertices and the exception `x`: the table, and
the single vertex `i` inside `S`. It has degree five or six and misses `x`, `y`. At degree six it is
joined to all of `S`. At degree five it misses one member of `S`, the ear, which is `m`; then `j p`
is an edge and `p` has degree six, and again misses `x`, `y`. -/
theorem joined_center {T : SphereTri 14} (h : T.excess = 3) {a b x : Fin 14} (hx4 : T.deg x = 4)
    (hx : ∀ v, T.deg v < 5 → v = x) (ha : T.deg a = 6) (hb : T.deg b = 6) (hab : T.Adj a b) :
    ∃ y d e f m j k l q p, T.JoinedRing a x b y d e f m j k l q p ∧
      ∃ i, i ∉ T.ring a ∧ T.out a = insert i (T.ring a) ∧ ¬ T.Adj i x ∧ ¬ T.Adj i y ∧
        ((T.deg i = 6 ∧ ∀ z ∈ T.ring a, T.Adj i z) ∨
         (T.deg i = 5 ∧ ¬ T.Adj i m ∧ (∀ z ∈ T.ring a, z ≠ m → T.Adj i z) ∧
          T.k (T.out a) m = 2 ∧ T.Adj j p ∧ T.deg p = 6 ∧ ¬ T.Adj p x ∧ ¬ T.Adj p y)) := by
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) ≤ 1 := by omega
  have hG := good_of_low noSep fourCycle (.inr rfl) hlow a
  have hU := (low_one hlow).2
  have hax := low_of_joined h hx ha.ge hb.ge hab
  have hbx := low_of_joined h hx hb.ge ha.ge hab.symm
  have X1 : T.F a x b := ⟨hax.1.symm, hab.1.symm, hbx.1.symm, hG.tri a x b hax hbx.symm hab⟩
  have hEc := card_E (T := T) (a := a)
  have h2 : 2 ≤ (T.out a).card := by omega
  have h5 : ∀ v, T.Adj a v → v ≠ x → v ≠ b → T.deg v = 5 := by
    intro v hv h1 h3
    have h4 : 5 ≤ T.deg v := by by_contra hlt; exact h1 (hx v (by omega))
    by_contra h6
    exact one_high h ha.ge hb.ge (by omega : 6 ≤ T.deg v) (Ne.symm h3) hab hv
  obtain ⟨y, d, e, f, m, j, k, l, q, p, J⟩ := joined_ring hG hU h2 ha X1 hx4 hb h5
  refine ⟨y, d, e, f, m, j, k, l, q, p, J, ?_⟩
  have hsub : T.ring a ⊆ T.out a := Finset.filter_subset _ _
  have hcard := J.card
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset hsub]; omega : 0 < (T.out a \ T.ring a).card)
  obtain ⟨hio, hir⟩ := Finset.mem_sdiff.1 hi
  have hins : T.out a = insert i (T.ring a) := by
    symm; apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hio hsub
    · rw [Finset.card_insert_of_notMem hir]; omega
  have hi0 : T.k (T.star a) i = 0 := by
    by_contra h0; exact hir (Finset.mem_filter.2 ⟨hio, by omega⟩)
  have hay := J.link.2.1.swap.adj
  have hix := T.k_zero.1 hi0 x (mem_N.2 (.inr hax))
  have hiy := T.k_zero.1 hi0 y (mem_N.2 (.inr hay))
  refine ⟨i, hir, hins, hix, hiy, ?_⟩
  have hdi := T.deg_split a i
  have hki : T.k (T.out a) i = ((T.out a).filter (T.Adj i)).card := T.k_eq_card _ _
  have hNi : (T.out a).filter (T.Adj i) ⊆ T.ring a := by
    intro z hz
    obtain ⟨hz, hiz⟩ := Finset.mem_filter.1 hz
    rw [hins] at hz
    exact (Finset.mem_insert.1 hz).resolve_left hiz.1.symm
  have hle := Finset.card_le_card hNi
  have hi5 : 5 ≤ T.deg i := by
    by_contra hlt
    exact (mem_E.1 hio).2 (hx i (by omega) ▸ hax)
  obtain h6 | h6 : T.deg i = 6 ∨ T.deg i = 5 := by omega
  · left
    have h7 := Finset.eq_of_subset_of_card_le hNi (by omega)
    exact ⟨h6, fun z hz => by rw [← h7] at hz; exact (Finset.mem_filter.1 hz).2⟩
  · right
    have ring_mem : ∀ z, z ∈ T.ring a ↔ z = m ∨ z = j ∨ z = k ∨ z = l ∨ z = q ∨ z = p := by
      intro z; rw [J.ring]; simp
    have hmr : m ∈ T.ring a := (ring_mem m).2 (.inl rfl)
    have hjr : j ∈ T.ring a := (ring_mem j).2 (.inr (.inl rfl))
    have hqr : q ∈ T.ring a := (ring_mem q).2 (by simp)
    have hpr : p ∈ T.ring a := (ring_mem p).2 (by simp)
    -- the member that `i` misses
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset hNi]; omega :
        0 < (T.ring a \ (T.out a).filter (T.Adj i)).card)
    obtain ⟨hzr, hzN⟩ := Finset.mem_sdiff.1 hz
    have hzo := hsub hzr
    have hiz : ¬ T.Adj i z := fun h' => hzN (Finset.mem_filter.2 ⟨hzo, h'⟩)
    have hothers : ∀ w ∈ T.ring a, w ≠ z → T.Adj i w := by
      intro w hw hwz
      by_contra hiw
      have h7 : (T.out a).filter (T.Adj i) ⊆ (T.ring a).erase z \ {w} := by
        intro t ht
        have h8 := (Finset.mem_filter.1 ht).2
        exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun e => hiz (e ▸ h8), hNi ht⟩,
          fun e => hiw (Finset.mem_singleton.1 e ▸ h8)⟩
      have h8 := Finset.card_le_card h7
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2
        (Finset.mem_erase.2 ⟨hwz, hw⟩)), Finset.card_erase_of_mem hzr, Finset.card_singleton] at h8
      omega
    -- it is an ear
    have hS := hG.side eulerSides (Finset.card_pos.1 (by omega))
    have hχ := hS.chi eulerSides
    unfold chi at hχ
    rw [hG.sum_E eulerSides h2] at hχ
    have hq5 := (q_full (T := T) (T.out a) (v := i) (by omega)).1
    have hqz := q_add_le hio hzo (fun e => hir (e ▸ hzr)) hiz
    have hwz := hG.w_ring eulerSides h2 hzr
    have hkz := T.k_eq (T.out a) z
    have hdz := T.deg_split a z
    have hz5 : 5 ≤ T.deg z := by
      by_contra hlt
      exact (mem_E.1 hzo).2 (hx z (by omega) ▸ hax)
    have hnz := hG.nbrs hU hzo
    obtain ⟨x', hx', -, hx'z⟩ := hnz.2 (by omega)
    obtain rfl := hx x' (by omega)
    have hm := hG.merger (fun x y _ _ => hU x y) hax hx4
    obtain ⟨-, -, g, -, -, -, -, -, -, hg, -⟩ := hm
    have hmx : T.Adj x' m := (((J.table x' hax).1).2 (.inr (.inl rfl))).symm
    obtain rfl : z = m := (hg z hzo hx'z).trans (hg m (hsub hmr) hmx).symm
    have hk2 : T.k (T.out a) z = 2 := by omega
    have hzj := J.cycle.1
    have hpz := J.cycle.2.2.2.2.2
    have hnd : [z, j, k, l, q, p].Nodup := by
      have h6 : (({z, j, k, l, q, p} : Multiset (Fin 14)).toFinset).card = 6 := by
        rw [← hcard, J.ring]; congr 1; ext z; simp
      exact Multiset.toFinset_card_eq_card_iff_nodup.1 h6
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hjp' : j ≠ p := hnd.2.1.2.2.2
    -- its two neighbors on `S` are joined
    have hNz : (T.out a).filter (T.Adj z) = {j, p} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨hsub hjr, hzj⟩, Finset.mem_filter.2 ⟨hsub hpr, hpz.symm⟩]
      · rw [← k_eq_card, hk2, Finset.card_pair hjp']
    have hjp : T.Adj j p := by
      have h7 : 0 < T.q (T.out a) z := by omega
      rw [q_def] at h7
      obtain ⟨g, hg⟩ := Finset.card_pos.1 h7
      obtain ⟨hg, hzg, hgS⟩ := Finset.mem_filter.1 hg
      obtain ⟨u, w, h8, h9, h10, rfl⟩ := Ch2.face_form T hg hzg
      have hF : T.F z u w := ⟨h8.symm, h9.symm, h10, hg⟩
      have hu : u ∈ (T.out a).filter (T.Adj z) :=
        Finset.mem_filter.2 ⟨hgS u (by simp) h8.symm, hF.adj⟩
      have hw : w ∈ (T.out a).filter (T.Adj z) :=
        Finset.mem_filter.2 ⟨hgS w (by simp) h9.symm, hF.swap.adj⟩
      rw [hNz] at hu hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [absurd rfl h10, hF.adj', hF.adj'.symm, absurd rfl h10]
    have hfe : T.Adj a e ∧ T.Adj a f := ⟨J.link.2.2.2.1.swap.adj, J.link.2.2.2.2.2.adj⟩
    have hks : T.k (T.star a) p = 2 := by
      rw [k_star_of (hsub hpr) (s := {e, f}) (by simp [hfe.1, hfe.2])
        (fun r hr => by simpa using (J.table r hr).2.2.2.2.2), Finset.card_pair J.link.2.2.2.2.1.ne₃]
    have hko : 4 ≤ T.k (T.out a) p := by
      have h7 : ({z, q, j, i} : Finset (Fin 14)).card = 4 := by
        have h1 := hnd.1; have h2 := hnd.2.1
        have e1 : i ≠ z := fun e => hir (e ▸ hzr)
        have e2 : i ≠ q := fun e => hir (e ▸ hqr)
        have e3 : i ≠ j := fun e => hir (e ▸ hjr)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm e3]
        · simp [Ne.symm e2, Ne.symm h2.2.2.1]
        · simp [Ne.symm e1, h1.1, h1.2.2.2.1]
      rw [k_eq_card, ← h7]
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hsub hzr, hpz⟩
      · exact Finset.mem_filter.2 ⟨hsub hqr, J.cycle.2.2.2.2.1.symm⟩
      · exact Finset.mem_filter.2 ⟨hsub hjr, hjp.symm⟩
      · exact Finset.mem_filter.2 ⟨hio, (hothers p hpr (Ne.symm hnd.1.2.2.2.2)).symm⟩
    have hdp := T.deg_split a p
    have hp6 := (high14 h (by omega : 6 ≤ T.deg p)).1
    have nd := J.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    refine ⟨h6, hiz, hothers, hk2, hjp, hp6, fun h7 => ?_, fun h7 => ?_⟩
    · rcases (J.table x' hax).2.2.2.2.2.1 h7 with h8 | h8
      exacts [nd.1.2.2.2.1 h8, nd.1.2.2.2.2 h8]
    · rcases (J.table y hay).2.2.2.2.2.1 h7 with h8 | h8
      exacts [nd.2.2.1.2.1 h8, nd.2.2.1.2.2 h8]

/-! ### `H = 4`: the octagon -/

/-- the table for the octagon, by columns -/
private theorem table8 (A : Fin n → Fin n → Prop) {x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄ : Fin n}
    (h1 : [x, b₁, b₂, b₃, b₄].Nodup) (h2 : [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄].Nodup)
    (hx : ∀ z ∈ [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄], A z x ↔ z = m)
    (h₁ : ∀ z ∈ [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄], A z b₁ ↔ z = m ∨ z = j₁ ∨ z = k₁)
    (h₂ : ∀ z ∈ [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄], A z b₂ ↔ z = k₁ ∨ z = j₂ ∨ z = k₂)
    (h₃ : ∀ z ∈ [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄], A z b₃ ↔ z = k₂ ∨ z = j₃ ∨ z = k₃)
    (h₄ : ∀ z ∈ [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄], A z b₄ ↔ z = k₃ ∨ z = j₄ ∨ z = m)
    (r : Fin n) (hr : r = x ∨ r = b₁ ∨ r = b₂ ∨ r = b₃ ∨ r = b₄) :
    (A m r ↔ r = b₄ ∨ r = x ∨ r = b₁) ∧ (A j₁ r ↔ r = b₁) ∧ (A k₁ r ↔ r = b₁ ∨ r = b₂) ∧
    (A j₂ r ↔ r = b₂) ∧ (A k₂ r ↔ r = b₂ ∨ r = b₃) ∧ (A j₃ r ↔ r = b₃) ∧
    (A k₃ r ↔ r = b₃ ∨ r = b₄) ∧ (A j₄ r ↔ r = b₄) := by
  have h1' := List.nodup_reverse.2 h1
  have h2' := List.nodup_reverse.2 h2
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at h1 h2 h1' h2'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hx h₁ h₂ h₃ h₄
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hx
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp [h1, h2, h1', h2']
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h₁
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp [h1, h2, h1', h2']
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h₂
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp [h1, h2, h1', h2']
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h₃
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp [h1, h2, h1', h2']
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h₄
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; simp [h1, h2, h1', h2']

variable (T) in
/-- The octagon `S = (m, j₁, k₁, j₂, k₂, j₃, k₃, j₄)` around a vertex `a` of degree five with link
`x, b₁, b₂, b₃, b₄`; `degrees`: the degree in the polygon of each member, read cyclically from the
merger `m`, is its degree less `3, 1, 2, 1, 2, 1, 2, 1`. -/
structure Octagon (a x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄ : Fin n) : Prop where
  link : T.F a x b₁ ∧ T.F a b₁ b₂ ∧ T.F a b₂ b₃ ∧ T.F a b₃ b₄ ∧ T.F a b₄ x
  ring : T.ring a = {m, j₁, k₁, j₂, k₂, j₃, k₃, j₄}
  card : (T.ring a).card = 8
  cycle : T.Adj m j₁ ∧ T.Adj j₁ k₁ ∧ T.Adj k₁ j₂ ∧ T.Adj j₂ k₂ ∧ T.Adj k₂ j₃ ∧ T.Adj j₃ k₃ ∧
    T.Adj k₃ j₄ ∧ T.Adj j₄ m
  degrees : T.k (T.out a) m + 3 = T.deg m ∧ T.k (T.out a) j₁ + 1 = T.deg j₁ ∧
    T.k (T.out a) k₁ + 2 = T.deg k₁ ∧ T.k (T.out a) j₂ + 1 = T.deg j₂ ∧
    T.k (T.out a) k₂ + 2 = T.deg k₂ ∧ T.k (T.out a) j₃ + 1 = T.deg j₃ ∧
    T.k (T.out a) k₃ + 2 = T.deg k₃ ∧ T.k (T.out a) j₄ + 1 = T.deg j₄

theorem octagon (hG : T.Good a) (ha : T.deg a = 5) (h2 : 2 ≤ (T.out a).card)
    {x : Fin n} (hax : T.Adj a x) (hx : T.deg x = 4) (h6 : ∀ v, T.Adj a v → v ≠ x → T.deg v = 6) :
    ∃ b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄, T.Octagon a x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄ := by
  obtain ⟨b₁, A1⟩ := Four14.exF hax
  obtain ⟨b₂, b₃, b₄, A2, A3, A4, A5, n1, n2, n3, n4, n5, hall⟩ := Four14.lk5 ha A1
  have hU : ∀ u v, T.Adj u a → T.Adj v a → T.deg u = 4 → T.deg v = 4 → u = v := by
    have : ∀ u, T.Adj u a → T.deg u = 4 → u = x := fun u hu h4 => by
      by_contra hne; have := h6 u hu.symm hne; omega
    exact fun u v h1 h2 h3 h4 => (this u h1 h3).trans (this v h2 h4).symm
  have o0 := A1.ne₃; have o1 := A2.ne₃; have o2 := A3.ne₃; have o3 := A4.ne₃; have o4 := A5.ne₃
  have hnA : [x, b₁, b₂, b₃, b₄].Nodup := by
    simp [o0, o1, o2, o3, Ne.symm o4, n1, n2, n3, n4, n5]
  have hb1 := A2.adj; have hb2 := A3.adj; have hb3 := A4.adj; have hb4 := A5.adj
  have only : ∀ r, T.Adj a r ↔ r = x ∨ r = b₁ ∨ r = b₂ ∨ r = b₃ ∨ r = b₄ := by
    intro r; constructor
    · intro hr
      obtain ⟨w, hw⟩ := Four14.exF hr
      rcases hall r w hw with h | h | h | h | h | h | h | h | h | h <;> rw [h.1] <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- once round the link
  obtain ⟨p', q', m, hp', hq', hpq', hm1, hm2, hmo, hxm, -⟩ := hG.merger hU hax hx
  have hxbm : T.F x b₁ m ∧ T.F x b₄ m := by
    have h6 : p' = b₁ ∨ p' = b₄ := by
      by_cases e : p' = b₁
      · exact .inl e
      · exact .inr (A1.uniq hp' A5.swap e (Ne.symm n4))
    have h7 : q' = b₁ ∨ q' = b₄ := by
      by_cases e : q' = b₁
      · exact .inl e
      · exact .inr (A1.uniq hq' A5.swap e (Ne.symm n4))
    rcases h6 with rfl | rfl <;> rcases h7 with rfl | rfl
    · exact absurd rfl hpq'
    · exact ⟨hm1, hm2⟩
    · exact ⟨hm2, hm1⟩
    · exact absurd rfl hpq'
  obtain ⟨hxb, hxf⟩ := hxbm
  have hma := (mem_E.1 hmo).1
  obtain ⟨j₁, k₁, p1, p2, p3, ⟨u1, u2, u3, u4⟩, N1⟩ := step6 (h6 b₁ hb1 (Ne.symm o0)) (p := x)
    (q := b₂) (by fx A1) (by fx A2) n1 (by fx hxb : T.F b₁ x m) hma
  obtain ⟨j₂, k₂, q1, q2, q3, ⟨v1, v2, v3, v4⟩, N2⟩ := step6 (h6 b₂ hb2 (Ne.symm n1)) (p := b₁)
    (q := b₃) (by fx A2) (by fx A3) n3 (by fx p3 : T.F b₂ b₁ k₁) u2
  obtain ⟨j₃, k₃, r1, r2, r3, ⟨w1, w2, w3, w4⟩, N3⟩ := step6 (h6 b₃ hb3 (Ne.symm n2)) (p := b₂)
    (q := b₄) (by fx A3) (by fx A4) n5 (by fx q3 : T.F b₃ b₂ k₂) v2
  obtain ⟨j₄, m', s1, s2, s3, ⟨x1, x2, x3, x4⟩, N4⟩ := step6 (h6 b₄ hb4 o4) (p := b₃)
    (q := x) (by fx A4) (by fx A5) (Ne.symm n2) (by fx r3 : T.F b₄ b₃ k₃) w2
  obtain rfl : m' = m := (by fx A5 : T.F b₄ x a).uniq s3.swap (by fx hxf : T.F b₄ x m) x2 hma
  have outE : ∀ {r z w}, T.F a r z → T.F r z w → w ≠ a → w ∈ T.out a := by
    intro r z w h1 h2 h3
    obtain ⟨w', h4, h5⟩ := hG.third h1
    have : w' = w := (by fx h1 : T.F r z a).uniq h5 h2 (mem_E.1 h4).1 h3
    exact this ▸ h4
  -- an intervening neighbor is outside the star
  have inE : ∀ {b u w j}, T.F a b u → T.F a b w → u ≠ w → T.Adj b j → j ≠ a → j ≠ u → j ≠ w →
      j ∈ T.out a := by
    intro b u w j h1 h2 huw hbj hja hju hjw
    refine mem_E.2 ⟨hja, fun haj => ?_⟩
    have h6 : T.F a b j := Four14.of_mem (hG.tri a b j h1.adj hbj haj)
    exact hjw (h1.uniq h6 h2 hju (Ne.symm huw))
  have o1' : k₁ ∈ T.out a := outE A2 p3.swap u2
  have o2' : k₂ ∈ T.out a := outE A3 q3.swap v2
  have o3' : k₃ ∈ T.out a := outE A4 r3.swap w2
  have i1 : j₁ ∈ T.out a := inE A1.swap A2 n1 p2.adj u1 u3 u4
  have i2 : j₂ ∈ T.out a := inE A2.swap A3 n3 q2.adj v1 v3 v4
  have i3 : j₃ ∈ T.out a := inE A3.swap A4 n5 r2.adj w1 w3 w4
  have i4 : j₄ ∈ T.out a := inE A4.swap A5 (Ne.symm n2) s2.adj x1 x3 x4
  have nout : ∀ {z u}, z ∈ T.out a → T.Adj a u → z ≠ u := fun h1 h2 e => (mem_E.1 h1).2 (e ▸ h2)
  have na : ∀ {z}, z ∈ T.out a → z ≠ a := fun h1 => (mem_E.1 h1).1
  have Mx : ∀ z ∈ T.out a, T.Adj z x ↔ z = m' := fun z hz =>
    ⟨fun h => hxm z hz h.symm, fun e => e ▸ hxb.swap.adj.symm⟩
  have six : ∀ {r u v s t w}, T.Adj a u → T.Adj a v → T.Adj r s → T.Adj r t → T.Adj r w →
      (∀ z, T.Adj r z → z = a ∨ z = u ∨ z = s ∨ z = t ∨ z = w ∨ z = v) →
      ∀ z ∈ T.out a, T.Adj z r ↔ z = s ∨ z = t ∨ z = w := fun h1 h2 h3 h4 h5 hN z hz =>
    ⟨fun h => by
      rcases hN z h.symm with h | h | h | h | h | h
      exacts [absurd h (na hz), absurd h (nout hz h1), .inl h, .inr (.inl h), .inr (.inr h),
        absurd h (nout hz h2)], by
      rintro (rfl | rfl | rfl) <;> exact Adj.symm (by assumption)⟩
  have M1 := six hax hb2 p1.adj p2.adj p3.adj N1
  have M2 := six hb1 hb3 q1.adj q2.adj q3.adj N2
  have M3 := six hb2 hb4 r1.adj r2.adj r3.adj N3
  have M4 := six hb3 hax s1.adj s2.adj s3.adj N4
  have hcard : (T.ring a).card = 8 := by
    have h7 := hG.ring_card eulerSides h2
    rw [← Finset.add_sum_erase _ _ (mem_R.2 hax), Finset.sum_congr rfl fun v hv => by
        obtain ⟨h9, h10⟩ := Finset.mem_erase.1 hv
        exact h6 v (mem_R.1 h10) h9, Finset.sum_const, Finset.card_erase_of_mem (mem_R.2 hax),
      card_R, ha, hx] at h7
    simp only [smul_eq_mul] at h7
    omega
  have hsub : T.ring a ⊆ {m', j₁, k₁, j₂, k₂, j₃, k₃, j₄} := by
    intro z hz
    obtain ⟨hz, h6⟩ := Finset.mem_filter.1 hz
    obtain ⟨r, hr, hzr⟩ := T.k_pos.1 h6
    rcases mem_N.1 hr with rfl | hr
    · exact absurd hzr.symm (mem_E.1 hz).2
    rcases (only r).1 hr with rfl | rfl | rfl | rfl | rfl
    · rw [(Mx z hz).1 hzr]; simp
    · rcases (M1 z hz).1 hzr with h | h | h <;> rw [h] <;> simp
    · rcases (M2 z hz).1 hzr with h | h | h <;> rw [h] <;> simp
    · rcases (M3 z hz).1 hzr with h | h | h <;> rw [h] <;> simp
    · rcases (M4 z hz).1 hzr with h | h | h <;> rw [h] <;> simp
  have hle8 : ({m', j₁, k₁, j₂, k₂, j₃, k₃, j₄} : Finset (Fin n)).card ≤ 8 := by
    have := Multiset.toFinset_card_le ({m', j₁, k₁, j₂, k₂, j₃, k₃, j₄} : Multiset (Fin n))
    refine le_trans (le_of_eq ?_) this
    congr 1; ext z; simp
  have hring := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle8)
  have hnd : [m', j₁, k₁, j₂, k₂, j₃, k₃, j₄].Nodup := by
    have h6 : (({m', j₁, k₁, j₂, k₂, j₃, k₃, j₄} : Multiset (Fin n)).toFinset).card = 8 := by
      rw [← hcard, hring]; congr 1; ext z; simp
    exact Multiset.toFinset_card_eq_card_iff_nodup.1 h6
  have hmem : ∀ z ∈ [m', j₁, k₁, j₂, k₂, j₃, k₃, j₄], z ∈ T.out a := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨hmo, i1, o1', i2, o2', i3, o3', i4⟩
  have tab := fun r hr => table8 (T.Adj · ·) hnA hnd (fun z hz => Mx z (hmem z hz))
    (fun z hz => M1 z (hmem z hz)) (fun z hz => M2 z (hmem z hz)) (fun z hz => M3 z (hmem z hz))
    (fun z hz => M4 z (hmem z hz)) r ((only r).1 hr)
  have deg_of : ∀ {z} (_ : z ∈ T.out a) (s : Finset (Fin n)), (∀ r ∈ s, T.Adj a r) →
      (∀ r, T.Adj a r → (T.Adj z r ↔ r ∈ s)) → T.k (T.out a) z + s.card = T.deg z := by
    intro z hz s h1 h2
    have := T.deg_split a z; have := k_star_of hz h1 h2; omega
  refine ⟨b₁, b₂, b₃, b₄, m', j₁, k₁, j₂, k₂, j₃, k₃, j₄, ⟨A1, A2, A3, A4, A5⟩, hring, hcard,
    ⟨p1.adj', p2.adj', q1.adj', q2.adj', r1.adj', r2.adj', s1.adj', s2.adj'⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := deg_of hmo {b₄, x, b₁} (by simp [hb4, hax, hb1]) fun r hr => by simpa using (tab r hr).1
    rwa [Finset.card_eq_three.2 ⟨b₄, x, b₁, o4, Ne.symm n4, o0, rfl⟩] at this
  · exact deg_of i1 {b₁} (by simp [hb1]) fun r hr => by simpa using (tab r hr).2.1
  · have := deg_of o1' {b₁, b₂} (by simp [hb1, hb2]) fun r hr => by simpa using (tab r hr).2.2.1
    rwa [Finset.card_pair o1] at this
  · exact deg_of i2 {b₂} (by simp [hb2]) fun r hr => by simpa using (tab r hr).2.2.2.1
  · have := deg_of o2' {b₂, b₃} (by simp [hb2, hb3]) fun r hr => by
      simpa using (tab r hr).2.2.2.2.1
    rwa [Finset.card_pair o2] at this
  · exact deg_of i3 {b₃} (by simp [hb3]) fun r hr => by simpa using (tab r hr).2.2.2.2.2.1
  · have := deg_of o3' {b₃, b₄} (by simp [hb3, hb4]) fun r hr => by
      simpa using (tab r hr).2.2.2.2.2.2.1
    rwa [Finset.card_pair o3] at this
  · exact deg_of i4 {b₄} (by simp [hb4]) fun r hr => by simpa using (tab r hr).2.2.2.2.2.2.2

/-- With degree five everywhere on the octagon the degrees in the polygon are
`2, 4, 3, 4, 3, 4, 3, 4`; a member of degree four (the remaining exception) has one less. -/
theorem Octagon.printed {x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄ : Fin n}
    (h : T.Octagon a x b₁ b₂ b₃ b₄ m j₁ k₁ j₂ k₂ j₃ k₃ j₄) (δ : Fin n → ℕ)
    (h5 : ∀ z ∈ T.ring a, T.deg z + δ z = 5) :
    [m, j₁, k₁, j₂, k₂, j₃, k₃, j₄].map (fun z => T.k (T.out a) z + δ z) =
      [2, 4, 3, 4, 3, 4, 3, 4] := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := h.degrees
  rw [h.ring] at h5
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h5
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h5
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end KeplerHand.SphereTri
