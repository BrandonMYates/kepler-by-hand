module

public import KeplerHand.Tri.Flag

/-! Two vertices of degree four joined by an edge, in a triangulation on twelve vertices without
separating triangles. The six vertices away from the two stars are counted by degrees: a vertex
`h` whose neighbors in some set `N` each have two further neighbors in `N` has no others. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
open Finset
open scoped Classical
variable {n : ℕ} {T : SphereTri n}

/-- the number of neighbors of `v` in `S` -/
noncomputable def nb (T : SphereTri n) (v : Fin n) (S : Finset (Fin n)) : ℕ := (S.filter (T.Adj v)).card

theorem card_opp {v a : Fin n} (h : T.Adj v a) : (univ.filter fun b => T.Tri v a b).card = 2 := by
  obtain ⟨c, hc⟩ := h.tri
  obtain ⟨d, hdc, hd, hu⟩ := hc.other
  rw [card_eq_two]
  refine ⟨c, d, hdc.symm, ?_⟩
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨hu e, ?_⟩
  rintro (rfl | rfl) <;> assumption

/-- The degree is the number of neighbors. -/
theorem deg_eq_nb (v : Fin n) : T.deg v = T.nb v univ := by
  have h1 : ∑ f ∈ T.faces.filter (v ∈ ·), (univ.filter fun a => a ∈ f ∧ a ≠ v).card = 2 * T.deg v := by
    rw [deg, mul_comm, ← smul_eq_mul]
    refine sum_eq_card_nsmul fun f hf => ?_
    obtain ⟨hf, hv⟩ := mem_filter.1 hf
    have : (univ.filter fun a => a ∈ f ∧ a ≠ v) = f.erase v := by ext; simp [and_comm]
    rw [this, card_erase_of_mem hv, T.card_face f hf]
  have h2 : ∑ a ∈ univ.filter (T.Adj v), ((T.faces.filter (v ∈ ·)).filter fun f => a ∈ f ∧ a ≠ v).card =
      2 * T.nb v univ := by
    rw [nb, mul_comm, ← smul_eq_mul]
    refine sum_eq_card_nsmul fun a ha => ?_
    obtain ⟨hne, f, hf, h1, h2⟩ := (mem_filter.1 ha).2
    rw [← T.edge_two f hf {v, a} (by simp [insert_subset_iff, h1, h2]) (card_pair hne)]
    congr 1; ext g
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
    have := hne.symm
    tauto
  have h3 : ∑ f ∈ T.faces.filter (v ∈ ·), (univ.filter fun a => a ∈ f ∧ a ≠ v).card =
      ∑ a ∈ univ.filter (T.Adj v), ((T.faces.filter (v ∈ ·)).filter fun f => a ∈ f ∧ a ≠ v).card := by
    simp only [card_filter]
    rw [sum_comm]
    symm
    refine sum_subset (subset_univ _) fun a _ ha => ?_
    refine sum_eq_zero fun f hf => ite_eq_right fun h => ha ?_
    obtain ⟨hf, hv⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨mem_univ _, h.2.symm, f, hf, hv, h.1⟩
  omega

theorem nb_union {v : Fin n} {A B : Finset (Fin n)} (h : Disjoint A B) :
    T.nb v (A ∪ B) = T.nb v A + T.nb v B := by
  unfold nb
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem nb_insert {v x : Fin n} {A : Finset (Fin n)} (h : x ∉ A) :
    T.nb v (insert x A) = T.nb v A + if T.Adj v x then 1 else 0 := by
  unfold nb
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h' => h (mem_filter.1 h').1)]
  · rfl

theorem sum_nb_comm (A B : Finset (Fin n)) : ∑ a ∈ A, T.nb a B = ∑ b ∈ B, T.nb b A := by
  simp only [nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  exact if_congr ⟨Adj.symm, Adj.symm⟩ rfl rfl

theorem nb_le (v : Fin n) (S : Finset (Fin n)) : T.nb v S ≤ S.card := card_filter_le _ _

/-- Among the neighbors of `h`, each has at most two others as neighbors. -/
theorem Flag.nb_le_two (hF : T.Flag) {h u : Fin n} {N : Finset (Fin n)} (hN : ∀ x ∈ N, T.Adj h x)
    (hu : T.Adj h u) : T.nb u N ≤ 2 := by
  rw [← card_opp hu]
  refine card_le_card fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨mem_univ _, hF h u x hu h2 (hN x h1)⟩

/-- If each vertex of `N` has two neighbors in `N`, the link of `h` lies in `N`. -/
theorem Flag.deg_le (hF : T.Flag) {h : Fin n} {N : Finset (Fin n)} (hne : N.Nonempty)
    (hN : ∀ x ∈ N, T.Adj h x) (h2 : ∀ x ∈ N, 2 ≤ T.nb x N) : T.deg h ≤ N.card := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq⟩ := (hN p hp).tri
  have cl := link_closed4A N hp hq (by
    intro a b hab ha
    have hsub : N.filter (T.Adj a) ⊆ univ.filter fun b => T.Tri h a b := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, hF h a x (hN a ha) h2 (hN x h1)⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [card_opp (hN a ha)]; exact h2 a ha)
    have : b ∈ N.filter (T.Adj a) := by rw [heq]; exact mem_filter.2 ⟨mem_univ _, hab⟩
    exact (mem_filter.1 this).1)
  rw [deg_eq_nb]
  refine card_le_card fun x hx => ?_
  obtain ⟨y, hy⟩ := (mem_filter.1 hx).2.tri
  exact cl x y hy

/-- Four neighbors of `h` with eight ordered adjacencies are the whole link. -/
theorem Flag.deg_le_four (hF : T.Flag) {h : Fin n} {N : Finset (Fin n)} (hc : N.card = 4)
    (hN : ∀ x ∈ N, T.Adj h x) (h8 : 8 ≤ ∑ x ∈ N, T.nb x N) : T.deg h ≤ 4 := by
  rw [← hc]
  refine hF.deg_le (card_pos.1 (by omega)) hN fun x hx => ?_
  by_contra hcon
  have h1 := add_sum_erase N (fun x => T.nb x N) hx
  have h2 : ∑ y ∈ N.erase x, T.nb y N ≤ (N.erase x).card * 2 :=
    sum_le_card_nsmul _ _ _ fun y hy => hF.nb_le_two hN (hN y (mem_of_mem_erase hy))
  rw [card_erase_of_mem hx, hc] at h2
  omega

/-- Sum of the inner degrees after taking out one vertex. -/
theorem sum_nb_insert {x : Fin n} {A : Finset (Fin n)} (h : x ∉ A) :
    ∑ u ∈ insert x A, T.nb u (insert x A) = 2 * T.nb x A + ∑ u ∈ A, T.nb u A := by
  have e1 : T.nb x (insert x A) = T.nb x A := by
    rw [nb_insert h, ite_eq_right (fun h => h.1 rfl), add_zero]
  have e2 : ∑ u ∈ A, T.nb u (insert x A) = ∑ u ∈ A, T.nb u A + T.nb x A := by
    simp only [nb_insert h, sum_add_distrib]
    congr 1
    rw [nb, card_filter]
    exact sum_congr rfl fun a _ => if_congr ⟨Adj.symm, Adj.symm⟩ rfl rfl
  rw [sum_insert h, e1, e2]; ring

theorem exists_large {A : Finset (Fin n)} {k : ℕ} (h : A.card * k < ∑ u ∈ A, T.nb u A) :
    ∃ x ∈ A, k < T.nb x A := by
  by_contra hcon
  push Not at hcon
  have := sum_le_card_nsmul A (fun u => T.nb u A) k hcon
  simp only [smul_eq_mul] at this
  omega

theorem nb_all {x : Fin n} {A : Finset (Fin n)} (h : A.card ≤ T.nb x A) : ∀ u ∈ A, T.Adj x u := by
  have := eq_of_subset_of_card_le (filter_subset (T.Adj x) A) h
  intro u hu
  rw [← this] at hu
  exact (mem_filter.1 hu).2

/-- Five vertices with eight inner edges contain one of degree four. -/
theorem Flag.five (hF : T.Flag) {A : Finset (Fin n)} (hc : A.card = 5)
    (h : 16 ≤ ∑ u ∈ A, T.nb u A) : ∃ x ∈ A, T.deg x ≤ 4 := by
  obtain ⟨x, hx, h3⟩ := exists_large (T := T) (A := A) (k := 3) (by omega)
  obtain ⟨N, hN, rfl⟩ : ∃ N, x ∉ N ∧ insert x N = A := ⟨A.erase x, notMem_erase _ _, insert_erase hx⟩
  rw [card_insert_of_notMem hN] at hc
  rw [nb_insert hN, ite_eq_right (fun h => h.1 rfl)] at h3
  rw [sum_nb_insert hN] at h
  have := T.nb_le x N
  exact ⟨x, hx, hF.deg_le_four (N := N) (by omega) (nb_all (by omega)) (by omega)⟩

/-- Six vertices with eleven inner edges contain one of degree four. -/
theorem Flag.six (hF : T.Flag) {A : Finset (Fin n)} (hc : A.card = 6)
    (h : 22 ≤ ∑ u ∈ A, T.nb u A) : ∃ x ∈ A, T.deg x ≤ 4 := by
  obtain ⟨x, hx, h3⟩ := exists_large (T := T) (A := A) (k := 3) (by omega)
  obtain ⟨M, hM, rfl⟩ : ∃ N, x ∉ N ∧ insert x N = A := ⟨A.erase x, notMem_erase _ _, insert_erase hx⟩
  rw [card_insert_of_notMem hM] at hc
  rw [nb_insert hM, ite_eq_right (fun h => h.1 rfl)] at h3
  rw [sum_nb_insert hM] at h
  have h5 := T.nb_le x M
  -- not all five others are neighbors of `x`
  by_cases hall : T.nb x M = 5
  · have hN := nb_all (T := T) (x := x) (A := M) (by omega)
    have := sum_le_card_nsmul M (fun u => T.nb u M) 2 fun u hu => hF.nb_le_two hN (hN u hu)
    simp only [smul_eq_mul] at this
    omega
  have h4 : T.nb x M = 4 := by omega
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ M, ¬ T.Adj x z := by
    by_contra hcon
    push Not at hcon
    apply hall
    rw [nb, filter_true_of_mem hcon]; omega
  obtain ⟨N, hzN, rfl⟩ : ∃ N, z ∉ N ∧ insert z N = M := ⟨M.erase z, notMem_erase _ _, insert_erase hz⟩
  rw [card_insert_of_notMem hzN] at hc
  rw [nb_insert hzN, ite_eq_right hxz] at h4
  rw [nb_insert hzN, ite_eq_right hxz, sum_nb_insert hzN] at h
  have hxN := nb_all (T := T) (x := x) (A := N) (by omega)
  by_cases h8 : 8 ≤ ∑ u ∈ N, T.nb u N
  · exact ⟨x, hx, hF.deg_le_four (by omega) hxN h8⟩
  have hz4 := T.nb_le z N
  have hzN' := nb_all (T := T) (x := z) (A := N) (by omega)
  obtain ⟨y, hy, hy1⟩ := exists_large (T := T) (A := N) (k := 1) (by omega)
  -- `y` sees `x`, `z` and two further `p`, `q`
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hy1
  obtain ⟨hp, hyp⟩ := mem_filter.1 hp
  obtain ⟨hq, hyq⟩ := mem_filter.1 hq
  have hxM : x ≠ z := fun e => hM (by simp [e])
  have two : ∀ {S : Finset (Fin n)} {w u v : Fin n}, u ∈ S → v ∈ S → u ≠ v → T.Adj w u → T.Adj w v →
      2 ≤ T.nb w S := fun h1 h2 h3 h4 h5 =>
    one_lt_card.2 ⟨_, mem_filter.2 ⟨h1, h4⟩, _, mem_filter.2 ⟨h2, h5⟩, h3⟩
  refine ⟨y, by simp [hy], (hF.deg_le (h := y) (N := {x, z, p, q}) ⟨x, by simp⟩ ?_ ?_).trans card_le_four⟩
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [(hxN y hy).symm, (hzN' y hy).symm, hyp, hyq]
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact two (u := p) (v := q) (by simp) (by simp) hpq (hxN _ hp) (hxN _ hq)
    · exact two (u := p) (v := q) (by simp) (by simp) hpq (hzN' _ hp) (hzN' _ hq)
    · exact two (u := x) (v := z) (by simp) (by simp) hxM (hxN _ hp).symm (hzN' _ hp).symm
    · exact two (u := x) (v := z) (by simp) (by simp) hxM (hxN _ hq).symm (hzN' _ hq).symm

/-- Two joined vertices `b c`, with links `(c, a, s, p)` and `(b, a, q, p)`. -/
structure LowPair (T : SphereTri n) (b c a p s q : Fin n) : Prop where
  bca : T.Tri b c a
  bcp : T.Tri b c p
  bas : T.Tri b a s
  bsp : T.Tri b s p
  caq : T.Tri c a q
  cqp : T.Tri c q p
  ap : a ≠ p
  sc : s ≠ c
  qb : q ≠ b

theorem Flag.exists_low_pair (hF : T.Flag) {b c : Fin n} (h : T.Adj b c) (hb : T.deg b = 4)
    (hc : T.deg c = 4) : ∃ a p s q, T.LowPair b c a p s q := by
  obtain ⟨a, ha⟩ := h.tri
  obtain ⟨p, hpa, hp, hup⟩ := ha.other
  have key : ∀ {v w : Fin n}, T.deg v = 4 → T.Tri v w a → T.Tri v w p →
      ∃ s, s ≠ w ∧ T.Tri v a s ∧ T.Tri v s p := by
    intro v w hv h1 h2
    obtain ⟨s, hs, hs1, -⟩ := h1.swap.other
    obtain ⟨t, ht, ht1, -⟩ := h2.swap.other
    have hsp : s ≠ p := by
      rintro rfl
      have := hF.deg_le (h := v) (N := {w, a, s}) ⟨w, by simp⟩ (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [h1.adj, h1.swap.adj, h2.swap.adj]) (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        have two : ∀ {S : Finset (Fin n)} {w u v : Fin n}, u ∈ S → v ∈ S → u ≠ v → T.Adj w u → T.Adj w v →
            2 ≤ T.nb w S := fun h1 h2 h3 h4 h5 =>
          one_lt_card.2 ⟨_, mem_filter.2 ⟨h1, h4⟩, _, mem_filter.2 ⟨h2, h5⟩, h3⟩
        rcases hx with rfl | rfl | rfl
        · exact two (u := a) (v := s) (by simp) (by simp) hpa.symm h1.rot.adj h2.rot.adj
        · exact two (u := w) (v := s) (by simp) (by simp) h2.ne.2.1 h1.swap.rot.adj hs1.rot.adj
        · exact two (u := w) (v := a) (by simp) (by simp) h1.ne.2.1 h2.swap.rot.adj hs1.swap.rot.adj)
      have h3 : ({w, a, s} : Finset (Fin n)).card ≤ 3 := card_le_three
      omega
    refine ⟨s, hs, hs1, ?_⟩
    by_contra hcon
    have hst : s ≠ t := by rintro rfl; exact hcon ht1.swap
    have hta : t ≠ a := by
      rintro rfl
      rcases h1.swap.two hs1 hs.symm ht1.swap with e | e
      exacts [h2.ne.2.1 e.symm, hsp e.symm]
    -- five neighbors
    have h5 : ({w, a, p, s, t} : Finset (Fin n)).card ≤ T.deg v := by
      rw [deg_eq_nb]
      refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [h1.adj, h1.swap.adj, h2.swap.adj, hs1.swap.adj, ht1.swap.adj]
    have e5 : ({w, a, p, s, t} : Finset (Fin n)).card = 5 := by
      have := h1.ne.2.1; have := h2.ne.2.1; have := hs1.ne.2.1; have := ht1.ne.2.1
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hst] <;>
        simp only [mem_insert, mem_singleton, not_or]
      · exact ⟨hsp.symm, ht1.ne.2.1⟩
      · exact ⟨hpa.symm, hs1.ne.2.1, hta.symm⟩
      · exact ⟨h1.ne.2.1, h2.ne.2.1, hs.symm, ht.symm⟩
    omega
  obtain ⟨s, h1, h2, h3⟩ := key hb ha hp
  obtain ⟨q, h4, h5, h6⟩ := key hc ha.swap.rot.rot hp.swap.rot.rot
  exact ⟨a, p, s, q, ha, hp, h2, h3, h5, h6, hpa.symm, h1, h4⟩

section
variable {b c a p s q : Fin n} (L : T.LowPair b c a p s q)
include L

/-- `a p` is not an edge, and `s ≠ q`. -/
theorem LowPair.nap (hF : T.Flag) : ¬ T.Adj a p := fun h => by
  have h1 := hF b a p L.bca.swap.adj h L.bcp.swap.adj
  rcases L.bca.swap.two L.bas L.sc.symm h1 with e | e
  · exact L.bcp.ne.2.1 e.symm
  · exact L.bsp.ne.2.1 e.symm

theorem LowPair.sq (hF : T.Flag) : s ≠ q := by
  rintro rfl
  have h1 := hF b c s L.bca.adj L.caq.swap.adj L.bsp.adj
  rcases L.bca.two L.bcp L.ap h1 with e | e
  · exact L.bas.ne.2.1 e.symm
  · exact L.bsp.ne.2.1 e

/-- If `s q` is an edge then `a` and `p` have degree four as well. -/
theorem LowPair.of_sq (hF : T.Flag) (h : T.Adj s q) : T.deg a ≤ 4 ∧ T.deg p ≤ 4 := by
  have two : ∀ {S : Finset (Fin n)} {w u v : Fin n}, u ∈ S → v ∈ S → u ≠ v → T.Adj w u → T.Adj w v →
      2 ≤ T.nb w S := fun h1 h2 h3 h4 h5 =>
    one_lt_card.2 ⟨_, mem_filter.2 ⟨h1, h4⟩, _, mem_filter.2 ⟨h2, h5⟩, h3⟩
  have key : ∀ x, T.Adj b x → T.Adj c x → T.Adj s x → T.Adj q x → T.deg x ≤ 4 := by
    intro x h1 h2 h3 h4
    refine (hF.deg_le (h := x) (N := {b, c, s, q}) ⟨b, by simp⟩ ?_ ?_).trans card_le_four
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [h1.symm, h2.symm, h3.symm, h4.symm]
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact two (u := c) (v := s) (by simp) (by simp) L.sc.symm L.bca.adj L.bsp.adj
      · exact two (u := b) (v := q) (by simp) (by simp) L.qb.symm L.bca.adj.symm L.cqp.adj
      · exact two (u := b) (v := q) (by simp) (by simp) L.qb.symm L.bsp.adj.symm h
      · exact two (u := c) (v := s) (by simp) (by simp) L.sc.symm L.cqp.adj.symm h.symm
  exact ⟨key a L.bca.swap.adj L.caq.adj L.bas.rot.adj.symm L.caq.rot.adj.symm,
    key p L.bcp.swap.adj L.cqp.swap.adj L.bsp.rot.adj L.cqp.rot.adj⟩

/-- The six vertices of the two stars and at least eleven edges among them. -/
theorem LowPair.star (hF : T.Flag) : ({b, c, a, p, s, q} : Finset (Fin n)).card = 6 ∧
    22 ≤ ∑ u ∈ ({b, c, a, p, s, q} : Finset (Fin n)), T.nb u {b, c, a, p, s, q} := by
  have bc := L.bca.ne.1; have ba := L.bca.ne.2.2; have ca := L.bca.ne.2.1
  have bp := L.bcp.ne.2.2; have cp := L.bcp.ne.2.1; have as := L.bas.ne.2.1
  have bs := L.bas.ne.2.2; have sp := L.bsp.ne.2.1; have aq := L.caq.ne.2.1
  have cq := L.caq.ne.2.2; have qp := L.cqp.ne.2.1
  have ap := L.ap; have sc := L.sc; have qb := L.qb; have sq := L.sq hF
  have h3 : ∀ {v x y z : Fin n}, x ≠ y → x ≠ z → y ≠ z → T.Adj v x → T.Adj v y → T.Adj v z →
      ({x, y, z} : Finset (Fin n)) ⊆ {b, c, a, p, s, q} → 3 ≤ T.nb v {b, c, a, p, s, q} := by
    intro v x y z h1 h2 h3 h4 h5 h6 h7
    rw [← card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]
    refine card_le_card fun w hw => mem_filter.2 ⟨h7 hw, ?_⟩
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h4 : ∀ {v x y z w : Fin n}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w → T.Adj v x → T.Adj v y →
      T.Adj v z → T.Adj v w → ({x, y, z, w} : Finset (Fin n)) ⊆ {b, c, a, p, s, q} →
      4 ≤ T.nb v {b, c, a, p, s, q} := by
    intro v x y z w h1 h2 h3 h4 h5 h6 a1 a2 a3 a4 h7
    have e : ({x, y, z, w} : Finset (Fin n)).card = 4 := by
      rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_eq_three.2 ⟨y, z, w, h4, h5, h6, rfl⟩]
    rw [← e]
    refine card_le_card fun u hu => mem_filter.2 ⟨h7 hu, ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have sub4 : ∀ x y z w : Fin n, x ∈ ({b, c, a, p, s, q} : Finset (Fin n)) → y ∈ ({b, c, a, p, s, q} : Finset (Fin n)) →
      z ∈ ({b, c, a, p, s, q} : Finset (Fin n)) → w ∈ ({b, c, a, p, s, q} : Finset (Fin n)) →
      ({x, y, z, w} : Finset (Fin n)) ⊆ {b, c, a, p, s, q} := by
    intro x y z w h1 h2 h3 h4 u hu
    rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have sub3 : ∀ x y z : Fin n, x ∈ ({b, c, a, p, s, q} : Finset (Fin n)) → y ∈ ({b, c, a, p, s, q} : Finset (Fin n)) →
      z ∈ ({b, c, a, p, s, q} : Finset (Fin n)) → ({x, y, z} : Finset (Fin n)) ⊆ {b, c, a, p, s, q} := by
    intro x y z h1 h2 h3 u hu
    rw [mem_insert, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have d1 : 4 ≤ T.nb b {b, c, a, p, s, q} := h4 (x := c) (y := a) (z := p) (w := s) ca cp sc.symm ap as sp.symm
    L.bca.adj L.bas.adj L.bcp.swap.adj L.bsp.adj (sub4 _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  have d2 : 4 ≤ T.nb c {b, c, a, p, s, q} := h4 (x := b) (y := a) (z := p) (w := q) ba bp qb.symm ap aq qp.symm
    L.bca.adj.symm L.caq.adj L.cqp.swap.adj L.cqp.adj (sub4 _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  have d3 : 4 ≤ T.nb a {b, c, a, p, s, q} := h4 (x := b) (y := c) (z := s) (w := q) bc bs qb.symm sc.symm cq sq
    L.bas.adj.symm L.caq.adj.symm L.bas.rot.adj L.caq.rot.adj (sub4 _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  have d4 : 4 ≤ T.nb p {b, c, a, p, s, q} := h4 (x := b) (y := c) (z := s) (w := q) bc bs qb.symm sc.symm cq sq
    L.bsp.swap.adj.symm L.cqp.swap.adj.symm L.bsp.rot.adj.symm L.cqp.rot.adj.symm
    (sub4 _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  have d5 : 3 ≤ T.nb s {b, c, a, p, s, q} := h3 (x := b) (y := a) (z := p) ba bp ap
    L.bsp.adj.symm L.bas.rot.adj.symm L.bsp.rot.adj (sub3 _ _ _ (by simp) (by simp) (by simp))
  have d6 : 3 ≤ T.nb q {b, c, a, p, s, q} := h3 (x := c) (y := a) (z := p) ca cp ap
    L.cqp.adj.symm L.caq.rot.adj.symm L.cqp.rot.adj (sub3 _ _ _ (by simp) (by simp) (by simp))
  have n5 : s ∉ ({q} : Finset (Fin n)) := by simp [sq]
  have n4 : p ∉ ({s, q} : Finset (Fin n)) := by simp [sp.symm, qp.symm]
  have n3 : a ∉ ({p, s, q} : Finset (Fin n)) := by simp [ap, as, aq]
  have n2 : c ∉ ({a, p, s, q} : Finset (Fin n)) := by simp [ca, cp, sc.symm, cq]
  have n1 : b ∉ ({c, a, p, s, q} : Finset (Fin n)) := by simp [bc, ba, bp, bs, qb.symm]
  constructor
  · rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_insert_of_notMem n3,
      card_insert_of_notMem n4, card_insert_of_notMem n5, card_singleton]
  · have key : ∀ K : Finset (Fin n), 4 ≤ T.nb b K → 4 ≤ T.nb c K → 4 ≤ T.nb a K → 4 ≤ T.nb p K →
        3 ≤ T.nb s K → 3 ≤ T.nb q K → 22 ≤ ∑ u ∈ ({b, c, a, p, s, q} : Finset (Fin n)), T.nb u K := by
      intro K e1 e2 e3 e4 e5 e6
      rw [sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5, sum_singleton]
      omega
    exact key _ d1 d2 d3 d4 d5 d6

end

/-- On twelve vertices, the inner degrees of the six vertices off the stars. -/
theorem LowPair.outside {T : SphereTri 12} {b c a p s q : Fin 12} (L : T.LowPair b c a p s q)
    (hF : T.Flag) {W : Finset (Fin 12)} (hW : W = ({b, c, a, p, s, q} : Finset (Fin 12))ᶜ) :
    W.card = 6 ∧ 2 * ∑ u ∈ W, T.deg u ≤ ∑ u ∈ W, T.nb u W + 38 := by
  obtain ⟨h1, h2⟩ := L.star hF
  subst hW
  generalize ({b, c, a, p, s, q} : Finset (Fin 12)) = K at h1 h2 ⊢
  refine ⟨by rw [card_compl, h1]; rfl, ?_⟩
  have hd : ∀ v, T.deg v = T.nb v K + T.nb v Kᶜ := fun v => by
    rw [deg_eq_nb, ← nb_union disjoint_compl_right, union_compl]
  have h3 := T.sum_deg
  rw [← sum_add_sum_compl K] at h3
  have h4 := T.sum_nb_comm K Kᶜ
  have h5 : ∑ u ∈ K, T.deg u = ∑ u ∈ K, T.nb u K + ∑ u ∈ K, T.nb u Kᶜ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => hd v
  have h6 : ∑ u ∈ Kᶜ, T.deg u = ∑ u ∈ Kᶜ, T.nb u K + ∑ u ∈ Kᶜ, T.nb u Kᶜ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => hd v
  omega

/-- Two vertices of degree four are not joined if all others have degree at least five. -/
theorem no_adj_lows {T : SphereTri 12} (hF : T.Flag) {b c a p s q : Fin 12} (L : T.LowPair b c a p s q)
    (h5 : ∀ v, v ≠ b → v ≠ c → 5 ≤ T.deg v) : False := by
  obtain ⟨h1, h2⟩ := L.outside hF rfl
  have hout : ∀ v ∈ ({b, c, a, p, s, q} : Finset (Fin 12))ᶜ, 5 ≤ T.deg v := fun v hv => by
    rw [mem_compl, mem_insert, mem_insert] at hv
    push Not at hv
    exact h5 v hv.1 hv.2.1
  have h3 := card_nsmul_le_sum _ (fun v => T.deg v) 5 hout
  rw [h1, smul_eq_mul] at h3
  obtain ⟨x, hx, hx4⟩ := hF.six h1 (by omega)
  have := hout x hx
  omega

/-- A third vertex `X` of degree four is not opposite `a s p q` across an edge of that cycle. -/
theorem far_low {T : SphereTri 12} (hF : T.Flag) {b c a p s q X : Fin 12} (L : T.LowPair b c a p s q)
    (hXb : X ≠ b) (hXc : X ≠ c) (hX : T.deg X = 4) (h5 : ∀ v, v ≠ b → v ≠ c → v ≠ X → 5 ≤ T.deg v) :
    ¬ T.Tri X a s ∧ ¬ T.Tri X s p ∧ ¬ T.Tri X p q ∧ ¬ T.Tri X q a := by
  have hap := L.nap hF
  have hsq : ¬ T.Adj s q := fun h => by
    obtain ⟨h1, h2⟩ := L.of_sq hF h
    by_cases e : a = X
    · have := h5 p L.bcp.ne.2.2.symm L.bcp.ne.2.1.symm (fun e' => L.ap (e.trans e'.symm)); omega
    · have := h5 a L.bca.ne.2.2.symm L.bca.ne.2.1.symm e; omega
  -- `X` is off the stars and sees at most one of them
  have key : ∀ u v, u ∈ ({a, p, s, q} : Finset (Fin 12)) → v ∈ ({a, p, s, q} : Finset (Fin 12)) → u ≠ v →
      T.Adj X u → T.Adj X v → X ∈ ({b, c, a, p, s, q} : Finset (Fin 12))ᶜ → False := by
    intro u v hu hv huv h1 h2 hXW
    obtain ⟨c1, c2⟩ := L.outside hF rfl
    have hK : ∀ w, w ∈ ({a, p, s, q} : Finset (Fin 12)) → w ∈ ({b, c, a, p, s, q} : Finset (Fin 12)) :=
      fun w hw => mem_insert_of_mem (mem_insert_of_mem hw)
    have hout : ∀ v ∈ ({b, c, a, p, s, q} : Finset (Fin 12))ᶜ, v ≠ X → 5 ≤ T.deg v := fun v hv h => by
      rw [mem_compl, mem_insert, mem_insert] at hv
      push Not at hv
      exact h5 v hv.1 hv.2.1 h
    have huK := hK u hu
    have hvK := hK v hv
    generalize ({b, c, a, p, s, q} : Finset (Fin 12)) = K at c1 c2 hXW hout huK hvK
    have hd : T.deg X = T.nb X K + T.nb X Kᶜ := by
      rw [deg_eq_nb, ← nb_union disjoint_compl_right, union_compl]
    have h2K : 2 ≤ T.nb X K :=
      one_lt_card.2 ⟨u, mem_filter.2 ⟨huK, h1⟩, v, mem_filter.2 ⟨hvK, h2⟩, huv⟩
    obtain ⟨N, hN, hNe⟩ : ∃ N, X ∉ N ∧ insert X N = Kᶜ :=
      ⟨Kᶜ.erase X, notMem_erase _ _, insert_erase hXW⟩
    rw [← hNe] at c1 c2 hd hout
    rw [card_insert_of_notMem hN] at c1
    rw [nb_insert hN, ite_eq_right (fun h => h.1 rfl)] at hd
    rw [sum_nb_insert hN, sum_insert hN] at c2
    have hN5 : ∀ v ∈ N, 5 ≤ T.deg v := fun v hv =>
      hout v (mem_insert_of_mem hv) (fun e => hN (e ▸ hv))
    have h3 := card_nsmul_le_sum N (fun v => T.deg v) 5 hN5
    rw [smul_eq_mul] at h3
    obtain ⟨x, hx, hx4⟩ := hF.five (A := N) (by omega) (by omega)
    have := hN5 x hx
    omega
  have off : X ≠ a → X ≠ p → X ≠ s → X ≠ q → X ∈ ({b, c, a, p, s, q} : Finset (Fin 12))ᶜ := by
    intro h1 h2 h3 h4
    rw [mem_compl]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hXb, hXc, h1, h2, h3, h4⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    refine key _ _ ?_ ?_ h.ne.2.1 h.adj h.swap.adj (off ?_ ?_ ?_ ?_) <;>
    first
    | (simp; done)
    | (rintro rfl
       first
       | exact h.ne.1 rfl
       | exact h.ne.2.2 rfl
       | exact hap h.adj
       | exact hap h.adj.symm
       | exact hap h.swap.adj
       | exact hap h.swap.adj.symm
       | exact hsq h.adj
       | exact hsq h.adj.symm
       | exact hsq h.swap.adj
       | exact hsq h.swap.adj.symm)

end SphereTri
end KeplerHand
