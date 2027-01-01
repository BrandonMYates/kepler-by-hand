module

public import KeplerHand.Ch4A.PrintedNoThree
public import KeplerHand.Tri.Cycle

/-! Section 4, "A pentagon of high vertices" and "Two ways to fill a pentagon": the statements as
printed, with the two fillings of Figure `fig:pentagon`. Notation as in `Pentagon.lean`: `C` is the
cycle, `S`, `S'` its sides, `r = S.card`, `δ = T.dfc S`. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {C S S' : Finset (Fin n)}
namespace Pent

/-- "For a cycle vertex the counts of neighbors on the two sides sum to four." -/
theorem sides_four (h : T.Pent C S S') {c : Fin n} (hc : c ∈ C) : T.k S c + T.k S' c = 4 := by
  have h2 := h.two c hc
  have h3 := h.six c hc
  have d1 : Disjoint C S := disjoint_left.2 fun x hx => (h.offC x hx).1
  have d2 : Disjoint (C ∪ S) S' := disjoint_left.2 fun x hx => by
    rcases mem_union.1 hx with hx | hx
    exacts [(h.offC x hx).2, h.disj x hx]
  have h4 : C ∪ S ∪ S' = univ := by
    ext x; have := h.cover x; simp only [mem_union, mem_univ, iff_true]; tauto
  have h5 := T.k_union _ _ c d2
  rw [h4, k_univ, T.k_union _ _ c d1] at h5
  omega

/-- on a side the deficit is the number of fours -/
theorem dfc_fours (h : T.Pent C S S') : T.dfc S = (S.filter fun v => T.deg v = 4).card := by
  rw [card_filter]
  refine sum_congr rfl fun v hv => ?_
  rcases h.low v (h.nC hv) with h4 | h4 <;> simp [h4]

/-- "Their graph is connected because the cycle has no chord. It has `2r - 2 - δ` edges, so
`δ ≤ r - 1`." The bounded faces of the graph are triangles, `r - 1 - δ` in number. -/
theorem side_graph (h : T.Pent C S S') : T.Conn S ∧ T.edgesIn S + T.dfc S + 2 = 2 * S.card ∧
    T.dfc S + 1 ≤ S.card ∧ T.edgesIn S + 1 = S.card + T.facesMeet S 3 := by
  obtain ⟨h1, h2⟩ := h.count
  rw [← edges_eq] at h2
  exact ⟨h.side.1, by omega, by omega, by omega⟩

/-- "An interior leaf of degree `d` in the full graph has `d - 1` consecutive cycle neighbors, so supports
a block of `d - 2` cycle edges. At either end the cycle vertex is adjacent to the leaf and its
attachment." The link of the leaf is `s, r 1, …, r (d-1)`. -/
theorem leaf_cyc (h : T.Pent C S S') {l s : Fin n} {d : ℕ} (hl : Leaf T S l s) (hd : T.deg l = d) :
    ∃ r : ZMod d → Fin n, T.Cyc l r ∧ r 0 = s ∧ (∀ i, i ≠ 0 → r i ∈ C) ∧ T.k C l + 1 = d ∧
      (∀ i, i ≠ 0 → i + 1 ≠ 0 → T.Tri l (r i) (r (i + 1))) ∧ T.Tri l s (r 1) ∧ T.Tri l s (r (-1)) := by
  classical
  obtain ⟨x, hx⟩ := hl.2.2.1.tri
  obtain ⟨r, hr, r0, -⟩ := exists_cyc hd hx
  have f0 := hr.face 0
  have f1 := (hr.face (-1)).swap
  rw [zero_add, r0] at f0
  rw [neg_add_cancel, r0] at f1
  refine ⟨r, hr, r0, fun i hi => (h.nbr hl.1 (hr.adj i)).resolve_left fun hS =>
    hi (hr.inj ((hl.2.2.2 _ hS (hr.adj i)).trans r0.symm)), ?_, fun i _ _ => hr.face i, f0, f1⟩
  have d1 : Disjoint S C := disjoint_left.2 fun x hx => h.nC hx
  have e0 : T.k S' l = 0 := T.k_zero.2 fun x hx => h.nadj l hl.1 x hx
  have d2 : Disjoint (S ∪ C) S' := disjoint_left.2 fun x hx => by
    rcases mem_union.1 hx with hx | hx
    exacts [h.disj x hx, (h.offC x hx).2]
  have hU : S ∪ C ∪ S' = univ := by
    ext x; have := h.cover x; simp only [mem_union, mem_univ, iff_true]; tauto
  have h5 := T.k_union _ _ l d2
  rw [hU, k_univ, T.k_union _ _ l d1, k_eq_one hl.2.1 hl.2.2.1 hl.2.2.2] at h5
  omega

/-- "A vertex inside a block has only the leaf as a neighbor on that side." -/
theorem inside_block (h : T.Pent C S S') {l : Fin n} {d : ℕ} (hd : d = 4 ∨ d = 5) (hl : l ∈ S)
    {r : ZMod d → Fin n} (hr : T.Cyc l r) (hC : ∀ i, i ≠ 0 → r i ∈ C) {i : ZMod d} (h0 : i ≠ 0)
    (h1 : i + 1 ≠ 0) (h2 : i + 1 + 1 ≠ 0) :
    Mid T C l (r i) (r (i + 1)) (r (i + 1 + 1)) ∧ T.k S (r (i + 1)) = 1 ∧ T.k S' (r (i + 1)) = 3 := by
  have hne : i ≠ i + 1 + 1 := by
    have : ∀ d, d = 4 ∨ d = 5 → ∀ i : ZMod d, i ≠ i + 1 + 1 := by rintro d (rfl | rfl) <;> decide
    exact this d hd i
  have hm : Mid T C l (r i) (r (i + 1)) (r (i + 1 + 1)) :=
    ⟨hC _ h0, hC _ h1, hC _ h2, fun e => hne (hr.inj e), hr.face i, hr.face (i + 1)⟩
  have h3 := h.mid_k hl hm
  have := h.sides_four hm.2.1
  exact ⟨hm, by omega, h3⟩

/-! ### Sizes three and five -/

/-- "If its middle has degree four, the leaves have degrees four and five, so their blocks cover all five
cycle edges." -/
theorem path_middle_four (h : T.Pent C S S') (h3 : S.card = 3) (d : T.dfc S = 2) :
    ∃ a b c, a ≠ c ∧ S = {b, a, c} ∧ Leaf T S a b ∧ Leaf T S c b ∧
      (T.deg b = 4 → T.deg a + T.deg c = 9 ∧
        ∀ x ∈ C, ∀ y ∈ C, T.Adj x y → T.Tri a x y ∨ T.Tri c x y) ∧
      (T.deg b ≠ 4 → T.deg a = 4 ∧ T.deg c = 4 ∧ T.deg b = 5) := by
  obtain ⟨a, b, c, hab, hac, hbc, hS, ha, hc⟩ := h.path3 h3 d
  have hd : (5 - T.deg b) + ((5 - T.deg a) + (5 - T.deg c)) = 2 := by
    rw [← d, dfc, hS, sum_insert (by simp [hab.symm, hbc]), sum_pair hac]
  have la := h.low a (h.nC ha.1)
  have lb := h.low b (h.nC ha.2.1)
  have lc := h.low c (h.nC hc.1)
  refine ⟨a, b, c, hac, hS, ha, hc, fun h4 => ⟨by omega, fun x hx y hy hxy => ?_⟩, fun h4 => by omega⟩
  obtain ⟨s, hs, t⟩ := h.edge_side hx hy hxy
  have hsb : s ≠ b := by rintro rfl; exact h.middle4 hac hS ha hc h4 hx hy t.rot.rot
  rw [hS] at hs; simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  exacts [absurd rfl hsb, .inl t.rot.rot, .inr t.rot.rot]

/-- "Otherwise both leaves are fours, each supporting two consecutive edges. At their common boundary vertex
all three interior vertices are neighbors", and "the first side has three neighbors at only one
boundary vertex". "The opposite side therefore has just one neighbor there, which supports both adjacent
edges." -/
theorem path_common (h : T.Pent C S S') {a b c : Fin n} (hac : a ≠ c) (hS : S = {b, a, c})
    (hab : a ≠ b) (hbc : b ≠ c) (ha : Leaf T S a b) (hc : Leaf T S c b) (a4 : T.deg a = 4) (c4 : T.deg c = 4) :
    ∃ x ∈ C, T.k S x = 3 ∧ (∀ y ∈ C, T.k S y = 3 → y = x) ∧ T.k S' x = 1 ∧
      ∃ l ∈ S', ∃ p q, Mid T C l p x q := by
  classical
  have cS : S.card = 3 := by rw [hS]; exact card_eq_three.2 ⟨b, a, c, hab.symm, hbc, hac, rfl⟩
  obtain ⟨r, hr, r0, rC, -, -, ra, rb⟩ := h.leaf_cyc ha a4
  obtain ⟨r', hr', r0', rC', -, -, ra', rb'⟩ := h.leaf_cyc hc c4
  have m1 := h.inside_block (.inl rfl) ha.1 hr rC (i := 1) (by decide) (by decide) (by decide)
  have m2 := h.inside_block (.inl rfl) hc.1 hr' rC' (i := 1) (by decide) (by decide) (by decide)
  -- a cycle vertex joined to both leaves is an end of both blocks
  have ends : ∀ y ∈ C, T.Adj a y → T.Adj c y → (y = r 1 ∨ y = r (-1)) ∧ (y = r' 1 ∨ y = r' (-1)) := by
    intro y hy h1 h2
    obtain ⟨i, rfl⟩ := hr.of_adj h1
    obtain ⟨j, hj⟩ := hr'.of_adj h2
    have i0 : i ≠ 0 := by rintro rfl; rw [r0] at hy; exact h.nC ha.2.1 hy
    have j0 : j ≠ 0 := by rintro rfl; rw [hj, r0'] at hy; exact h.nC ha.2.1 hy
    have i2 : i ≠ 1 + 1 := by
      rintro rfl
      exact hac (h.mid_only ha.1 m1.1 c hc.1 h2.symm).symm
    have j2 : j ≠ 1 + 1 := by
      rintro rfl
      exact hac (h.mid_only hc.1 m2.1 a ha.1 (hj ▸ h1.symm))
    have key : ∀ i : ZMod 4, i ≠ 0 → i ≠ 1 + 1 → i = 1 ∨ i = -1 := by decide
    rw [hj]
    refine ⟨?_, ?_⟩
    · rw [← hj]; rcases key i i0 i2 with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rcases key j j0 j2 with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  have full : ∀ y ∈ C, T.Adj a y → T.Adj c y → T.k S y = 3 := by
    intro y hy h1 h2
    have hb : T.Adj b y := by
      rcases (ends y hy h1 h2).1 with rfl | rfl
      exacts [ra.rot.adj, rb.rot.adj]
    have g1 : 3 ≤ T.k S y := by
      rw [← cS]
      refine k_ge subset_rfl fun x hx => ?_
      rw [hS] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hb.symm, h1.symm, h2.symm]
    have g2 := T.k_eq_card S y
    have g3 := card_filter_le S (T.Adj y)
    have g4 : T.k S y = (S.filter (T.Adj y)).card := T.k_eq_card S y
    omega
  -- the two blocks have six vertices among five
  have cimg : ∀ r : ZMod 4 → Fin n, Function.Injective r → ((univ.erase (0 : ZMod 4)).image r).card = 3 :=
    fun r hr => by rw [card_image_of_injective _ hr]; rfl
  have sub : ∀ r : ZMod 4 → Fin n, (∀ i, i ≠ 0 → r i ∈ C) → (univ.erase (0 : ZMod 4)).image r ⊆ C :=
    fun r hr x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; exact hr i (ne_of_mem_erase hi)
  obtain ⟨x, hx⟩ : (((univ.erase (0 : ZMod 4)).image r) ∩ ((univ.erase (0 : ZMod 4)).image r')).Nonempty := by
    rw [← card_pos]
    have e1 := card_union_add_card_inter ((univ.erase (0 : ZMod 4)).image r) ((univ.erase (0 : ZMod 4)).image r')
    have e2 := card_le_card (union_subset (sub r rC) (sub r' rC'))
    rw [cimg r hr.inj, cimg r' hr'.inj] at e1
    rw [h.card] at e2
    omega
  rw [mem_inter] at hx
  have hxC := sub r rC hx.1
  have hxa : T.Adj a x := by obtain ⟨i, -, rfl⟩ := mem_image.1 hx.1; exact hr.adj i
  have hxc : T.Adj c x := by obtain ⟨i, -, rfl⟩ := mem_image.1 hx.2; exact hr'.adj i
  have k3 := full x hxC hxa hxc
  have k1 := h.sides_four hxC
  refine ⟨x, hxC, k3, fun y hy hy3 => ?_, by omega, ?_⟩
  · by_contra hyx
    have hf := k_full (T := T) (A := S) (v := y) (by omega)
    have hya := (hf a ha.1).symm
    have hyc := (hf c hc.1).symm
    obtain ⟨u1, u2⟩ := ends x hxC hxa hxc
    obtain ⟨v1, v2⟩ := ends y hy hya hyc
    -- both blocks have the ends `x, y`
    have t1 := m1.1.2.2.2.2.1.rot.adj
    have t2 := m1.1.2.2.2.2.2.rot.adj
    have t3 := m2.1.2.2.2.2.1.rot.adj
    have t4 := m2.1.2.2.2.2.2.rot.adj
    have q1 := m1.1.2.1
    have q2 := m2.1.2.1
    have hmm : r (1 + 1) ≠ r' (1 + 1) := fun e => hac
      (h.mid_only ha.1 m1.1 c hc.1 (by rw [e]; exact (hr'.adj _).symm)).symm
    rw [show (1 : ZMod 4) + 1 + 1 = -1 from rfl] at t2 t4
    generalize r (1 + 1) = m at *
    generalize r' (1 + 1) = m' at *
    have mx : T.Adj m x ∧ T.Adj m y := by
      rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl
      exacts [absurd rfl hyx, ⟨t1.symm, t2⟩, ⟨t2, t1.symm⟩, absurd rfl hyx]
    have mx' : T.Adj m' x ∧ T.Adj m' y := by
      rcases u2 with e1 | e1 <;> rcases v2 with e2 | e2 <;> rw [e1, e2]
      exacts [absurd (e2.trans e1.symm) hyx, ⟨t3.symm, t4⟩, ⟨t4, t3.symm⟩,
        absurd (e2.trans e1.symm) hyx]
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (s := ({x, y, m, m'} : Finset (Fin n)))
      (t := C) (by rw [h.card]; exact lt_of_le_of_lt card_le_four (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hz'
    obtain ⟨zx, zy, zm, zm'⟩ := hz'
    have hw : ∀ w ∈ C, T.Adj z w → w = z := by
      intro w hw hzw
      by_contra hwz
      have hcard : ({z, x, y, m, m'} : Finset (Fin n)) = C := by
        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
        · simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [h.card, card_insert_of_notMem (by simp [zx, zy, zm, zm']),
            card_insert_of_notMem (by simp [Ne.symm hyx, mx.1.1.symm, mx'.1.1.symm]),
            card_insert_of_notMem (by simp [mx.2.1.symm, mx'.2.1.symm]), card_pair hmm]
      rw [← hcard] at hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hwz rfl
      · rcases k_two_third (h.two w hxC) q1 q2 hz mx.1.symm mx'.1.symm hzw.symm hmm with e | e
        exacts [zm e, zm' e]
      · rcases k_two_third (h.two w hy) q1 q2 hz mx.2.symm mx'.2.symm hzw.symm hmm with e | e
        exacts [zm e, zm' e]
      · rcases k_two_third (h.two w q1) hxC hy hz mx.1 mx.2 hzw.symm (Ne.symm hyx) with e | e
        exacts [zx e, zy e]
      · rcases k_two_third (h.two w q2) hxC hy hz mx'.1 mx'.2 hzw.symm (Ne.symm hyx) with e | e
        exacts [zx e, zy e]
    obtain ⟨w, hwC, hzw⟩ := T.k_pos.1 (by rw [h.two z hz]; omega : 0 < T.k C z)
    exact hzw.1 (hw w hwC hzw).symm
  · -- the single neighbor on the other side
    obtain ⟨l, hl, hxl, only⟩ := k_one (T := T) (A := S') (v := x) (by omega)
    have h2 : 1 < (C.filter (T.Adj x)).card := by
      have : T.k C x = (C.filter (T.Adj x)).card := T.k_eq_card C x
      rw [← this, h.two x hxC]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h2
    rw [mem_filter] at hp hq
    obtain ⟨l1, g1, t1⟩ := h.symm.edge_side hxC hp.1 hp.2
    obtain ⟨l2, g2, t2⟩ := h.symm.edge_side hxC hq.1 hq.2
    have e1 := only l1 g1 t1.swap.adj
    have e2 := only l2 g2 t2.swap.adj
    subst e1; subst e2
    exact ⟨l2, hl, p, q, hp.1, hxC, hq.1, hpq, t1.rot.rot.swap, t2.rot.rot⟩

/-- "Its interior graph has five vertices and six edges, hence two triangular bounded faces. They cannot
meet only at one vertex, since it would have four internal and at least two boundary neighbors. Thus
they share an edge." -/
theorem five_faces (h : T.Pent C S S') (hc : S.card = 5) (hd : T.dfc S = 2) :
    T.edgesIn S = 6 ∧ T.facesMeet S 3 = 2 ∧
    (∀ o ∈ S, T.k S o = 4 → False) ∧
    ∀ f ∈ T.faces, ∀ g ∈ T.faces, f ⊆ S → g ⊆ S → f ≠ g → (f ∩ g).card = 2 := by
  obtain ⟨h1, h2⟩ := h.count
  rw [← edges_eq] at h2
  have no4 : ∀ o ∈ S, T.k S o = 4 → False := by
    intro o hoS k4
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
  refine ⟨by omega, by omega, no4, fun f hf g hg hfS hgS hfg => ?_⟩
  have cf := T.card_face f hf
  have cg := T.card_face g hg
  have e1 := card_union_add_card_inter f g
  have e2 := card_le_card (union_subset hfS hgS)
  have e3 : (f ∩ g).card < 3 := by
    by_contra hcon
    have a1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := f) (s₂ := g)) (by omega)
    have a2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := f) (s₂ := g)) (by omega)
    exact hfg (a1.symm.trans a2)
  by_contra h12
  have h11 : (f ∩ g).card = 1 := by omega
  obtain ⟨o, ho⟩ := card_eq_one.1 h11
  have ho' : o ∈ f ∩ g := by rw [ho]; simp
  rw [mem_inter] at ho'
  have hU : f ∪ g = S := eq_of_subset_of_card_le (union_subset hfS hgS) (by omega)
  have hoS := hfS ho'.1
  refine no4 o hoS (le_antisymm ?_ ?_)
  · have := k_le_pred (T := T) hoS; omega
  · have : (S.erase o).card = 4 := by rw [card_erase_of_mem hoS, hc]
    rw [← this]
    refine k_ge (erase_subset _ _) fun b hb => ?_
    rw [mem_erase, ← hU, mem_union] at hb
    rcases hb.2 with hb' | hb'
    exacts [adj_of_face hf ho'.1 hb' hb.1.symm, adj_of_face hg ho'.2 hb' hb.1.symm]

/-- "This leaf supports at least two consecutive edges. Since the first side has three neighbors at only
one boundary vertex, the leaf supports exactly those two edges and is low." -/
theorem five_leaf (h : T.Pent C S S') (h5 : S'.card = 5) (d' : T.dfc S' = 2) {x : Fin n}
    (hx : ∀ y ∈ C, T.k S y = 3 → y = x) :
    ∃ l s p q, Leaf T S' l s ∧ Mid T C l p x q ∧ T.deg l = 4 := by
  obtain ⟨l, s, hl⟩ := h.symm.leaf5 h5 d'
  have lw := h.low l (h.symm.nC hl.1)
  obtain ⟨p, m, q, hm, h2⟩ := h.symm.exists_mid hl (by omega)
  have e1 := hx m hm.2.1 (h.symm.mid_k hl.1 hm)
  subst e1
  refine ⟨l, s, p, q, hl, hm, ?_⟩
  by_contra h4
  obtain ⟨q', hm'⟩ := h2 (by omega)
  have e2 := hx q hm'.2.1 (h.symm.mid_k hl.1 hm')
  exact hm.2.2.2.2.2.ne.2.1 e2.symm

/-! ### Both sides of size four -/

/-- "Each interior graph is a triangle with a leaf. Its attachment has three internal neighbors and two
boundary neighbors, one between the leaf and each side of the triangle. Hence both ends of the leaf block
are adjacent to the leaf, the attachment and one further vertex of the triangle. Every other cycle vertex
is adjacent to at most two interior vertices. Precisely the ends of this block have three
neighbors on that side", and these are not adjacent. The link of the leaf is
`s, r 1, …, r (d-1)`, so the ends are `r 1` and `r (-1)`. -/
theorem four_block (h : T.Pent C S S') (hc : S.card = 4) (hd2 : T.dfc S = 2) :
    ∃ (l s : Fin n) (d : ℕ) (r : ZMod d → Fin n), Leaf T S l s ∧ T.deg l = d ∧ (d = 4 ∨ d = 5) ∧
      T.Cyc l r ∧ r 0 = s ∧ (∀ i, i ≠ 0 → r i ∈ C) ∧ (S.erase l) ∈ T.faces ∧ T.k S s = 3 ∧ T.k C s = 2 ∧
      T.Tri l s (r 1) ∧ T.Tri l s (r (-1)) ∧ r 1 ≠ r (-1) ∧
      (∃ z ∈ S, z ≠ l ∧ z ≠ s ∧ T.Adj (r 1) z) ∧ (∃ z ∈ S, z ≠ l ∧ z ≠ s ∧ T.Adj (r (-1)) z) ∧
      (∀ v ∈ C, v ≠ r 1 → v ≠ r (-1) → T.k S v ≤ 2) ∧
      (∀ v ∈ C, T.k S v = 3 ↔ v = r 1 ∨ v = r (-1)) ∧ ¬ T.Adj (r 1) (r (-1)) := by
  classical
  obtain ⟨l, s, f, hl, hf, hfS, hlf, hU⟩ := h.leaf4 hc hd2
  have hfe : S.erase l = f := by rw [← hU, erase_insert hlf]
  have ld := h.low l (h.nC hl.1)
  obtain ⟨r, hr, r0, rC, -, -, t1, t2⟩ := h.leaf_cyc hl rfl
  generalize hd : T.deg l = d at *
  have num : ∀ d, d = 4 ∨ d = 5 → (1 : ZMod d) ≠ 0 ∧ (-1 : ZMod d) ≠ 0 ∧ (1 : ZMod d) ≠ -1 := by
    rintro d (rfl | rfl) <;> decide
  obtain ⟨n1, n2, n3⟩ := num d ld
  have c1 := rC _ n1
  have c2 := rC _ n2
  have ne12 : r 1 ≠ r (-1) := fun e => n3 (hr.inj e)
  -- the attachment
  have hsl : s ≠ l := hl.2.2.1.1.symm
  have hsf : s ∈ f := by rw [← hfe]; exact mem_erase.2 ⟨hsl, hl.2.1⟩
  have kS : T.k S s = 3 := by
    apply le_antisymm
    · have := k_le_pred (T := T) hl.2.1; omega
    · have : (S.erase s).card = 3 := by rw [card_erase_of_mem hl.2.1, hc]
      rw [← this]
      refine k_ge (erase_subset _ _) fun b hb => ?_
      rw [mem_erase, ← hU, mem_insert] at hb
      rcases hb.2 with rfl | hb'
      exacts [hl.2.2.1.symm, adj_of_face hf hsf hb' hb.1.symm]
  have kSC : T.k S s + T.k C s = T.deg s := by
    have d1 : Disjoint S C := disjoint_left.2 fun x hx => h.nC hx
    have e0 : T.k S' s = 0 := T.k_zero.2 fun x hx => h.nadj s hl.2.1 x hx
    have d2 : Disjoint (S ∪ C) S' := disjoint_left.2 fun x hx => by
      rcases mem_union.1 hx with hx | hx
      exacts [h.disj x hx, (h.offC x hx).2]
    have hU : S ∪ C ∪ S' = univ := by
      ext x; have := h.cover x; simp only [mem_union, mem_univ, iff_true]; tauto
    have h5 := T.k_union _ _ s d2
    rw [hU, k_univ, T.k_union _ _ s d1] at h5
    omega
  have kC2 : 2 ≤ T.k C s := by
    rw [← card_pair ne12]
    refine k_ge (fun x hx => ?_) fun x hx => ?_ <;> simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl
    exacts [c1, c2, t1.rot.adj, t2.rot.adj]
  have sd := h.low s (h.nC hl.2.1)
  have kC : T.k C s = 2 := by omega
  -- the further vertex of the triangle
  have third : ∀ p ∈ C, T.Tri l s p → ∃ z ∈ S, z ≠ l ∧ z ≠ s ∧ T.Adj p z := by
    intro p hp t
    obtain ⟨z, hz1, hz, -⟩ := t.rot.other
    -- `s p` has the opposite vertices `l` and `z`
    rcases h.nbr hl.2.1 hz.swap.adj with hzS | hzC
    · exact ⟨z, hzS, hz1, hz.ne.2.2.symm, hz.rot.adj⟩
    · exfalso
      -- then `z` is the other end and `p z l` closes up
      have hz' : z = r 1 ∨ z = r (-1) :=
        k_two_third kC c1 c2 hzC t1.rot.adj t2.rot.adj hz.swap.adj ne12
      have hlz : T.Adj l z := by rcases hz' with rfl | rfl <;> exact hr.adj _
      have := h.flag.deg_three hlz.symm hz.swap.adj.symm hz.rot.adj.symm hl.2.2.1 t.rot.adj t.swap.adj
      have := h.six z hzC
      omega
  obtain ⟨z, zS, zl, zs, hz⟩ := third _ c1 t1
  obtain ⟨z', zS', zl', zs', hz'⟩ := third _ c2 t2
  have three : ∀ p ∈ C, T.Tri l s p → T.k S p = 3 := by
    intro p hp t
    obtain ⟨z, zS, zl, zs, hz⟩ := third p hp t
    have a1 : 3 ≤ T.k S p := by
      rw [← card_eq_three.2 ⟨l, s, z, hsl.symm, zl.symm, zs.symm, rfl⟩]
      refine k_ge (fun x hx => ?_) fun x hx => ?_ <;> simp only [mem_insert, mem_singleton] at hx <;>
        rcases hx with rfl | rfl | rfl
      exacts [hl.1, hl.2.1, zS, t.swap.adj.symm, t.rot.adj.symm, hz]
    have a2 := h.sides_four hp
    have a3 := T.k_pos.2 (h.see' p hp)
    omega
  have other : ∀ v ∈ C, v ≠ r 1 → v ≠ r (-1) → T.k S v ≤ 2 := by
    intro v hv v1 v2
    have nvs : ¬ T.Adj v s := fun e => by
      rcases k_two_third kC c1 c2 hv t1.rot.adj t2.rot.adj e.symm ne12 with e | e
      exacts [v1 e, v2 e]
    by_cases hvl : T.Adj l v
    · obtain ⟨i, rfl⟩ := hr.of_adj hvl
      have num : ∀ d, d = 4 ∨ d = 5 → ∀ i : ZMod d, i ≠ 0 → i ≠ 1 → i ≠ -1 →
          i - 1 ≠ 0 ∧ i + 1 ≠ 0 := by rintro d (rfl | rfl) <;> decide
      have i0 : i ≠ 0 := by rintro rfl; rw [r0] at hv; exact h.nC hl.2.1 hv
      obtain ⟨j1, j2⟩ := num d ld i i0 (fun e => v1 (by rw [e])) (fun e => v2 (by rw [e]))
      have := (h.inside_block ld hl.1 hr rC (i := i - 1) j1 (by rwa [sub_add_cancel])
        (by rwa [sub_add_cancel])).2.1
      rw [sub_add_cancel] at this; omega
    · have : ((S.erase l).erase s).card = 2 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hsl, hl.2.1⟩), card_erase_of_mem hl.1, hc]
      have e : T.k S v = (S.filter (T.Adj v)).card := T.k_eq_card S v
      rw [e, ← this]
      refine card_le_card fun x hx => ?_
      rw [mem_filter] at hx
      exact mem_erase.2 ⟨by rintro rfl; exact nvs hx.2, mem_erase.2
        ⟨by rintro rfl; exact hvl hx.2.symm, hx.1⟩⟩
  refine ⟨l, s, d, r, hl, hd, ld, hr, r0, rC, hfe ▸ hf, kS, kC, t1, t2, ne12, ⟨z, zS, zl, zs, hz⟩,
    ⟨z', zS', zl', zs', hz'⟩, other, fun v hv => ⟨fun h3 => ?_, ?_⟩, fun e => ?_⟩
  · by_contra hcon
    push Not at hcon
    have := other v hv hcon.1 hcon.2; omega
  · rintro (rfl | rfl)
    exacts [three _ c1 t1, three _ c2 t2]
  · have a := h.flag _ _ s e t2.rot.adj.symm t1.rot.adj.symm
    have b := h.flag _ _ l e t2.swap.adj.symm t1.swap.adj.symm
    exact hsl (h.edge_unique c1 c2 hl.2.1 hl.1 a b)

/-- "Both leaves are therefore low, with blocks of length two. At the middle of one block the opposite side
has three neighbors, so this middle is an end of the other block. The blocks share an edge, again a
high edge with two low opposites." For the two sides of size four, without the hypothesis that this is
excluded one would have this edge; with it the case is impossible (`case44`). -/
theorem four_share (h : T.Pent C S S') (h4 : S.card = 4) (h4' : S'.card = 4) (d : T.dfc S = 2)
    (d' : T.dfc S' = 2) : ∃ l ∈ S, ∃ l' ∈ S', T.deg l = 4 ∧ T.deg l' = 4 ∧
      ∃ m ∈ C, ∃ c ∈ C, T.k S' m = 3 ∧ T.Tri m c l ∧ T.Tri m c l' ∧ T.deg m = 6 ∧ T.deg c = 6 := by
  obtain ⟨l, s, e, r, hl, he, hd, hr, -, rC, -⟩ := h.four_block h4 d
  obtain ⟨l', s', e', r', hl', he', hd', hr', -, rC', -, -, -, t1, t2, -, -, -, -, hiff, -⟩ :=
    h.symm.four_block h4' d'
  have low := h.leaf_low (by omega) hl
  have low' := h.symm.leaf_low (by omega) hl'
  obtain rfl : e = 4 := by omega
  obtain ⟨m1, -, k3⟩ := h.inside_block (.inl rfl) hl.1 hr rC (i := 1) (by decide) (by decide) (by decide)
  have hml : T.Adj (r (1 + 1)) l' := by
    rcases (hiff _ m1.2.1).1 k3 with e | e <;> rw [e]
    exacts [t1.swap.adj.symm, t2.swap.adj.symm]
  obtain ⟨c, hc, t⟩ := h.symm.leaf_edge hl' hml.symm
  obtain ⟨a, ha, t2⟩ := h.edge_side m1.2.1 hc t.rot.adj
  have := h.mid_only hl.1 m1 a ha t2.swap.adj
  subst this
  exact ⟨a, ha, l', hl'.1, low, low', _, m1.2.1, c, hc, k3, t2, t.rot, h.six _ m1.2.1, h.six c hc⟩

end Pent
end SphereTri

open SphereTri

/-- "A side with at most one four has at most four vertices, since the other side then has at least three
fours. Take the cycle and the entire first side. Its sum is at least `4Y₆ + 5Y₅` and every edge is
supported." -/
theorem pent_small_printed {T : SphereTri 13} {C S S' : Finset (Fin 13)} (hA : AstarBounds)
    (hP : PiBounds) (h : T.Pent C S S') (hc : S.card + S'.card = 8) (hd : T.dfc S + T.dfc S' = 4)
    (h1 : T.dfc S ≤ 1) :
    3 ≤ T.dfc S' ∧ S.card ≤ 4 ∧ IsSupported T (C ∪ S) ∧ 4 * Y 6 + 5 * Y 5 ≤ Zsum T (C ∪ S) := by
  have a2 := h.symm.count
  obtain ⟨g1, g2⟩ := h.goodSum (A := S) fun x hx => h.nC hx
  have h4 : ∑ v ∈ S, T.deg v + T.dfc S = 5 * S.card := by
    unfold dfc
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
    exact sum_eq_card_nsmul fun v hv => by have := h.low v (h.nC hv); omega
  exact ⟨by omega, by omega, h.supported_all,
    by exact_mod_cast Zsum_ge (T := T) hA hP 5 (by rw [g1, g2]; omega) (by rw [g1, g2]; omega)⟩

/-- "There remain two fours on each side. The sizes are `3, 5` or `4, 4`, since `δ ≤ r - 1`." -/
theorem pent_sizes {T : SphereTri 13} {C S S' : Finset (Fin 13)} (h : T.Pent C S S')
    (hc : S.card + S'.card = 8) (hd : T.dfc S + T.dfc S' = 4) (h1 : ¬ T.dfc S ≤ 1)
    (h2 : ¬ T.dfc S' ≤ 1) : T.dfc S = 2 ∧ T.dfc S' = 2 ∧
      (S.card = 3 ∧ S'.card = 5 ∨ S.card = 4 ∧ S'.card = 4 ∨ S.card = 5 ∧ S'.card = 3) := by
  have a1 := h.count.1
  have a2 := h.symm.count.1
  omega

/-- "Take them with the cycle", sizes three and five with the middle of degree four: the sum. -/
theorem pent_leaves_sum {T : SphereTri 13} {C S S' : Finset (Fin 13)} (hA : AstarBounds)
    (hP : PiBounds) (h : T.Pent C S S') {a c : Fin 13} (hac : a ≠ c) (ha : a ∈ S) (hc : c ∈ S)
    (h9 : T.deg a + T.deg c = 9) : 4 * Y 6 + 5 * Y 5 ≤ Zsum T (C ∪ {a, c}) := by
  obtain ⟨g1, g2⟩ := h.goodSum (A := {a, c}) fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [h.nC ha, h.nC hc]
  rw [sum_pair hac] at g1
  rw [card_pair hac] at g2
  exact_mod_cast Zsum_ge (T := T) hA hP 5 (by rw [g1, g2]; omega) (by rw [g1, g2]; omega)

/-! ### Figure `fig:pentagon`. The cycle is `0,…,4`, the interior vertices `a, b, c, d = 5, 6, 7, 8`. -/
namespace PentFig

/-- the filling "Path" -/
def path : Finset (Finset (Fin 9)) := {{5, 0, 1}, {5, 1, 2}, {5, 0, 6}, {5, 2, 6}, {6, 2, 7}, {7, 2, 3},
  {7, 3, 4}, {7, 4, 6}, {6, 4, 0}}
/-- the filling "Triangle with a leaf" -/
def tri : Finset (Finset (Fin 9)) := {{5, 0, 1}, {5, 1, 2}, {5, 0, 6}, {5, 2, 6}, {6, 2, 7}, {7, 2, 3},
  {7, 3, 8}, {8, 3, 4}, {8, 4, 0}, {8, 0, 6}, {6, 7, 8}}
def adj (F : Finset (Finset (Fin 9))) (a b : Fin 9) : Prop := a ≠ b ∧ ∃ f ∈ F, a ∈ f ∧ b ∈ f
instance (F a b) : Decidable (adj F a b) := by unfold adj; infer_instance
/-- a triangulated disk: an edge of the cycle is on one face, every other edge on two -/
def Disk (F : Finset (Finset (Fin 9))) : Prop := (∀ f ∈ F, f.card = 3) ∧ ∀ a b, adj F a b →
  (F.filter fun f => a ∈ f ∧ b ∈ f).card =
    if a.1 < 5 ∧ b.1 < 5 ∧ ((a.1 + 1) % 5 = b.1 ∨ (b.1 + 1) % 5 = a.1) then 1 else 2
instance (F) : Decidable (Disk F) := by unfold Disk; infer_instance
/-- the number printed at a vertex of the cycle -/
def inner (F : Finset (Finset (Fin 9))) (a : Fin 9) : ℕ := (univ.filter fun b => 5 ≤ b.1 ∧ adj F a b).card
def degree (F : Finset (Finset (Fin 9))) (a : Fin 9) : ℕ := (univ.filter fun b => adj F a b).card

/-- the numbers `2, 1, 3, 1, 2`, the lines of the drawing, and the edges supported by the two leaves -/
theorem path_figure : Disk path ∧ ([0, 1, 2, 3, 4].map (inner path) = [2, 1, 3, 1, 2]) ∧
    ([5, 6, 7].map (degree path) = [4, 5, 4]) ∧
    (∀ p ∈ ({(5, 0), (5, 1), (5, 2), (6, 0), (6, 2), (6, 4), (7, 2), (7, 3), (7, 4), (5, 6), (6, 7)} :
      Finset (Fin 9 × Fin 9)), adj path p.1 p.2) ∧ ¬ adj path 5 7 ∧
    {5, 0, 1} ∈ path ∧ {5, 1, 2} ∈ path ∧ {7, 2, 3} ∈ path ∧ {7, 3, 4} ∈ path := by decide +kernel
/-- the numbers `3, 1, 3, 2, 1` -/
theorem tri_figure : Disk tri ∧ ([0, 1, 2, 3, 4].map (inner tri) = [3, 1, 3, 2, 1]) ∧
    ([5, 6, 7, 8].map (degree tri) = [4, 5, 4, 5]) ∧
    (∀ p ∈ ({(5, 0), (5, 1), (5, 2), (6, 0), (6, 2), (7, 2), (7, 3), (8, 3), (8, 4), (8, 0), (5, 6), (6, 7),
      (7, 8), (8, 6)} : Finset (Fin 9 × Fin 9)), adj tri p.1 p.2) ∧ ¬ adj tri 5 7 ∧ ¬ adj tri 5 8 ∧
    {5, 0, 1} ∈ tri ∧ {5, 1, 2} ∈ tri ∧ {6, 7, 8} ∈ tri := by decide +kernel

end PentFig
end KeplerHand
