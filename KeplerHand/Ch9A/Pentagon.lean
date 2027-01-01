module

public import KeplerHand.Graph.Degrees
public import KeplerHand.Ch9A.Ring
public import KeplerHand.Iso

/-! Chapter 9, section 1, "The graph", as printed: the drawing is read off the ring construction
(A2) of Appendix A of Chapter 2.

About `A₁` the link is `X, C₁, B₁, E₁, B₂, C₂`. The outside vertices on its six edges are
`A₂, B₃, D₁, D₂, B₄`, with `A₂` common to the two edges at `X`. By (A2) the outside ring has five
vertices, and six vertices lie off the star of `A₁`, so one vertex `E₂` is left. The seventeen
faces met so far are those at `A₁` and its link, and `E₂` has degree five, so the other five faces
join `E₂` to the pentagon. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
open SphereTri
namespace Pentagon
variable {n : ℕ} {T : SphereTri n}

/-- A vertex of the link of `a` has just two neighbors in the link. -/
theorem two {a u p q : Fin n} (hG : T.Good a) (hp : T.F a u p) (hq : T.F a u q) (hpq : p ≠ q)
    {v : Fin n} (hv : T.Adj a v) (huv : T.Adj u v) : v = p ∨ v = q := by
  classical
  have := Finset.eq_of_subset_of_card_le (s := {p, q}) (t := (T.lk a).filter (T.Adj u)) (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨mem_R.2 hp.swap.adj, hp.adj'⟩
    · exact Finset.mem_filter.2 ⟨mem_R.2 hq.swap.adj, hq.adj'⟩)
    (by rw [hG.link hp.adj, Finset.card_pair hpq])
  have hv' : v ∈ (T.lk a).filter (T.Adj u) := Finset.mem_filter.2 ⟨mem_R.2 hv, huv⟩
  rw [← this] at hv'; simpa using hv'

/-- The third vertex of the outside face on an edge `u v` of the link of `a`. Here `t, u, v, w` are
consecutive on the link. -/
theorem outer {a t u v w : Fin n} (hG : T.Good a) (h1 : T.F a t u) (h2 : T.F a u v)
    (h3 : T.F a v w) (htv : t ≠ v) (huw : u ≠ w) (htw : t ≠ w) :
    ∃ z ∈ T.out a, T.F u v z := by
  obtain ⟨z, hz, hF⟩ := h2.rot.other
  refine ⟨z, mem_E.2 ⟨hz, fun haz => ?_⟩, hF⟩
  have e1 := (two hG h1.swap h2 htv haz hF.swap.adj).resolve_right hF.3.symm
  have e2 := (two hG h2.swap h3 huw haz hF.adj').resolve_left hF.2
  exact htw (e1.symm.trans e2)

/-- **The fan at a link vertex of degree five** is one face, on its two third vertices. -/
theorem fan {a u p q z w : Fin n} (hd : T.deg u = 5) (h1 : T.F a p u) (h2 : T.F a u q)
    (hpq : p ≠ q) (h3 : T.F p u z) (h4 : T.F u q w) (hz : z ≠ a) (hw : w ≠ a) :
    T.F u z w ∧ ∀ v, T.Adj u v → v = p ∨ v = a ∨ v = q ∨ v = w ∨ v = z := by
  obtain ⟨q', w', z', B1, B2, B3, B4, nd, all⟩ := link5 hd (show T.F u p a by fx h1)
  nd nd
  obtain rfl : q' = q := (show T.F u a p by fx h1).uniq B1 (by fx h2)
    (fun e => nd.1.2.1 e.symm) hpq.symm
  obtain rfl : w' = w := (show T.F u q' a by fx h2).uniq B2 (by fx h4)
    (fun e => nd.2.1.2.1 e.symm) hw
  obtain rfl : z' = z := (show T.F u p a by fx h1).uniq (by fx B4) (by fx h3)
    (fun e => nd.2.1.2.2 e.symm) hz
  refine ⟨B3.swap, ?_⟩
  rintro v ⟨hne, f, hf, hu, hv⟩
  rcases all f hf hu with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with hv | hv | hv <;> first | exact absurd hv.symm hne | simp [hv]

/-- **The merger** at a link vertex of degree four: its two third vertices are the same. -/
theorem merger {a u p q z w : Fin n} (hd : T.deg u = 4) (h1 : T.F a p u) (h2 : T.F a u q)
    (hpq : p ≠ q) (h3 : T.F p u z) (h4 : T.F u q w) (hz : z ≠ a) (hw : w ≠ a) :
    z = w ∧ ∀ v, T.Adj u v → v = p ∨ v = a ∨ v = q ∨ v = w := by
  obtain ⟨q', w', B1, B2, B3, nd, all⟩ := link4 hd (show T.F u p a by fx h1)
  nd nd
  obtain rfl : q' = q := (show T.F u a p by fx h1).uniq B1 (by fx h2)
    (fun e => nd.1.2.1 e.symm) hpq.symm
  obtain rfl : w' = w := (show T.F u q' a by fx h2).uniq B2 (by fx h4)
    (fun e => nd.2.1.2 e.symm) hw
  refine ⟨((show T.F u p a by fx h1).uniq (by fx B3) (by fx h3)
    (fun e => nd.2.1.2 e.symm) hz).symm, ?_⟩
  rintro v ⟨hne, f, hf, hu, hv⟩
  rcases all f hf hu with rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with hv | hv | hv <;> first | exact absurd hv.symm hne | simp [hv]

/-- the seventeen faces at `A₁` and its link, in the labels of `splitFaces` -/
def starFaces : Finset (Finset (Fin 13)) :=
  {{0, 2, 3}, {0, 3, 5}, {0, 5, 11}, {0, 6, 11}, {0, 4, 6}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4},
   {3, 5, 7}, {5, 9, 11}, {6, 10, 11}, {4, 6, 8}, {1, 3, 7}, {5, 7, 9}, {9, 10, 11}, {6, 8, 10},
   {1, 4, 8}}

/-- **The last vertex.** If the seventeen faces are there and `E₂` has degree five, the other five
faces join `E₂` to the pentagon. -/
theorem last {T : SphereTri 13} {σ : Equiv.Perm (Fin 13)}
    (h : ∀ f ∈ starFaces, f.image σ ∈ T.faces) (hd : T.deg (σ 12) = 5) :
    T.IsoTo splitFaces := by
  have im : ∀ a b c, ({a, b, c} : Finset (Fin 13)).image σ = {σ a, σ b, σ c} := fun a b c => by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have inj := Finset.image_injective σ.injective
  -- 17 + 5 = 22
  have all : starFaces.image (·.image σ) ∪ T.faces.filter (σ 12 ∈ ·) = T.faces := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.union_subset (fun f hf => ?_) (Finset.filter_subset _ _)
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      exact h g hg
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj]
      · have h1 : (T.faces.filter (σ 12 ∈ ·)).card = 5 := hd
        have h2 : starFaces.card = 17 := by decide
        have := T.card_faces
        omega
      · rw [Finset.disjoint_left]
        intro f hf hf'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        have h12 := (mem_image_perm σ g 12).1 (Finset.mem_filter.1 hf').2
        have e : starFaces.filter ((12 : Fin 13) ∈ ·) = ∅ := by decide +kernel
        exact Finset.notMem_empty g (e ▸ Finset.mem_filter.2 ⟨hg, h12⟩)
  -- across an edge of the pentagon from its fan lies `E₂`
  have key : ∀ s t v : Fin 13, s ≠ t → v ≠ s → v ≠ t → {s, t, v} ∈ starFaces →
      (∀ z, z ≠ s → z ≠ t → z ≠ v → {s, t, z} ∉ starFaces) → s ≠ 12 → t ≠ 12 →
      ({s, t, 12} : Finset (Fin 13)).image σ ∈ T.faces := by
    intro s t v hst hvs hvt hf hno s12 t12
    have hf := h _ hf
    rw [im] at hf
    obtain ⟨z, h1, h2, h3, h4, -⟩ := T.exists_other (v := σ s) (a := σ t) (b := σ v)
      (fun e => hst (σ.injective e).symm) (fun e => hvs (σ.injective e))
      (fun e => hvt (σ.injective e).symm) hf
    obtain ⟨z, rfl⟩ := σ.surjective z
    rw [← im] at h4
    have hz := h4
    rw [← all, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨g, hg, e⟩ := Finset.mem_image.1 hz
      have e : g = {s, t, z} := inj e
      exact absurd (e ▸ hg) (hno z (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
        (fun e => h3 (by rw [e])))
    · have := (mem_image_perm σ _ 12).1 (Finset.mem_filter.1 hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact absurd e.symm s12
      · exact absurd e.symm t12
      · rw [e]; exact h4
  have k1 := key 1 7 3 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  have k2 := key 7 9 5 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  have k3 := key 9 10 11 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  have k4 := key 8 10 6 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  have k5 := key 1 8 4 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  refine ⟨σ, (Finset.eq_of_subset_of_card_le (fun f hf => ?_) ?_).symm⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    have e : splitFaces = starFaces ∪ {{1, 7, 12}, {7, 9, 12}, {9, 10, 12}, {8, 10, 12}, {1, 8, 12}} := by
      decide +kernel
    rw [e] at hg
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | rfl | rfl | rfl | rfl | rfl
    exacts [h _ hg, k1, k2, k3, k4, k5]
  · rw [Finset.card_image_of_injective _ inj]
    have h2 : splitFaces.card = 22 := by decide +kernel
    have := T.card_faces
    omega

end Pentagon

set_option maxHeartbeats 1000000 in
open Pentagon in
/-- **Chapter 9, section 1**, by the ring construction of Appendix A. -/
theorem excessTwoIso_of_ring : ExcessTwoIso := by
  classical
  intro T hT
  obtain ⟨a, b, x, hab, da, db, hnadj, dx, hxa, hxb, h5, -⟩ := (appA13 T).2 hT
  have hex := T.excess_add
  have hlow : ∑ v, (5 - T.deg v) ≤ 1 := by omega
  have hG := good_of_low noSep fourCycle (.inl rfl) hlow a
  -- the link of `A₁`
  obtain ⟨hax, f, hf, haf, hxf⟩ := hxa.symm
  obtain ⟨c₁, hc1, hc2, rfl⟩ := T.face_eq_of_mem hf haf hxf hax.symm
  have L1 : T.F a x c₁ := ⟨hax.symm, hc1, hc2.symm, hf⟩
  obtain ⟨b₁, e₁, b₂, c₂, L2, L3, L4, L5, L6, nL, -⟩ := link6 da L1
  nd nL
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := nL
  have hlk : T.lk a = {x, c₁, b₁, e₁, b₂, c₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [mem_R.2 L1.adj, mem_R.2 L2.adj, mem_R.2 L3.adj, mem_R.2 L4.adj, mem_R.2 L5.adj,
        mem_R.2 L6.adj]
    · rw [card_R, da]
      simp [*]
  have deg5 : ∀ {u v}, T.F a u v → u ≠ x → T.deg u = 5 := fun h hx =>
    h5 _ h.1 (fun e => hnadj (e ▸ h.adj)) hx
  have dc₁ := deg5 L2 (Ne.symm n1)
  have db₁ := deg5 L3 (Ne.symm n2)
  have de₁ := deg5 L4 (Ne.symm n3)
  have db₂ := deg5 L5 (Ne.symm n4)
  have dc₂ := deg5 L6 (Ne.symm n5)
  -- the outside vertices on its edges
  obtain ⟨m, hm, O1⟩ := outer hG L6 L1 L2 (Ne.symm n9) n2 (Ne.symm n12)
  obtain ⟨b₃, hb₃, O2⟩ := outer hG L1 L2 L3 n2 n7 n3
  obtain ⟨d₁, hd₁, O3⟩ := outer hG L2 L3 L4 n7 n11 n8
  obtain ⟨d₂, hd₂, O4⟩ := outer hG L3 L4 L5 n11 n14 n12
  obtain ⟨b₄, hb₄, O5⟩ := outer hG L4 L5 L6 n14 (Ne.symm n4) (Ne.symm n3)
  obtain ⟨m', hm', O6⟩ := outer hG L5 L6 L1 (Ne.symm n4) (Ne.symm n9) (Ne.symm n8)
  have na : ∀ {v}, v ∈ T.out a → v ≠ a := fun h => (mem_E.1 h).1
  -- the fans
  obtain ⟨rfl, N0⟩ := merger dx L6 L1 (Ne.symm n9) O6 O1 (na hm') (na hm)
  obtain ⟨P1, N1⟩ := fan dc₁ L1 L2 n2 O1 O2 (na hm) (na hb₃)
  obtain ⟨P2, N2⟩ := fan db₁ L2 L3 n7 O2 O3 (na hb₃) (na hd₁)
  obtain ⟨P3, N3⟩ := fan de₁ L3 L4 n11 O3 O4 (na hd₁) (na hd₂)
  obtain ⟨P4, N4⟩ := fan db₂ L4 L5 n14 O4 O5 (na hd₂) (na hb₄)
  obtain ⟨P5, N5⟩ := fan dc₂ L5 L6 (Ne.symm n4) O5 O6 (na hb₄) (na hm')
  -- `A₂` is the merger
  obtain rfl : b = m' := by
    rcases N0 b hxb with e | e | e | e
    · exact absurd (e ▸ L6.adj) hnadj
    · exact absurd e.symm hab
    · exact absurd (e ▸ L2.adj) hnadj
    · exact e
  -- (A2): the ring has five vertices, and one vertex is left
  have hout := card_E (T := T) (a := a)
  have hrc := hG.ring_card eulerSides (by omega)
  have hsum : ∑ v ∈ T.lk a, T.deg v = 29 := by
    rw [hlk, Finset.sum_insert (by simp [*]), Finset.sum_insert (by simp [*]),
      Finset.sum_insert (by simp [*]), Finset.sum_insert (by simp [*]),
      Finset.sum_insert (by simp [*]), Finset.sum_singleton, dx, dc₁, db₁, de₁, db₂, dc₂]
    norm_num
  have hsub : T.ring a ⊆ T.out a := Finset.filter_subset _ _
  have hone : (T.out a \ T.ring a).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨e₂, he⟩ := Finset.card_eq_one.1 hone
  have hring : ∀ v ∈ T.ring a, v = b ∨ v = b₃ ∨ v = d₁ ∨ v = d₂ ∨ v = b₄ := by
    intro v hv
    obtain ⟨hvE, hk⟩ := Finset.mem_filter.1 hv
    obtain ⟨u, hu, hvu⟩ := T.k_pos.1 hk
    obtain ⟨hva, hav⟩ := mem_E.1 hvE
    have huR : u ∈ T.lk a := by
      rcases mem_N.1 hu with rfl | h
      · exact absurd hvu.symm hav
      · exact mem_R.2 h
    have no : ∀ {w z}, T.F a w z → v ≠ w := fun h e => hav (e ▸ h.adj)
    have o0 := no L1
    have o1 := no L2
    have o2 := no L3
    have o3 := no L4
    have o4 := no L5
    have o5 := no L6
    rw [hlk] at huR
    simp only [Finset.mem_insert, Finset.mem_singleton] at huR
    rcases huR with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases N0 v hvu.symm with e | e | e | e
      exacts [absurd e o5, absurd e hva, absurd e o1, .inl e]
    · rcases N1 v hvu.symm with e | e | e | e | e
      exacts [absurd e o0, absurd e hva, absurd e o2, .inr (.inl e), .inl e]
    · rcases N2 v hvu.symm with e | e | e | e | e
      exacts [absurd e o1, absurd e hva, absurd e o3, .inr (.inr (.inl e)), .inr (.inl e)]
    · rcases N3 v hvu.symm with e | e | e | e | e
      exacts [absurd e o2, absurd e hva, absurd e o4, .inr (.inr (.inr (.inl e))),
        .inr (.inr (.inl e))]
    · rcases N4 v hvu.symm with e | e | e | e | e
      exacts [absurd e o3, absurd e hva, absurd e o5, .inr (.inr (.inr (.inr e))),
        .inr (.inr (.inr (.inl e)))]
    · rcases N5 v hvu.symm with e | e | e | e | e
      exacts [absurd e o4, absurd e hva, absurd e o0, .inl e, .inr (.inr (.inr (.inr e)))]
  have he₂ : e₂ ∈ T.out a \ T.ring a := by rw [he]; simp
  obtain ⟨heE, heR⟩ := Finset.mem_sdiff.1 he₂
  -- the thirteen labels
  let g : Fin 13 → Fin 13 := ![a, b, x, c₁, c₂, b₁, b₂, b₃, b₄, d₁, d₂, e₁, e₂]
  have hg : Function.Surjective g := by
    intro v
    by_cases h1 : v ∈ T.star a
    · rcases mem_N.1 h1 with rfl | h
      · exact ⟨0, rfl⟩
      have h := mem_R.2 h
      rw [hlk] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨11, rfl⟩, ⟨6, rfl⟩, ⟨4, rfl⟩]
    · have h1 : v ∈ T.out a := Finset.mem_compl.2 h1
      by_cases h2 : v ∈ T.ring a
      · rcases hring v h2 with rfl | rfl | rfl | rfl | rfl
        exacts [⟨1, rfl⟩, ⟨7, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨8, rfl⟩]
      · have : v ∈ T.out a \ T.ring a := Finset.mem_sdiff.2 ⟨h1, h2⟩
        rw [he, Finset.mem_singleton] at this
        exact ⟨12, this.symm⟩
  let σ : Equiv.Perm (Fin 13) := Equiv.ofBijective g (Finite.surjective_iff_bijective.1 hg)
  have hbr : b ∈ T.ring a := Finset.mem_filter.2 ⟨hm',
    T.k_pos.2 ⟨x, mem_N.2 (.inr L1.adj), hxb.symm⟩⟩
  refine last (σ := σ) (fun f hf => ?_) (h5 e₂ (na heE) (fun e => heR (e ▸ hbr))
    (fun e => (mem_E.1 heE).2 (e ▸ L1.adj)))
  have mk : ∀ i j k, T.F (g i) (g j) (g k) → ({i, j, k} : Finset (Fin 13)).image σ ∈ T.faces :=
    fun i j k h => by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]; exact h.4
  simp only [starFaces, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk 0 2 3 (show T.F a x c₁ by fx L1)
  · exact mk 0 3 5 (show T.F a c₁ b₁ by fx L2)
  · exact mk 0 5 11 (show T.F a b₁ e₁ by fx L3)
  · exact mk 0 6 11 (show T.F a b₂ e₁ by fx L4)
  · exact mk 0 4 6 (show T.F a c₂ b₂ by fx L5)
  · exact mk 0 2 4 (show T.F a x c₂ by fx L6)
  · exact mk 1 2 3 (show T.F b x c₁ by fx O1)
  · exact mk 1 2 4 (show T.F b x c₂ by fx O6)
  · exact mk 3 5 7 (show T.F c₁ b₁ b₃ by fx O2)
  · exact mk 5 9 11 (show T.F b₁ d₁ e₁ by fx O3)
  · exact mk 6 10 11 (show T.F b₂ d₂ e₁ by fx O4)
  · exact mk 4 6 8 (show T.F c₂ b₂ b₄ by fx O5)
  · exact mk 1 3 7 (show T.F b c₁ b₃ by fx P1)
  · exact mk 5 7 9 (show T.F b₁ b₃ d₁ by fx P2)
  · exact mk 9 10 11 (show T.F d₁ d₂ e₁ by fx P3)
  · exact mk 6 8 10 (show T.F b₂ b₄ d₂ by fx P4)
  · exact mk 1 4 8 (show T.F b c₂ b₄ by fx P5)

end KeplerHand
