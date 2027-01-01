module

public import KeplerHand.Hull.LP

/-! The faces of a nondegenerate program form a simplicial sphere. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
namespace KeplerHand.Hull

variable {n : ℕ} {v : Fin n → V3} {y : Fin n → ℝ}

lemma exists_vtx {f : Finset (Fin n)} (hf : f ∈ faces v y) :
    ∃ m, Feas v y m ∧ tight v y m = f := (mem_faces.1 hf).2

open Classical in
noncomputable def vtx (v : Fin n → V3) (y : Fin n → ℝ) (f : Finset (Fin n)) : V3 :=
  if h : ∃ m, Feas v y m ∧ tight v y m = f then h.choose else 0

lemma vtx_spec {f : Finset (Fin n)} (hf : f ∈ faces v y) :
    Feas v y (vtx v y f) ∧ tight v y (vtx v y f) = f := by
  have h := exists_vtx hf
  unfold vtx; rw [dif_pos h]; exact h.choose_spec

lemma face_eq {f g : Finset (Fin n)} (hf : f ∈ faces v y) (hg : g ∈ faces v y) (h : f ⊆ g) :
    f = g := Finset.eq_of_subset_of_card_le h (by rw [card3 hf, card3 hg])

/-- One improving pivot toward `g`. -/
lemma step (G : Gen v y) {s f g : Finset (Fin n)} (hf : f ∈ faces v y) (hg : g ∈ faces v y)
    (hsf : s ⊆ f) (hsg : s ⊆ g) (hne : f ≠ g) :
    ∃ f' ∈ faces v y, (∃ e, e.card = 2 ∧ s ⊆ e ∧ e ⊆ f ∧ e ⊆ f') ∧
      ⟪∑ i ∈ g, v i, vtx v y f⟫ < ⟪∑ i ∈ g, v i, vtx v y f'⟫ := by
  classical
  set c := ∑ i ∈ g, v i with hc
  obtain ⟨hF, hT⟩ := vtx_spec hf
  obtain ⟨hF', hT'⟩ := vtx_spec hg
  set mf := vtx v y f
  set mg := vtx v y g
  have hI := indep_face G hf
  obtain ⟨k, hk⟩ := exists_comb hI (card3 hf) c
  have : ∃ i ∈ f, i ∉ s ∧ k i < 0 := by
    by_contra hno
    push Not at hno
    have h1 : ⟪c, mg⟫ ≤ ⟪c, mf⟫ := top_le (s := s) (k := k) hF' (by rw [hT']; exact hsg)
      (by rw [hT]; exact hk) (by rw [hT]; exact hno)
    apply hne
    refine (face_eq hg hf fun i hi => ?_).symm
    by_contra hi'
    have hlt : ⟪mf, v i⟫ < y i := lt_of_le_of_ne (hF i) fun h => hi' (hT ▸ mem_tight.2 h)
    refine absurd h1 (not_le.2 ?_)
    rw [hc, sum_inner, sum_inner]
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · rw [real_inner_comm, real_inner_comm mg, mem_tight.1 (by rw [hT']; exact hj : j ∈ tight v y mg)]
      exact hF j
    · rw [real_inner_comm, real_inner_comm mg, mem_tight.1 (by rw [hT']; exact hi : i ∈ tight v y mg)]
      exact hlt
  obtain ⟨i, hi, his, hki⟩ := this
  have hef : f.erase i ⊆ f := Finset.erase_subset _ _
  obtain ⟨m, hm, hem, hm3, hpos⟩ := exists_top G c (s := f.erase i) ⟨mf, hF, by rw [hT]; exact hef⟩
  have hm' : tight v y m ∈ faces v y := mem_faces.2 ⟨hm3, m, hm, rfl⟩
  refine ⟨tight v y m, hm', ⟨f.erase i, by rw [Finset.card_erase_of_mem hi, card3 hf],
    fun j hj => Finset.mem_erase.2 ⟨fun h => his (h ▸ hj), hsf hj⟩, hef, hem⟩, ?_⟩
  have hvm : vtx v y (tight v y m) = m := by
    obtain ⟨-, h⟩ := vtx_spec hm'
    exact tight_inj G (by rw [h, hm3]) h.subset
  rw [hvm]
  have hlt : ⟪m, v i⟫ < y i := by
    refine lt_of_le_of_ne (hm i) fun h => ?_
    have hsub : f = tight v y m := face_eq hf hm' fun j hj => by
      by_cases hji : j = i
      · rw [hji]; exact mem_tight.2 h
      · exact hem (Finset.mem_erase.2 ⟨hji, hj⟩)
    have := hpos k (by rw [← hsub]; exact hk) i (by rw [← hsub]; exact hi)
      (Finset.notMem_erase _ _)
    linarith
  rw [hk, sum_inner, sum_inner]
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m,
        mem_tight.1 (by rw [hT]; exact hj : j ∈ tight v y mf)]
      simp only [conj_trivial]; nlinarith
    · rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m,
        mem_tight.1 (by rw [hT]; exact hj : j ∈ tight v y mf),
        mem_tight.1 (hem (Finset.mem_erase.2 ⟨hji, hj⟩))]
  · rw [inner_smul_left, inner_smul_left, real_inner_comm, real_inner_comm m,
      mem_tight.1 (by rw [hT]; exact hi : i ∈ tight v y mf)]
    simp only [conj_trivial]; nlinarith

/-- adjacency of faces across an edge containing `s` -/
def Near (v : Fin n → V3) (y : Fin n → ℝ) (s f f' : Finset (Fin n)) : Prop :=
  f' ∈ faces v y ∧ ∃ e, e.card = 2 ∧ s ⊆ e ∧ e ⊆ f ∧ e ⊆ f'

lemma reach (G : Gen v y) {s f g : Finset (Fin n)} (hf : f ∈ faces v y) (hg : g ∈ faces v y)
    (hsf : s ⊆ f) (hsg : s ⊆ g) : Relation.ReflTransGen (Near v y s) f g := by
  classical
  let R := (faces v y).filter fun f' => s ⊆ f' ∧ Relation.ReflTransGen (Near v y s) f f'
  obtain ⟨f', hf', hmax⟩ := R.exists_max_image (fun f' => ⟪∑ i ∈ g, v i, vtx v y f'⟫)
    ⟨f, by simp [R, hf, hsf, Relation.ReflTransGen.refl]⟩
  simp only [R, Finset.mem_filter] at hf' hmax
  by_cases h : f' = g
  · exact h ▸ hf'.2.2
  · obtain ⟨f'', h1, ⟨e, h2, h3, h4, h5⟩, h6⟩ := step G hf'.1 hg hf'.2.1 hsg h
    exact absurd (hmax f'' ⟨h1, h3.trans h5, hf'.2.2.tail ⟨h1, e, h2, h3, h4, h5⟩⟩) (not_le.2 h6)

lemma Cone.neg_false (G : Gen v y) {s f : Finset (Fin n)} (hf : f ∈ faces v y)
    (hs : s.card < 3) {c : V3} (h : Cone v s f c) (h' : Cone v s f (-c)) : False := by
  obtain ⟨k, hk, hp⟩ := h
  obtain ⟨l, hl, hq⟩ := h'
  obtain ⟨i, hi, his⟩ : ∃ i ∈ f, i ∉ s := by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card (show f ⊆ s from hno)
    rw [card3 hf] at this; omega
  have := comb_unique (indep_face G hf) (k := fun i => -k i) (l := l)
    (by rw [← hl, hk]; simp) i hi
  have := hp i hi his
  have := hq i hi his
  linarith

theorem edge_two (G : Gen v y) {f e : Finset (Fin n)} (hf : f ∈ faces v y) (hef : e ⊆ f)
    (he : e.card = 2) : ((faces v y).filter (e ⊆ ·)).card = 2 := by
  classical
  obtain ⟨d, hd, hd0⟩ := exists_perp (v := v) (f := e) (by omega)
  have hs : ∃ m, Feas v y m ∧ e ⊆ tight v y m :=
    ⟨_, (vtx_spec hf).1, by rw [(vtx_spec hf).2]; exact hef⟩
  have hone : ∀ f' ∈ faces v y, e ⊆ f' → ∃ i ∈ f', i ∉ e ∧ f' = insert i e := by
    intro f' hf' h
    have : (f' \ e).card = 1 := by rw [Finset.card_sdiff_of_subset h, card3 hf', he]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 this
    have hi' : i ∈ f' \ e := by rw [hi]; simp
    rw [Finset.mem_sdiff] at hi'
    refine ⟨i, hi'.1, hi'.2, ?_⟩
    rw [Finset.insert_eq, ← hi, Finset.sdiff_union_of_subset h]
  have hval : ∀ f' ∈ faces v y, ∀ i, i ∉ e → f' = insert i e → ∀ k : Fin n → ℝ,
      d = ∑ j ∈ f', k j • v j → k i * ⟪d, v i⟫ = ⟪d, d⟫ := by
    intro f' _ i hie hfi k hk
    have : ⟪d, d⟫ = ⟪d, ∑ j ∈ f', k j • v j⟫ := by rw [← hk]
    rw [this, inner_sum, hfi, Finset.sum_insert hie, Finset.sum_eq_zero, add_zero, inner_smul_right]
    intro j hj; rw [inner_smul_right, hd0 j hj, mul_zero]
  have hdd : ⟪d, d⟫ ≠ 0 := inner_self_ne_zero.2 hd
  have hN : Nondeg v y e d := by
    intro f' hf' hef' k hk i hi hie h0
    obtain ⟨i', hi', hie', hfi⟩ := hone f' hf' hef'
    have : i = i' := by
      rw [hfi, Finset.mem_insert] at hi; exact hi.resolve_right hie
    subst this
    have := hval f' hf' i hie hfi k hk
    rw [h0, zero_mul] at this; exact hdd this.symm
  have hN' : Nondeg v y e (-d) := by
    intro f' hf' hef' k hk i hi hie h0
    refine hN f' hf' hef' (fun j => -k j) ?_ i hi hie (by simp [h0])
    simp only [neg_smul, Finset.sum_neg_distrib]; rw [← hk, neg_neg]
  obtain ⟨f₁, ⟨h1, h1e, h1c⟩, u1⟩ := existsUnique_cone G hs hN
  obtain ⟨f₂, ⟨h2, h2e, h2c⟩, u2⟩ := existsUnique_cone G hs hN'
  have hne : f₁ ≠ f₂ := by
    rintro rfl; exact Cone.neg_false G h1 (by omega) h1c h2c
  have : (faces v y).filter (e ⊆ ·) = {f₁, f₂} := by
    ext f'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hf', hef'⟩
      obtain ⟨i, hi, hie, hfi⟩ := hone f' hf' hef'
      obtain ⟨k, hk⟩ := exists_comb (indep_face G hf') (card3 hf') d
      have hon : ∀ j ∈ f', j ∉ e → j = i := fun j hj hje => by
        rw [hfi, Finset.mem_insert] at hj; exact hj.resolve_right hje
      rcases lt_trichotomy (k i) 0 with h | h | h
      · right; exact u2 f' ⟨hf', hef', fun j => -k j, by
          simp only [neg_smul, Finset.sum_neg_distrib]; rw [← hk],
          fun j hj hje => by rw [hon j hj hje]; linarith⟩
      · exact absurd h (hN f' hf' hef' k hk i hi hie)
      · left; exact u1 f' ⟨hf', hef', k, hk, fun j hj hje => by rw [hon j hj hje]; exact h⟩
    · rintro (rfl | rfl)
      · exact ⟨h1, h1e⟩
      · exact ⟨h2, h2e⟩
  rw [this, Finset.card_pair hne]

lemma exists_face (G : Gen v y) (i : Fin n) : ∃ f ∈ faces v y, i ∈ f := by
  obtain ⟨m, hm, hi⟩ := G.vert i
  obtain ⟨m', h1, h2, h3, -⟩ := exists_top G 0 (s := {i})
    ⟨m, hm, by simpa [mem_tight] using hi⟩
  exact ⟨_, mem_faces.2 ⟨h3, m', h1, rfl⟩, by simpa using h2⟩

theorem conn (G : Gen v y) : (SimpleGraph.fromRel
      (fun a b : Fin n => ∃ f ∈ faces v y, a ∈ f ∧ b ∈ f)).Connected := by
  classical
  set Γ := SimpleGraph.fromRel (fun a b : Fin n => ∃ f ∈ faces v y, a ∈ f ∧ b ∈ f)
  have same : ∀ f ∈ faces v y, ∀ a ∈ f, ∀ b ∈ f, Γ.Reachable a b := by
    intro f hf a ha b hb
    by_cases h : a = b
    · rw [h]
    · exact SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.fromRel_adj]; exact ⟨h, Or.inl ⟨f, hf, ha, hb⟩⟩)
  have chain : ∀ f g, f ∈ faces v y → Relation.ReflTransGen (Near v y ∅) f g →
      g ∈ faces v y ∧ ∀ a ∈ f, ∀ b ∈ g, Γ.Reachable a b := by
    intro f g hf h
    induction h with
    | refl => exact ⟨hf, same f hf⟩
    | tail _ h ih =>
      obtain ⟨h1, e, h2, -, h4, h5⟩ := h
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
      exact ⟨h1, fun a ha b hb => (ih.2 a ha x (h4 hx)).trans (same _ h1 x (h5 hx) b hb)⟩
  have hne : Nonempty (Fin n) := by
    obtain ⟨m, hm⟩ := G.ne
    obtain ⟨m', -, -, h3, -⟩ := exists_top G 0 (s := ∅) ⟨m, hm, by simp⟩
    obtain ⟨x, -⟩ := Finset.card_pos.1 (by omega : 0 < (tight v y m').card)
    exact ⟨x⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, hf, ha⟩ := exists_face G a
  obtain ⟨g, hg, hb⟩ := exists_face G b
  exact (chain f g hf (reach G hf hg (by simp) (by simp))).2 a ha b hb

theorem link_conn (G : Gen v y) (x : Fin n) : ((SimpleGraph.fromRel
      (fun a b : Fin n => ({x, a, b} : Finset (Fin n)) ∈ faces v y ∧ a ≠ x ∧ b ≠ x)).induce
      {a | a ≠ x ∧ ∃ f ∈ faces v y, x ∈ f ∧ a ∈ f}).Connected := by
  classical
  set S : Set (Fin n) := {a | a ≠ x ∧ ∃ f ∈ faces v y, x ∈ f ∧ a ∈ f} with hS
  set Γ := (SimpleGraph.fromRel
      (fun a b : Fin n => ({x, a, b} : Finset (Fin n)) ∈ faces v y ∧ a ≠ x ∧ b ≠ x)).induce S
  have same : ∀ f ∈ faces v y, x ∈ f → ∀ a b : S, a.1 ∈ f → b.1 ∈ f → Γ.Reachable a b := by
    intro f hf hx a b ha hb
    by_cases h : a = b
    · rw [h]
    · have hab : a.1 ≠ b.1 := fun h' => h (Subtype.ext h')
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj]
      refine ⟨hab, Or.inl ⟨?_, a.2.1, b.2.1⟩⟩
      have hc : ({x, a.1, b.1} : Finset (Fin n)).card = 3 :=
        Finset.card_eq_three.2 ⟨x, a, b, a.2.1.symm, b.2.1.symm, hab, rfl⟩
      rwa [Finset.eq_of_subset_of_card_le (s := {x, a.1, b.1}) (t := f)
        (by simp [Finset.insert_subset_iff, hx, ha, hb]) (by rw [hc, card3 hf])]
  have chain : ∀ f g, f ∈ faces v y → x ∈ f → Relation.ReflTransGen (Near v y {x}) f g →
      (g ∈ faces v y ∧ x ∈ g) ∧ ∀ a b : S, a.1 ∈ f → b.1 ∈ g → Γ.Reachable a b := by
    intro f g hf hx h
    induction h with
    | refl => exact ⟨⟨hf, hx⟩, same f hf hx⟩
    | tail _ h ih =>
      obtain ⟨h1, e, h2, h3, h4, h5⟩ := h
      have hxe : x ∈ e := by simpa using h3
      obtain ⟨z, hz⟩ := Finset.card_pos.1
        (by rw [Finset.card_erase_of_mem hxe]; omega : 0 < (e.erase x).card)
      rw [Finset.mem_erase] at hz
      have hzS : z ∈ S := ⟨hz.1, _, h1, h5 hxe, h5 hz.2⟩
      exact ⟨⟨h1, h5 hxe⟩, fun a b ha hb =>
        (ih.2 a ⟨z, hzS⟩ ha (h4 hz.2)).trans (same _ h1 (h5 hxe) ⟨z, hzS⟩ b (h5 hz.2) hb)⟩
  have hne : Nonempty S := by
    obtain ⟨f, hf, hx⟩ := exists_face G x
    obtain ⟨z, hz⟩ := Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hx, card3 hf]; omega : 0 < (f.erase x).card)
    rw [Finset.mem_erase] at hz
    exact ⟨⟨z, hz.1, f, hf, hx, hz.2⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨-, f, hf, hxf, ha⟩ := a.2
  obtain ⟨-, g, hg, hxg, hb⟩ := b.2
  exact (chain f g hf hxf (reach G hf hg (by simpa) (by simpa))).2 a b ha hb

lemma exists_generic (v : Fin n → V3) :
    ∃ c : V3, ∀ e : Finset (Fin n), e.card < 3 → c ∉ Submodule.span ℝ (v '' (e : Set (Fin n))) := by
  classical
  have : MeasureTheory.volume (⋃ e ∈ {e : Finset (Fin n) | e.card < 3},
      (Submodule.span ℝ (v '' (e : Set (Fin n))) : Set V3)) = 0 := by
    rw [MeasureTheory.measure_biUnion_null_iff (Set.toFinite _).countable]
    intro e he
    apply MeasureTheory.Measure.addHaar_submodule
    intro h
    have he : e.card < 3 := by simpa using he
    have h1 := finrank_span_finset_le_card (R := ℝ) (e.image v)
    rw [Finset.coe_image, Set.finrank, h, finrank_top] at h1
    have h3 : Module.finrank ℝ V3 = 3 := by simp
    have := Finset.card_image_le (s := e) (f := v)
    omega
  by_contra hno
  push Not at hno
  have hu : (⋃ e ∈ {e : Finset (Fin n) | e.card < 3},
      (Submodule.span ℝ (v '' (e : Set (Fin n))) : Set V3)) = Set.univ := by
    ext c
    obtain ⟨e, he, hc⟩ := hno c
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨e, by simpa using he, hc⟩
  rw [hu] at this
  exact (isOpen_univ.measure_pos MeasureTheory.volume ⟨0, trivial⟩).ne' this

theorem card_faces (G : Gen v y) : (faces v y).card + 4 = 2 * n := by
  classical
  obtain ⟨c, hc⟩ := exists_generic v
  have hN : ∀ s, Nondeg v y s c := by
    intro s f hf _ k hk i hi _ h0
    refine hc (f.erase i) (by rw [Finset.card_erase_of_mem hi, card3 hf]; omega) ?_
    rw [hk, ← Finset.add_sum_erase f _ hi, h0, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hN' : ∀ s, Nondeg v y s (-c) := by
    intro s f hf hs k hk i hi his h0
    refine hN s f hf hs (fun j => -k j) ?_ i hi his (by simp [h0])
    simp only [neg_smul, Finset.sum_neg_distrib]; rw [← hk, neg_neg]
  -- one face over each vertex, one face over the empty set
  have cnt : ∀ c : V3, (∀ s, Nondeg v y s c) →
      ∑ f ∈ faces v y, (f.filter fun i => Cone v {i} f c).card = n := by
    intro c hN
    have h1 : ∀ i, ((faces v y).filter fun f => i ∈ f ∧ Cone v {i} f c).card = 1 := by
      intro i
      obtain ⟨m, hm, hi⟩ := G.vert i
      obtain ⟨f, ⟨h1, h2, h3⟩, u⟩ := existsUnique_cone G (s := {i}) (c := c)
        ⟨m, hm, by simpa [mem_tight] using hi⟩ (hN _)
      refine Finset.card_eq_one.2 ⟨f, ?_⟩
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b, d⟩; exact u g ⟨a, by simpa using b, d⟩
      · rintro rfl; exact ⟨h1, by simpa using h2, h3⟩
    calc _ = ∑ f ∈ faces v y, ∑ i : Fin n, if i ∈ f ∧ Cone v {i} f c then 1 else 0 := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.card_filter]; congr 1; ext i; simp
      _ = ∑ i : Fin n, 1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.card_filter]; exact h1 i
      _ = n := by simp
  have cnt0 : ∀ c : V3, (∀ s, Nondeg v y s c) →
      ∑ f ∈ faces v y, (if Cone v ∅ f c then 2 else 0) = 2 := by
    intro c hN
    obtain ⟨m, hm⟩ := G.ne
    obtain ⟨f, ⟨h1, h2, h3⟩, u⟩ := existsUnique_cone G (s := ∅) (c := c) ⟨m, hm, by simp⟩ (hN _)
    rw [Finset.sum_eq_single_of_mem f h1, ite_eq_left h3]
    intro g hg hne
    exact ite_eq_right fun h => hne (u g ⟨hg, by simp, h⟩)
  have per : ∀ f ∈ faces v y, (f.filter fun i => Cone v {i} f c).card +
      (f.filter fun i => Cone v {i} f (-c)).card =
      1 + ((if Cone v ∅ f c then 2 else 0) + (if Cone v ∅ f (-c) then 2 else 0)) := by
    intro f hf
    obtain ⟨k, hk⟩ := exists_comb (indep_face G hf) (card3 hf) c
    have hk0 : ∀ i ∈ f, k i ≠ 0 := fun i hi => hN ∅ f hf (by simp) k hk i hi (by simp)
    have e1 : ∀ s, Cone v s f c ↔ ∀ i ∈ f, i ∉ s → 0 < k i := by
      intro s
      refine ⟨?_, fun h => ⟨k, hk, h⟩⟩
      rintro ⟨l, hl, h⟩ i hi his
      rw [comb_unique (indep_face G hf) (hk.symm.trans hl) i hi]; exact h i hi his
    have e2 : ∀ s, Cone v s f (-c) ↔ ∀ i ∈ f, i ∉ s → k i < 0 := by
      intro s
      have hk' : -c = ∑ i ∈ f, (-k i) • v i := by
        simp only [neg_smul, Finset.sum_neg_distrib]; rw [← hk]
      constructor
      · rintro ⟨l, hl, h⟩ i hi his
        have := comb_unique (indep_face G hf) (k := fun i => -k i) (hk'.symm.trans hl) i hi
        have := h i hi his; linarith
      · exact fun h => ⟨fun i => -k i, hk', fun i hi his => by have := h i hi his; linarith⟩
    simp only [e1, e2]
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 (card3 hf)
    have ka := hk0 a (by simp)
    have kb := hk0 b (by simp)
    have kd := hk0 d (by simp)
    rcases lt_or_gt_of_ne ka with ha | ha <;> rcases lt_or_gt_of_ne kb with hb | hb <;>
      rcases lt_or_gt_of_ne kd with hd | hd <;>
      simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hd, hab, had, hbd, hab.symm,
        had.symm, hbd.symm, ha.le, hb.le, hd.le, not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 hd.le]
  have h1 := cnt c hN
  have h2 := cnt (-c) hN'
  have h3 := cnt0 c hN
  have h4 := cnt0 (-c) hN'
  have h5 := Finset.sum_congr rfl per
  simp only [Finset.sum_add_distrib] at h5
  rw [h1, h2, h3, h4] at h5
  simp at h5
  omega

/-- The triangulated sphere. -/
noncomputable def tri (G : Gen v y) : SphereTri n where
  faces := faces v y
  card_face := fun _ hf => card3 hf
  edge_two := fun _ hf _ he h2 => edge_two G hf he h2
  link_conn := link_conn G
  conn := conn G
  card_faces := card_faces G

end KeplerHand.Hull
