module

public import KeplerHand.Contracts.DiskCounts
public import KeplerHand.Graph.Euler

/-! Appendix A of Chapter 2: the exterior walk of the internal graph of a disk, and the two sides
of a chordless cycle. All by counting, from `eulerSides`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

theorem mem_rim {S : Finset (Fin n)} {v : Fin n} :
    v ∈ T.rim S ↔ v ∈ S ∧ ∃ w, w ∉ S ∧ T.Adj v w := by
  classical simp only [rim, Finset.mem_filter]
theorem rim_sub (S : Finset (Fin n)) : T.rim S ⊆ S := fun _ h => (mem_rim.1 h).1

theorem q_split {A B C : Finset (Fin n)} {v : Fin n}
    (h : ∀ f ∈ T.faces, (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ C) ↔
      ((v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ A) ∨ (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ B)))
    (h' : ∀ f ∈ T.faces, (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ A) → ¬ (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ B)) :
    T.q C v = T.q A v + T.q B v := by
  have e : ∀ S : Finset (Fin n), T.q S v =
      ∑ f ∈ T.faces, if v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ S then 1 else 0 := by
    intro S; unfold q Ch2.pairs; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ => by congr
  rw [e, e, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf => ?_
  have h1 := h f hf; have h2 := h' f hf
  by_cases a : (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ A)
  · rw [ite_eq_left (h1.2 (.inl a)), ite_eq_left a, ite_eq_right (h2 a)]
  · by_cases b : (v ∈ f ∧ ∀ a ∈ f, a ≠ v → a ∈ B)
    · rw [ite_eq_left (h1.2 (.inr b)), ite_eq_right a, ite_eq_left b]
    · rw [ite_eq_right (fun c => (h1.1 c).elim a b), ite_eq_right a, ite_eq_right b]

theorem adj_of_face {f : Finset (Fin n)} (hf : f ∈ T.faces) {a b : Fin n} (ha : a ∈ f) (hb : b ∈ f)
    (h : a ≠ b) : T.Adj a b := ⟨h, f, hf, ha, hb⟩

theorem rim_k_lt_deg {S : Finset (Fin n)} {v w : Fin n} (hw : w ∉ S) (h : T.Adj v w) :
    T.k S v < T.deg v := by
  have := T.k_compl S v
  have := (T.k_pos (S := Sᶜ) (v := v)).2 ⟨w, by simpa using hw, h⟩
  omega

theorem Conn.k_pos {S : Finset (Fin n)} (h : T.Conn S) (h2 : 2 ≤ S.card) {v : Fin n} (hv : v ∈ S) :
    0 < T.k S v := by
  by_contra h0
  have h0 : T.k S v = 0 := by omega
  rw [k_zero] at h0
  have := h.2 {v} (by simpa using hv) ⟨v, by simp⟩ (by
    intro a ha b hb hab; rw [Finset.mem_singleton] at ha; subst ha; exact absurd hab (h0 b hb))
  rw [← this] at h2; simp at h2

theorem rimLe : RimLe := by
  intro n T S h h2
  rw [x_eq, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun v hv => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun v => T.w S v) (rim_sub S))
  obtain ⟨hvS, w, hw, hvw⟩ := mem_rim.1 hv
  exact T.one_le_w S v (h.1.k_pos h2 hvS) (rim_k_lt_deg hw hvw)

/-- `χ` adds over two disjoint sets if no face has a corner in the second and one
outside their union. -/
theorem chi_add {S A B : Finset (Fin n)} (hd : Disjoint A B) (hS : A ∪ B = S)
    (h : ∀ f ∈ T.faces, f ∩ B = ∅ ∨ f ⊆ S) : T.chi S = T.chi A + T.chi B := by
  have key : T.facesMeet S 2 + T.facesMeet S 3 =
      T.facesMeet A 2 + T.facesMeet A 3 + (T.facesMeet B 2 + T.facesMeet B 3) := by
    unfold facesMeet
    simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have h3 := T.card_face f hf
    have e : (f ∩ S).card = (f ∩ A).card + (f ∩ B).card := by
      rw [← hS, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    have hle : (f ∩ S).card ≤ 3 := h3 ▸ Finset.card_le_card Finset.inter_subset_left
    have hc : (f ∩ B).card = 0 ∨ (f ∩ A).card + (f ∩ B).card = 3 := by
      rcases h f hf with h | h
      · left; rw [h]; rfl
      · right; rw [← e, Finset.inter_eq_left.2 h, h3]
    rw [e] at hle ⊢
    generalize (f ∩ A).card = a at *
    generalize (f ∩ B).card = b at *
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> simp_all
  have hc : S.card = A.card + B.card := by rw [← hS, Finset.card_union_of_disjoint hd]
  unfold chi; omega

/-- `χ` adds over two disjoint sets with no edge between them. -/
theorem chi_add' {A B : Finset (Fin n)} (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ T.Adj a b) : T.chi (A ∪ B) = T.chi A + T.chi B := by
  have key : T.facesMeet (A ∪ B) 2 + T.facesMeet (A ∪ B) 3 =
      T.facesMeet A 2 + T.facesMeet A 3 + (T.facesMeet B 2 + T.facesMeet B 3) := by
    unfold facesMeet
    simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have h3 := T.card_face f hf
    have hle : (f ∩ (A ∪ B)).card ≤ 3 := h3 ▸ Finset.card_le_card Finset.inter_subset_left
    have hc : (f ∩ B).card = 0 ∨ (f ∩ A).card = 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
      rw [Finset.mem_inter] at ha hb
      exact h a ha.2 b hb.2 (adj_of_face hf ha.1 hb.1 fun e =>
        Finset.disjoint_left.1 hd ha.2 (e ▸ hb.2))
    have e : (f ∩ (A ∪ B)).card = (f ∩ A).card + (f ∩ B).card := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    rw [e] at hle ⊢
    generalize (f ∩ A).card = a at *
    generalize (f ∩ B).card = b at *
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> simp_all
  have hc : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
  unfold chi; omega

theorem k_le_pred {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) : T.k S v ≤ S.card - 1 := by
  classical
  rw [k_eq_card, ← Finset.card_erase_of_mem hv]
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha
  exact Finset.mem_erase.2 ⟨ha.2.1.symm, ha.1⟩

theorem sum_k_split {S A B : Finset (Fin n)} (hd : Disjoint A B) (hS : A ∪ B = S) :
    ∑ v ∈ S, T.k S v = ∑ v ∈ A, T.k A v + 2 * ∑ v ∈ B, T.k A v + ∑ v ∈ B, T.k B v := by
  have h := T.sum_k_comm A B
  subst hS
  rw [Finset.sum_union hd]
  simp_rw [k_union T _ _ _ hd, Finset.sum_add_distrib]
  rw [h]; ring

/-- (F7) with the exact number of edges off the rim. -/
theorem rimBoundEdges {S : Finset (Fin n)} (h : T.Side S) (ht : S.card ≤ T.edgesIn S) :
    (T.rim S).card + ∑ v ∈ S \ T.rim S, T.deg v ≤ T.edgesIn S + T.edgesIn (S \ T.rim S) := by
  have ht2 : 2 * T.edgesIn S = ∑ v ∈ S, T.k S v := by rw [two_edges, sum_k]
  set M := T.rim S with hM
  set O := S \ M with hO
  have hMS : M ⊆ S := rim_sub S
  have hd : Disjoint M O := Finset.disjoint_sdiff
  have hU : M ∪ O = S := Finset.union_sdiff_of_subset hMS
  have hc : S.card = M.card + O.card := by rw [← hU, Finset.card_union_of_disjoint hd]
  have hout : ∀ v ∈ O, ∀ w, T.Adj v w → w ∈ S := by
    intro v hv w hw
    by_contra hwS
    rw [hO, Finset.mem_sdiff] at hv
    exact hv.2 (mem_rim.2 ⟨hv.1, w, hwS, hw⟩)
  rcases O.eq_empty_or_nonempty with h0 | h0
  · rw [h0] at hc ⊢; simp only [Finset.card_empty, Finset.sum_empty] at hc ⊢; omega
  have hchi : T.chi S = T.chi M + T.chi O := by
    refine chi_add hd hU fun f hf => ?_
    rcases (f ∩ O).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact .inl h
    · rw [Finset.mem_inter] at hv
      refine .inr fun w hw => ?_
      by_cases e : v = w
      · subst e; rw [← hU]; exact Finset.mem_union_right _ hv.2
      · exact hout v hv.2 w (adj_of_face hf hv.1 hw e)
  have hOc : Oᶜ = Sᶜ ∪ M := by
    ext x; have : x ∈ M → x ∈ S := fun h => hMS h
    simp only [hO, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hconn : T.Conn Oᶜ := by
    rw [hOc]
    refine h.2.union fun C hC ⟨c, hc⟩ _ => ⟨c, hc, ?_⟩
    obtain ⟨_, w, hw, hcw⟩ := mem_rim.1 (hC hc)
    exact ⟨w, by simpa using hw, hcw⟩
  have h1 := chi_ge eulerSides h0 hconn
  have h2 := h.chi eulerSides
  have h3 := T.sum_k M
  have h4 : (2 * M.card : ℤ) ≤ ∑ v ∈ M, T.k M v := by
    unfold chi at hchi h1 h2; push_cast [h3]; omega
  have h4 : 2 * M.card ≤ ∑ v ∈ M, T.k M v := by exact_mod_cast h4
  have h5 := sum_k_split (T := T) hd hU
  have h6 : ∑ v ∈ O, T.deg v = ∑ v ∈ O, T.k M v + ∑ v ∈ O, T.k O v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← T.k_union _ _ _ hd, hU, ← T.k_compl S v]
    rw [T.k_zero.2 fun a ha hva => (Finset.mem_compl.1 ha) (hout v hv a hva)]; rfl
  have h7 : 2 * T.edgesIn O = ∑ v ∈ O, T.k O v := by rw [two_edges, sum_k]
  omega

theorem rimBound : RimBound := by
  intro n T S h ht
  have h1 := rimBoundEdges h ht
  have h2 : T.edgesIn (S \ T.rim S) ≤ (S \ T.rim S).card.choose 2 := by
    unfold edgesIn
    exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard _ _).le
  omega

theorem holeSides : HoleSides := by
  intro n T C hC
  -- no face inside `C`
  have hnf : ∀ f ∈ T.faces, ¬ f ⊆ C := by
    intro f hf hfC
    have := hC.conn.2 f hfC (Finset.card_pos.1 (by rw [T.card_face f hf]; norm_num)) (by
      intro a ha b hb hab
      by_contra hbf
      have h1 := hC.two a (hfC ha)
      classical
      rw [k_eq_card] at h1
      have h2 : (insert b (f.erase a)) ⊆ C.filter fun x => T.Adj a x := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_erase] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | ⟨h1, h2⟩
        · exact ⟨hb, hab⟩
        · exact ⟨hfC h2, adj_of_face hf ha h2 h1.symm⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_insert_of_notMem (fun h => hbf (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, T.card_face f hf, h1] at h3
      omega)
    exact hC.not_face (this ▸ hf)
  have hphi : T.facesMeet C 3 = 0 := by
    unfold facesMeet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf h
    exact hnf f hf (Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h, T.card_face f hf])))
  have hsk : ∑ v ∈ C, T.k C v = 2 * C.card := by
    rw [Finset.sum_congr rfl hC.two, Finset.sum_const, smul_eq_mul, mul_comm]
  have hx := T.sum_k C
  have hchiC : T.chi C = 0 := by unfold chi; omega
  have hchiCc := T.chi_compl C
  have hne : (Cᶜ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, hchiC] at hchiCc
    have : T.chi ∅ = 0 := by
      unfold chi facesMeet; simp
    omega
  obtain ⟨S, hSC, hS, hScl⟩ := T.exists_comp _ hne
  set S' := Cᶜ \ S with hS'
  have hdj : Disjoint S S' := Finset.disjoint_sdiff
  have hU : S ∪ S' = Cᶜ := Finset.union_sdiff_of_subset hSC
  have hna : ∀ a ∈ S, ∀ b ∈ S', ¬ T.Adj a b := by
    intro a ha b hb hab
    rw [hS', Finset.mem_sdiff] at hb
    exact hb.2 (hScl a ha b hb.1 hab)
  have hadd : T.chi S + T.chi S' = 4 := by rw [← chi_add' hdj hna, hU]; omega
  have hSc : Sᶜ = C ∪ S' := by
    ext x; have : x ∈ S → x ∈ Cᶜ := fun h => hSC h
    simp only [hS', Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union] at this ⊢; tauto
  have hSc' : S'ᶜ = C ∪ S := by
    ext x; have : x ∈ S → x ∈ Cᶜ := fun h => hSC h
    simp only [hS', Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union] at this ⊢; tauto
  have hto : ∀ A B : Finset (Fin n), (∀ x, x ∈ C ∨ x ∈ A ∨ x ∈ B) → Disjoint A C →
      (∀ a ∈ A, ∀ b ∈ B, ¬ T.Adj a b) →
      ∀ D ⊆ A, D.Nonempty → (∀ a ∈ D, ∀ b ∈ A, T.Adj a b → b ∈ D) → ∃ a ∈ D, ∃ b ∈ C, T.Adj a b := by
    intro A B hAB hAC hn D hD hDn hcl
    have : (Dᶜ : Finset (Fin n)).Nonempty := by
      obtain ⟨c, hc⟩ := hC.conn.1
      exact ⟨c, Finset.mem_compl.2 fun h => Finset.disjoint_left.1 hAC (hD h) hc⟩
    obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out hDn this
    refine ⟨a, ha, b, ?_, hab⟩
    rcases hAB b with h | h | h
    · exact h
    · exact absurd (hcl a ha b h hab) hb
    · exact absurd hab (hn a (hD ha) b h)
  have hcov : ∀ x, x ∈ C ∨ x ∈ S ∨ x ∈ S' := by
    intro x; by_cases h : x ∈ C
    · exact .inl h
    · right; rw [← Finset.mem_union, hU]; exact Finset.mem_compl.2 h
  have hdS : Disjoint S C := Finset.disjoint_left.2 fun x h => Finset.mem_compl.1 (hSC h)
  have hdS' : Disjoint S' C := Finset.disjoint_left.2 fun x h =>
    Finset.mem_compl.1 (Finset.mem_sdiff.1 h).1
  have hna' : ∀ a ∈ S', ∀ b ∈ S, ¬ T.Adj a b := fun a ha b hb h => hna b hb a ha h.symm
  have c1 : T.Conn Sᶜ := by
    rw [hSc]; exact hC.conn.union (hto S' S (fun x => (hcov x).imp_right Or.symm) hdS' hna')
  have c2 : T.Conn S'ᶜ := by rw [hSc']; exact hC.conn.union (hto S S' hcov hdS hna)
  have sS : T.Side S := ⟨hS, c1⟩
  have x1 := sS.chi eulerSides
  have hS'ne : S'.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hadd
    have : T.chi ∅ = 0 := by unfold chi facesMeet; simp
    omega
  have sS' : T.Side S' := ⟨conn_of_chi eulerSides hS'ne c2 (by omega), c2⟩
  -- every vertex of `C` sees a side
  have hsee : ∀ A B : Finset (Fin n), T.Side A → T.Side B → Disjoint A B → A ∪ B = Cᶜ →
      (∀ a ∈ A, ∀ b ∈ B, ¬ T.Adj a b) → Aᶜ = C ∪ B → ∀ c ∈ C, ∃ a ∈ A, T.Adj c a := by
    intro A B sA sB hAB hABu hnab hAc c hc
    classical
    set D := C.filter fun c => ∃ a ∈ A, T.Adj c a with hD
    set R := B ∪ (C \ D) with hR
    have hmem : ∀ x, x ∈ C ↔ ¬ (x ∈ A ∨ x ∈ B) := by
      intro x; rw [← Finset.mem_union, hABu, Finset.mem_compl, not_not]
    have hDC : D ⊆ C := Finset.filter_subset _ _
    have hdis : ∀ x, x ∈ A → x ∉ B := fun x h => Finset.disjoint_left.1 hAB h
    have hDc : Dᶜ = A ∪ R := by
      ext x; have h1 := hmem x; have : x ∈ D → x ∈ C := fun h => hDC h
      simp only [hR, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hRc : Rᶜ = A ∪ D := by
      ext x; have h1 := hmem x; have : x ∈ D → x ∈ C := fun h => hDC h
      have := hdis x
      simp only [hR, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdAR : Disjoint A R := by
      refine Finset.disjoint_left.2 fun x hx hxR => ?_
      rw [hR, Finset.mem_union, Finset.mem_sdiff] at hxR
      rcases hxR with h | h
      · exact hdis x hx h
      · exact ((hmem x).1 h.1) (.inl hx)
    have hnAR : ∀ a ∈ A, ∀ b ∈ R, ¬ T.Adj a b := by
      intro a ha b hb hab
      rw [hR, Finset.mem_union, Finset.mem_sdiff] at hb
      rcases hb with h | h
      · exact hnab a ha b h hab
      · exact h.2 (Finset.mem_filter.2 ⟨h.1, a, ha, hab.symm⟩)
    have hRn : R.Nonempty := sB.1.1.mono Finset.subset_union_left
    have hRcc : T.Conn Rᶜ := by
      rw [hRc]
      refine sA.1.union fun E hE ⟨e, he⟩ _ => ⟨e, he, (Finset.mem_filter.1 (hE he)).2⟩
    have y1 := chi_ge eulerSides hRn hRcc
    have y2 := sA.chi eulerSides
    have y3 := chi_add' hdAR hnAR
    rw [← hDc] at y3
    have y4 := T.chi_compl D
    have y5 := T.sum_k D
    have hk : ∀ v ∈ D, T.k D v ≤ 2 := fun v hv => (hC.two v (hDC hv)) ▸ T.k_mono _ _ v hDC
    have hphiD : T.facesMeet D 3 = 0 := by
      unfold facesMeet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf h
      exact hnf f hf ((Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [h, T.card_face f hf]))).trans hDC)
    have y6 : 2 * D.card ≤ ∑ v ∈ D, T.k D v := by unfold chi at *; omega
    have y7 : ∀ v ∈ D, T.k D v = 2 := by
      have : ∑ v ∈ D, T.k D v = ∑ v ∈ D, 2 := by
        refine le_antisymm (Finset.sum_le_sum hk) ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact y6
      exact (Finset.sum_eq_sum_iff_of_le hk).1 this
    have hDn : D.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out sA.1.1 sA.2.1
      have hb' : b ∈ C := by
        have : b ∈ Aᶜ := Finset.mem_compl.2 hb
        rw [hAc, Finset.mem_union] at this
        exact this.resolve_right fun h => hnab a ha b h hab
      exact ⟨b, Finset.mem_filter.2 ⟨hb', a, ha, hab.symm⟩⟩
    have hDe : D = C := by
      refine hC.conn.2 D hDC hDn fun a ha b hb hab => ?_
      by_contra hbD
      have h1 := y7 a ha
      have h2 := hC.two a (hDC ha)
      have h3 : D ∪ (C \ D) = C := Finset.union_sdiff_of_subset hDC
      rw [← h3, k_union T _ _ _ Finset.disjoint_sdiff, h1] at h2
      have := (T.k_pos (S := C \ D) (v := a)).2 ⟨b, Finset.mem_sdiff.2 ⟨hb, hbD⟩, hab⟩
      omega
    rw [← hDe] at hc
    exact (Finset.mem_filter.1 hc).2
  have s1 := hsee S S' sS sS' hdj hU hna hSc
  have s2 := hsee S' S sS' sS hdj.symm (by rw [Finset.union_comm, hU]) hna' hSc'
  -- one arc on each side at each vertex of `C`
  have hw : ∀ c ∈ C, T.w S c = 1 ∧ T.w S' c = 1 := by
    intro c hc
    have hpos : 0 < T.k C c := by rw [hC.two c hc]; norm_num
    obtain ⟨d, hd, hcd⟩ := T.k_pos.1 hpos
    have a1 := T.one_le_w S c (T.k_pos.2 (s1 c hc))
      (rim_k_lt_deg (Finset.disjoint_right.1 hdS hd) hcd)
    have a2 := T.one_le_w S' c (T.k_pos.2 (s2 c hc))
      (rim_k_lt_deg (Finset.disjoint_right.1 hdS' hd) hcd)
    have b0 : T.q C c = 0 := by
      have h1 := T.cnt_three C c hc
      have h2 : T.cnt C 3 c = 0 := by
        have := T.sum_cnt C 3
        rw [hphi, mul_zero, Finset.sum_eq_zero_iff] at this
        exact this c hc
      omega
    have b1 := T.k_eq C c
    have b2 := T.w_compl C c
    have b3 := hC.two c hc
    have b4 : T.w Cᶜ c = T.w S c + T.w S' c := by
      have e1 := T.k_eq Cᶜ c
      have e2 := T.k_eq S c
      have e3 := T.k_eq S' c
      have e4 : T.k Cᶜ c = T.k S c + T.k S' c := by rw [← hU, k_union T _ _ _ hdj]
      have e5 : T.q Cᶜ c = T.q S c + T.q S' c := by
        refine q_split (fun f hf => ?_) fun f hf h1 h2 => ?_
        · rw [← hU]
          simp only [Finset.mem_union]
          constructor
          · rintro ⟨hcf, h⟩
            obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hcf
            have ha := h a (by simp) h1.symm
            have hb := h b (by simp) h2.symm
            have hab := adj_of_face hf (a := a) (b := b) (by simp) (by simp) h3
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · left; refine ⟨hcf, fun x hx hxc => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              exacts [absurd rfl hxc, ha, hb]
            · exact absurd hab (hna a ha b hb)
            · exact absurd hab (hna' a ha b hb)
            · right; refine ⟨hcf, fun x hx hxc => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              exacts [absurd rfl hxc, ha, hb]
          · rintro (⟨hcf, h⟩ | ⟨hcf, h⟩)
            · exact ⟨hcf, fun a ha hac => .inl (h a ha hac)⟩
            · exact ⟨hcf, fun a ha hac => .inr (h a ha hac)⟩
        · obtain ⟨a, b, g1, g2, g3, rfl⟩ := Ch2.face_form T hf h1.1
          exact Finset.disjoint_left.1 hdj (h1.2 a (by simp) g1.symm) (h2.2 a (by simp) g1.symm)
      omega
    omega
  have hy : ∀ A B : Finset (Fin n), Aᶜ = C ∪ B → Disjoint C B → (∀ a ∈ A, ∀ b ∈ B, ¬ T.Adj a b) →
      (∀ c ∈ C, T.w A c = 1) → T.facesMeet A 1 = C.card := by
    intro A B h1 h2 h3 h4
    have h0 : ∑ v ∈ B, T.w A v = 0 := Finset.sum_eq_zero fun b hb => by
      have h0 : T.k A b = 0 := T.k_zero.2 fun a ha hab => h3 a ha b hb hab.symm
      have := T.k_eq A b
      omega
    rw [y_eq', h1, Finset.sum_union h2, Finset.sum_congr rfl h4, h0]
    simp
  exact ⟨S, S', sS, sS', hdj, hU, hna, hy S S' hSc hdS'.symm hna fun c hc => (hw c hc).1,
    hy S' S hSc' hdS.symm hna' fun c hc => (hw c hc).2, fun c hc => ⟨s1 c hc, s2 c hc⟩⟩

end SphereTri

theorem rimLe : RimLe := SphereTri.rimLe
theorem rimBound : RimBound := SphereTri.rimBound
theorem holeSides : HoleSides := SphereTri.holeSides
end KeplerHand
