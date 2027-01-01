module

public import KeplerHand.Ch4A.SmallDisksFirst

/-! Section 4, "Small disks": the intermediate statements as printed. For a side `S` of a triangle,
`r = S.card`, `t = T.edgesIn S`, `m = (T.rim S).card`, `δ = T.dfc S`, `η = T.exc S`. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {S S' : Finset (Fin n)}

/-! ### "the planar bound on disconnected graphs, at most `3(q-1)-6` edges" -/

theorem edgesIn_split {A B : Finset (Fin n)} (hd : Disjoint A B) :
    T.edgesIn (A ∪ B) = T.edgesIn A + ∑ v ∈ B, T.k A v + T.edgesIn B := by
  have h := sum_k_split (T := T) hd rfl
  rw [← edges_eq, ← edges_eq, ← edges_eq] at h
  omega

theorem edgesIn_univ (T : SphereTri n) : T.edgesIn univ + 6 = 3 * n := by
  have h1 := T.two_edges univ
  have h2 := T.meet_total univ
  have h0 : ∀ j < 3, T.facesMeet univ j = 0 := by
    intro j hj
    unfold facesMeet
    rw [card_eq_zero, filter_eq_empty_iff]
    intro f hf h
    rw [inter_univ, T.card_face f hf] at h; omega
  rw [h0 0 (by omega), h0 1 (by omega), h0 2 (by omega)] at h2
  rw [h0 2 (by omega)] at h1
  omega

/-- The planar bound `t ≤ 3q - 6` for a connected set of at least three vertices. -/
theorem planar_conn : ∀ (N : ℕ) (A : Finset (Fin n)), Aᶜ.card ≤ N → T.Conn A → 3 ≤ A.card →
    T.edgesIn A + 6 ≤ 3 * A.card := by
  intro N
  induction N with
  | zero =>
    intro A h _ _
    have : A = univ := by rw [← compl_eq_empty_iff, ← card_eq_zero]; omega
    subst this
    have := T.edgesIn_univ
    rw [card_univ, Fintype.card_fin]; omega
  | succ N ih =>
    intro A h hA h3
    rcases (Aᶜ).eq_empty_or_nonempty with h0 | h0
    · exact ih A (by rw [h0]; simp) hA h3
    obtain ⟨D, hD, cD, clD⟩ := T.exists_comp Aᶜ h0
    have dAD : Disjoint A D := disjoint_right.2 fun x hx => mem_compl.1 (hD hx)
    -- every component of the outside meets `A`
    have touch : ∀ C ⊆ Aᶜ, C.Nonempty → (∀ a ∈ C, ∀ b ∈ Aᶜ, T.Adj a b → b ∈ C) →
        ∃ a ∈ C, ∃ b ∈ A, T.Adj a b := by
      intro C hC hne hcl
      have hC' : Cᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := hA.1
        exact ⟨x, mem_compl.2 fun h => mem_compl.1 (hC h) hx⟩
      obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out hne hC'
      refine ⟨a, ha, b, ?_, hab⟩
      by_contra hbA
      exact hb (hcl a ha b (mem_compl.2 hbA) hab)
    -- the complement of `D` is connected, so `D` is a side
    have hDc : Dᶜ = A ∪ (Aᶜ \ D) := by
      ext x
      have : x ∈ D → x ∉ A := fun h => mem_compl.1 (hD h)
      simp only [mem_compl, mem_union, mem_sdiff]; tauto
    have cDc : T.Conn Dᶜ := by
      rw [hDc]
      refine hA.union fun C hC hne hcl => touch C (hC.trans sdiff_subset) hne fun a ha b hb hab => ?_
      have ha' := mem_sdiff.1 (hC ha)
      exact hcl a ha b (mem_sdiff.2 ⟨hb, fun h => ha'.2 (clD b h a ha'.1 hab.symm)⟩) hab
    have sDc : T.Side Dᶜ := ⟨cDc, by rw [compl_compl]; exact cD⟩
    have hle : A.card ≤ Dᶜ.card := by rw [hDc]; exact card_le_card subset_union_left
    have e1 := sDc.edges eulerSides
    rw [← edges_eq] at e1
    have e2 := sDc.three_le_rim (by omega)
    have e3 := SphereTri.rimLe n T Dᶜ sDc (by omega)
    -- edges with an end in `D`
    have e4 := edgesIn_split (T := T) (A := Dᶜ) (B := D) disjoint_compl_left
    rw [union_comm, union_compl] at e4
    have e5 := T.edgesIn_univ
    have e6 : ∑ v ∈ D, T.k Dᶜ v = ∑ v ∈ D, T.k A v := by
      refine sum_congr rfl fun v hv => ?_
      rw [hDc, T.k_union _ _ v (disjoint_right.2 fun x hx => mem_compl.1 (mem_sdiff.1 hx).1),
        (T.k_zero (S := Aᶜ \ D)).2 fun a ha hva => (mem_sdiff.1 ha).2 (clD v hv a (mem_sdiff.1 ha).1 hva),
        add_zero]
    rw [e6] at e4
    have e7 := edgesIn_split (T := T) dAD
    have e8 := card_union_of_disjoint dAD
    have e9 : D.card + Dᶜ.card = n := by rw [card_add_card_compl, Fintype.card_fin]
    have cAD : T.Conn (A ∪ D) := by
      refine hA.union fun C hC hne hcl => touch C (hC.trans hD) hne fun a ha b hb hab =>
        hcl a ha b (clD a (hC ha) b hb hab) hab
    have e10 := card_compl_add_card A
    have e11 := card_compl_add_card (A ∪ D)
    have e12 := card_pos.2 cD.1
    have := ih (A ∪ D) (by omega) cAD (by omega)
    omega

theorem edges_small (h : S.card ≤ 2) : T.edgesIn S + 1 ≤ S.card ∨ S.card = 0 := by
  have := edges_le (T := T) S
  interval_cases S.card <;> omega

/-- The planar bound `t ≤ 3q - 6`. -/
theorem planar : ∀ (N : ℕ) (A : Finset (Fin n)), A.card ≤ N → 3 ≤ A.card →
    T.edgesIn A + 6 ≤ 3 * A.card := by
  intro N
  induction N with
  | zero => intro A h h3; omega
  | succ N ih =>
    intro A h h3
    obtain ⟨C, hC, cC, clC⟩ := T.exists_comp A (card_pos.1 (by omega))
    by_cases e : C = A
    · subst e; exact planar_conn _ C le_rfl cC h3
    have hd : Disjoint C (A \ C) := disjoint_sdiff
    have hU : C ∪ (A \ C) = A := union_sdiff_of_subset hC
    have e1 := edgesIn_split (T := T) hd
    have e2 := card_union_of_disjoint hd
    rw [hU] at e1 e2
    have e0 : ∑ v ∈ A \ C, T.k C v = 0 := sum_eq_zero fun v hv => T.k_zero.2 fun a ha hva =>
      (mem_sdiff.1 hv).2 (clC a ha v (mem_sdiff.1 hv).1 hva.symm)
    have p1 := card_pos.2 cC.1
    have p2 : 0 < (A \ C).card := card_pos.2 (sdiff_nonempty.2 fun h => e (hC.antisymm h))
    have b1 : 3 ≤ C.card → T.edgesIn C + 6 ≤ 3 * C.card := ih C (by omega)
    have b2 : 3 ≤ (A \ C).card → T.edgesIn (A \ C) + 6 ≤ 3 * (A \ C).card := ih _ (by omega)
    have s1 := edges_small (T := T) (S := C)
    have s2 := edges_small (T := T) (S := A \ C)
    omega

/-- "the planar bound on disconnected graphs, at most `3(q-1)-6` edges" -/
theorem planar_disconnected (h4 : 4 ≤ S.card) (hS : ¬ T.Conn S) :
    T.edgesIn S ≤ 3 * (S.card - 1) - 6 := by
  obtain ⟨C, hC, cC, clC⟩ := T.exists_comp S (card_pos.1 (by omega))
  have e : C ≠ S := by rintro rfl; exact hS cC
  have hd : Disjoint C (S \ C) := disjoint_sdiff
  have hU : C ∪ (S \ C) = S := union_sdiff_of_subset hC
  have e1 := edgesIn_split (T := T) hd
  have e2 := card_union_of_disjoint hd
  rw [hU] at e1 e2
  have e0 : ∑ v ∈ S \ C, T.k C v = 0 := sum_eq_zero fun v hv => T.k_zero.2 fun a ha hva =>
    (mem_sdiff.1 hv).2 (clC a ha v (mem_sdiff.1 hv).1 hva.symm)
  have p1 := card_pos.2 cC.1
  have p2 : 0 < (S \ C).card := card_pos.2 (sdiff_nonempty.2 fun h => e (hC.antisymm h))
  have b1 : 3 ≤ C.card → T.edgesIn C + 6 ≤ 3 * C.card := planar _ C le_rfl
  have b2 : 3 ≤ (S \ C).card → T.edgesIn (S \ C) + 6 ≤ 3 * (S \ C).card := planar _ _ le_rfl
  have s1 := edges_small (T := T) (S := C)
  have s2 := edges_small (T := T) (S := S \ C)
  omega

/-- "All uses with `q = 6, 7, 8` have `t ≥ 10, 14, 16`, respectively, so connectivity follows." -/
theorem connected_of_edges (h : (S.card = 6 ∧ 10 ≤ T.edgesIn S) ∨ (S.card = 7 ∧ 14 ≤ T.edgesIn S) ∨
    (S.card = 8 ∧ 16 ≤ T.edgesIn S)) : T.Conn S := by
  by_contra hS
  have := planar_disconnected (T := T) (S := S) (by omega) hS
  omega

/-! ### The separating triangle -/

/-- "`δ + δ' ≤ H - 1` and `η + η' ≥ H - 4`", for the two sides of a triangle `C`, when the corners have
total excess at most four ("use at most one degree seven when `H = 5`"). -/
theorem two_sides {T : SphereTri 13} {S S' C : Finset (Fin 13)} (hd : Disjoint S S')
    (hU : S ∪ S' = Cᶜ) (hC : T.exc C ≤ 4) :
    T.dfc S + T.dfc S' ≤ T.excess - 1 ∧ T.excess - 4 ≤ T.exc S + T.exc S' := by
  have h1 := T.excess_add
  have h2 : T.dfc S + T.dfc S' ≤ T.dfc univ := by
    have : T.dfc S + T.dfc S' = T.dfc (S ∪ S') := (sum_union hd).symm
    rw [this]; exact dfc_mono (subset_univ _)
  have h3 : T.dfc univ = ∑ v, (5 - T.deg v) := rfl
  have h4 : T.exc S + T.exc S' = T.exc Cᶜ := by rw [← hU]; exact (sum_union hd).symm
  have h5 : T.exc C + T.exc Cᶜ = T.excess := sum_add_sum_compl _ _
  omega

/-- "for the latter inequality use at most one degree seven when `H = 5`" -/
theorem corners_excess (h7 : ∀ v, T.deg v ≤ 7) (h77 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T.exc {a, b, c} ≤ 4 := by
  unfold exc
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
  have := h7 a; have := h7 b; have := h7 c
  have : ¬ (T.deg a = 7 ∧ T.deg b = 7) := fun h => hab (h77 a b h.1 h.2)
  have : ¬ (T.deg a = 7 ∧ T.deg c = 7) := fun h => hac (h77 a c h.1 h.2)
  have : ¬ (T.deg b = 7 ∧ T.deg c = 7) := fun h => hbc (h77 b c h.1 h.2)
  omega

theorem Side.f7_tri (h : T.Side S) (h5 : 5 ≤ S.card) (hc : S.card ≤ T.edgesIn S) :
    3 ≤ (T.rim S).card ∧ T.edgesIn S + (T.rim S).card + 3 ≤ 3 * S.card ∧
      5 * (S.card - (T.rim S).card) + (T.rim S).card ≤
        T.edgesIn S + (S.card - (T.rim S).card).choose 2 + T.dfc S ∧ (T.rim S).card ≤ S.card :=
  ⟨h.three_le_rim (by omega), (h.f7 hc).1, (h.f7 hc).2, card_le_card (rim_sub S)⟩

/-- First bullet: "On the other side `t' ≥ 16` on eight vertices, so `m ≤ 5`. (F7) excludes `m = 4, 5`. At
`m = 3` equality would require a complete graph on the five remaining vertices", impossible. -/
theorem bullet_two (h : T.Side S') (hy : T.facesMeet S' 1 = 3) (hc : S'.card = 8) (hd : T.dfc S' = 0) :
    16 ≤ T.edgesIn S' ∧ (T.rim S').card ≤ 5 ∧ (T.rim S').card ≠ 4 ∧ (T.rim S').card ≠ 5 ∧
      ((T.rim S').card = 3 → T.edgesIn S' = 18 ∧ (S' \ T.rim S').card = 5 ∧
        T.edgesIn (S' \ T.rim S') = 10) ∧ False := by
  obtain ⟨a1, a2⟩ := h.data hy
  obtain ⟨b1, b2, b3, b4⟩ := h.f7_tri (by omega) (by omega)
  have c1 : (S' \ T.rim S').card + (T.rim S').card = S'.card :=
    card_sdiff_add_card_eq_card (rim_sub S')
  have key : (T.rim S').card = 3 → T.edgesIn S' = 18 ∧ (S' \ T.rim S').card = 5 ∧
        T.edgesIn (S' \ T.rim S') = 10 := by
    intro hm
    have c2 := h.seven (card_pos.1 (by omega))
    have c3 := T.five_le (S' \ T.rim S')
    have c4 := dfc_mono (T := T) (sdiff_subset (s := S') (t := T.rim S'))
    have c5 := edges_le (T := T) (S' \ T.rim S')
    rw [show (S' \ T.rim S').card = 5 by omega] at c3 c5
    omega
  have n4 : (T.rim S').card ≠ 4 := by
    intro e; rw [e, hc] at b3; norm_num [Nat.choose] at b3; omega
  have n5 : (T.rim S').card ≠ 5 := by
    intro e; rw [e, hc] at b3; norm_num [Nat.choose] at b3; omega
  have m3 : (T.rim S').card = 3 := by omega
  refine ⟨by omega, by omega, n4, n5, key, ?_⟩
  obtain ⟨-, k5, k10⟩ := key m3
  have := h.not_complete k5
  omega

/-- Second bullet: "Three vertices require deficit at least three and none can be high." -/
theorem bullet_three (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 3) :
    3 ≤ T.dfc S ∧ (T.dfc S ≤ 3 → T.exc S = 0) := by
  obtain ⟨a1, a2⟩ := h.data hy
  have := edges_le (T := T) S
  rw [hc] at this; omega

/-- "Then `t' ≥ 14` and `δ' ≤ 1` on seven vertices. (F7) fails at `m = 3, 4`, the only possibilities." -/
theorem bullet_three' (h : T.Side S') (hc : S'.card = 7)
    (hd : T.dfc S' ≤ 1) (ht : 14 ≤ T.edgesIn S') :
    ((T.rim S').card = 3 ∨ (T.rim S').card = 4) ∧ (T.rim S').card ≠ 3 ∧ (T.rim S').card ≠ 4 := by
  obtain ⟨b1, b2, b3, b4⟩ := h.f7_tri (by omega) (by omega)
  refine ⟨by omega, ?_, ?_⟩ <;> intro e <;> rw [e, hc] at b3 <;> norm_num [Nat.choose] at b3 <;> omega

/-- `t' ≥ 14` there: `t' = 14 - δ' + η'`, with `δ' ≤ H - 4 ≤ η'`. -/
theorem bullet_three_t (h : T.Side S') (hy : T.facesMeet S' 1 = 3) (hc : S'.card = 7)
    (hd : T.dfc S' ≤ T.exc S') : 14 ≤ T.edgesIn S' := by
  have := h.data hy; omega

/-- Third bullet: "Four vertices require `δ ≥ 2 + η`. Then `t' ≥ 11` and `δ' ≤ 2` on six vertices." -/
theorem bullet_four {H : ℕ} (hH : H = 4 ∨ H = 5) (h : T.Side S) (h' : T.Side S')
    (hy : T.facesMeet S 1 = 3) (hy' : T.facesMeet S' 1 = 3) (hc : S.card = 4) (hc' : S'.card = 6)
    (hδ : T.dfc S + T.dfc S' ≤ H - 1) (hη : H - 4 ≤ T.exc S + T.exc S') :
    2 + T.exc S ≤ T.dfc S ∧ 11 ≤ T.edgesIn S' ∧ T.dfc S' ≤ 2 := by
  obtain ⟨a1, a2⟩ := h.data hy
  have := edges_le (T := T) S
  rw [hc] at this
  have := h'.data hy'
  omega

/-- "(F7) excludes `m = 3` and requires `δ' = 2` at `m = 4`. This forces `H = 5`, `δ = 2`, `η = 0`." -/
theorem bullet_four' {H : ℕ} (hH : H = 4 ∨ H = 5) (h : T.Side S) (h' : T.Side S')
    (hy : T.facesMeet S 1 = 3) (hy' : T.facesMeet S' 1 = 3) (hc : S.card = 4) (hc' : S'.card = 6)
    (hδ : T.dfc S + T.dfc S' ≤ H - 1) (hη : H - 4 ≤ T.exc S + T.exc S') :
    (T.rim S').card = 4 ∧ T.dfc S' = 2 ∧ H = 5 ∧ T.dfc S = 2 ∧ T.exc S = 0 := by
  obtain ⟨a1, a2, a3⟩ := bullet_four hH h h' hy hy' hc hc' hδ hη
  obtain ⟨b1, b2, b3, b4⟩ := h'.f7_tri (by omega) (by omega)
  have n3 : (T.rim S').card ≠ 3 := by
    intro e; rw [e, hc'] at b3; norm_num [Nat.choose] at b3; omega
  have m4 : (T.rim S').card = 4 := by omega
  rw [m4, hc'] at b3; norm_num [Nat.choose] at b3
  omega

/-- "The first four form a complete graph, leaving a central vertex of degree three." -/
theorem bullet_four_center (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 4)
    (hd : T.dfc S = 2) (he : T.exc S = 0) :
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → T.Adj a b) ∧ ∃ v ∈ S, T.deg v = 3 := by
  obtain ⟨a1, a2⟩ := h.data hy
  have a4 : 2 * T.edgesIn S = ∑ v ∈ S, T.k S v := edges_eq (T := T) S
  have m2 := SphereTri.rimLe n T S h (by omega)
  have full : ∀ v ∈ S, T.k S v = 3 := by
    intro v hv
    have b1 := k_le_pred (T := T) hv
    have b2 := add_sum_erase S (fun v => T.k S v) hv
    have b3 := sum_le_card_nsmul (S.erase v) (fun v => T.k S v) 3 fun w hw => by
      have := k_le_pred (T := T) (mem_of_mem_erase hw); omega
    rw [card_erase_of_mem hv, smul_eq_mul, hc] at b3
    omega
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · classical
    have h1 : (S.filter (T.Adj a)).card = 3 := by rw [← full a ha]; exact (T.k_eq_card S a).symm
    have h2 : S.filter (T.Adj a) ⊆ S.erase a := fun x hx => by
      rw [mem_filter] at hx; exact mem_erase.2 ⟨hx.2.1.symm, hx.1⟩
    have h3 := eq_of_subset_of_card_le h2 (by rw [card_erase_of_mem ha]; omega)
    have : b ∈ S.erase a := mem_erase.2 ⟨hab.symm, hb⟩
    rw [← h3, mem_filter] at this; exact this.2
  · obtain ⟨v, hv⟩ : (S \ T.rim S).Nonempty := by
      rw [← card_pos]
      have : (S \ T.rim S).card + (T.rim S).card = S.card :=
        card_sdiff_add_card_eq_card (rim_sub S)
      omega
    have hvS := (mem_sdiff.1 hv).1
    have h1 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva => (mem_compl.1 ha) (inner_nbr hv hva)
    have h2 := T.k_compl S v
    exact ⟨v, hvS, by rw [← h2, h1, full v hvS]⟩

/-- Fourth bullet: "With five vertices the internal graph has at most nine edges." -/
theorem bullet_five_le (h : T.Side S) (hc : S.card = 5) : T.edgesIn S ≤ 9 := by
  by_cases h5 : S.card ≤ T.edgesIn S
  · obtain ⟨b1, b2, -⟩ := h.f7_tri (by omega) h5; omega
  · omega

/-- "At nine it is `K₅` minus an edge, with exterior boundary a triangle. Of the two nonadjacent
vertices of internal degree three at least one is off this triangle. The other vertex off it has
degree at most four. These two vertices have no neighbors on the disk boundary, so the deficit is at least
three." -/
theorem bullet_five_nine (h : T.Side S) (hc : S.card = 5) (ht : T.edgesIn S = 9) :
    (T.rim S).card = 3 ∧ (∀ a ∈ T.rim S, ∀ b ∈ T.rim S, a ≠ b → T.Adj a b) ∧
    (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ T.Adj u v ∧ T.k S u = 3 ∧ T.k S v = 3 ∧
      (∀ w ∈ S, w ≠ u → w ≠ v → T.k S w = 4) ∧ (u ∉ T.rim S ∨ v ∉ T.rim S)) ∧
    (S \ T.rim S).card = 2 ∧ (∀ v ∈ S \ T.rim S, T.deg v = T.k S v ∧ T.deg v ≤ 4) ∧
    3 ≤ T.dfc S := by
  classical
  obtain ⟨b1, b2, -⟩ := h.f7_tri (by omega) (by omega)
  have m3 : (T.rim S).card = 3 := by omega
  have c1 : (S \ T.rim S).card + (T.rim S).card = S.card :=
    card_sdiff_add_card_eq_card (rim_sub S)
  have o2 : (S \ T.rim S).card = 2 := by omega
  -- the rim is a triangle
  have r1 := h.rim_cycle (card_pos.1 (by omega))
  have rimfull : ∀ v ∈ T.rim S, T.k (T.rim S) v = 2 := by
    intro v hv
    have a1 := k_le_pred (T := T) hv
    have a2 := add_sum_erase (T.rim S) (fun v => T.k (T.rim S) v) hv
    have a3 := sum_le_card_nsmul ((T.rim S).erase v) (fun v => T.k (T.rim S) v) 2 fun w hw => by
      have := k_le_pred (T := T) (mem_of_mem_erase hw); omega
    rw [card_erase_of_mem hv, smul_eq_mul, m3] at a3
    omega
  have rimadj : ∀ a ∈ T.rim S, ∀ b ∈ T.rim S, a ≠ b → T.Adj a b := by
    intro a ha b hb hab
    have h1 : ((T.rim S).filter (T.Adj a)).card = 2 := by
      rw [← rimfull a ha]; exact (T.k_eq_card (T.rim S) a).symm
    have h2 : (T.rim S).filter (T.Adj a) ⊆ (T.rim S).erase a := fun x hx => by
      rw [mem_filter] at hx; exact mem_erase.2 ⟨hx.2.1.symm, hx.1⟩
    have h3 := eq_of_subset_of_card_le h2 (by rw [card_erase_of_mem ha]; omega)
    have : b ∈ (T.rim S).erase a := mem_erase.2 ⟨hab.symm, hb⟩
    rw [← h3, mem_filter] at this; exact this.2
  have s18 := edges_eq (T := T) S
  have le4 : ∀ v ∈ S, T.k S v ≤ 4 := fun v hv => by have := k_le_pred (T := T) hv; omega
  -- a missing edge
  obtain ⟨u, hu, v, hv, huv, nuv⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ T.Adj u v := by
    by_contra hcon
    push Not at hcon
    have : S.card • 4 ≤ ∑ v ∈ S, T.k S v := card_nsmul_le_sum _ _ _ fun v hv => by
      have : (S.erase v).card = 4 := by rw [card_erase_of_mem hv, hc]
      rw [k_eq_card, ← this]
      exact card_le_card fun x hx => mem_filter.2 ⟨mem_of_mem_erase hx,
        hcon v hv x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm⟩
    rw [smul_eq_mul] at this; omega
  have miss : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ T.Adj x y → T.k S x ≤ 3 := by
    intro x hx y hy hxy nxy
    have : ((S.erase x).erase y).card = 3 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hc]
    rw [k_eq_card, ← this]
    refine card_le_card fun z hz => ?_
    rw [mem_filter] at hz
    exact mem_erase.2 ⟨by rintro rfl; exact nxy hz.2, mem_erase.2 ⟨hz.2.1.symm, hz.1⟩⟩
  have ku := miss u hu v hv huv nuv
  have kv := miss v hv u hu huv.symm fun h => nuv h.symm
  have hvu : v ∈ S.erase u := mem_erase.2 ⟨huv.symm, hv⟩
  have d1 := add_sum_erase S (fun v => T.k S v) hu
  have d2 := add_sum_erase (S.erase u) (fun v => T.k S v) hvu
  have d3 : ((S.erase u).erase v).card = 3 := by
    rw [card_erase_of_mem hvu, card_erase_of_mem hu, hc]
  have d4 := sum_le_card_nsmul ((S.erase u).erase v) (fun v => T.k S v) 4 fun w hw =>
    le4 w (mem_of_mem_erase (mem_of_mem_erase hw))
  rw [d3, smul_eq_mul] at d4
  have rest : ∀ w ∈ S, w ≠ u → w ≠ v → T.k S w = 4 := by
    intro w hw h1 h2
    have hw' : w ∈ (S.erase u).erase v := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hw⟩⟩
    have e1 := add_sum_erase _ (fun v => T.k S v) hw'
    have e2 := sum_le_card_nsmul (((S.erase u).erase v).erase w) (fun v => T.k S v) 4 fun x hx =>
      le4 x (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx)))
    rw [card_erase_of_mem hw', d3, smul_eq_mul] at e2
    have := le4 w hw; omega
  have hoff : u ∉ T.rim S ∨ v ∉ T.rim S := by
    by_contra hcon
    push Not at hcon
    exact nuv (rimadj u hcon.1 v hcon.2 huv)
  have off : ∀ v ∈ S \ T.rim S, T.deg v = T.k S v ∧ T.deg v ≤ 4 := by
    intro v hv
    have h1 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva => (mem_compl.1 ha) (inner_nbr hv hva)
    have h2 := T.k_compl S v
    have := le4 v (mem_sdiff.1 hv).1
    omega
  refine ⟨m3, rimadj, ⟨u, hu, v, hv, huv, nuv, by omega, by omega, rest, hoff⟩, o2, off, ?_⟩
  obtain ⟨x, hx, hx3⟩ : ∃ x ∈ S \ T.rim S, T.deg x = 3 := by
    rcases hoff with h1 | h1
    · have h2 := mem_sdiff.2 ⟨hu, h1⟩
      exact ⟨u, h2, by rw [(off u h2).1]; omega⟩
    · have h2 := mem_sdiff.2 ⟨hv, h1⟩
      exact ⟨v, h2, by rw [(off v h2).1]; omega⟩
  have g1 := dfc_mono (T := T) (sdiff_subset (s := S) (t := T.rim S))
  have g2 : T.dfc (S \ T.rim S) = (5 - T.deg x) + ∑ y ∈ (S \ T.rim S).erase x, (5 - T.deg y) :=
    (add_sum_erase _ (fun y => 5 - T.deg y) hx).symm
  have g3 := card_nsmul_le_sum ((S \ T.rim S).erase x) (fun y => 5 - T.deg y) 1 fun y hy => by
    have := (off y (mem_of_mem_erase hy)).2; omega
  rw [card_erase_of_mem hx, o2, smul_eq_mul] at g3
  omega

/-- "With at most eight edges, (A1) requires deficit at least `2 + η`." -/
theorem bullet_five_eight (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 5)
    (ht : T.edgesIn S ≤ 8) : 2 + T.exc S ≤ T.dfc S := by
  have := h.data hy; omega

/-- "Thus both sides need at least two, forcing `H = 5` and both deficits equal to two. But then one
side has positive excess, impossible." -/
theorem bullet_five {H : ℕ} (hH : H = 4 ∨ H = 5) (h : T.Side S) (h' : T.Side S')
    (hy : T.facesMeet S 1 = 3) (hy' : T.facesMeet S' 1 = 3) (hc : S.card = 5) (hc' : S'.card = 5)
    (hδ : T.dfc S + T.dfc S' ≤ H - 1) (hη : H - 4 ≤ T.exc S + T.exc S') :
    2 ≤ T.dfc S ∧ 2 ≤ T.dfc S' ∧ H = 5 ∧ T.dfc S = 2 ∧ T.dfc S' = 2 ∧
      0 < T.exc S + T.exc S' ∧ False := by
  have key : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 → A.card = 5 →
      3 ≤ T.dfc A ∨ 2 + T.exc A ≤ T.dfc A := by
    intro A hA yA cA
    have := bullet_five_le hA cA
    by_cases h8 : T.edgesIn A ≤ 8
    · exact .inr (bullet_five_eight hA yA cA h8)
    · exact .inl (bullet_five_nine hA cA (by omega)).2.2.2.2.2
  have := key S h hy hc
  have := key S' h' hy' hc'
  omega

end SphereTri
end KeplerHand
