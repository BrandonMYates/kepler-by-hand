module

public import KeplerHand.Graph.PrintedDisk

/-! Section 2.9, "Disks", the counts for the internal graph of a disk, each as printed.
`S` is the set of internal vertices, `r = S.card`, `t = T.edgesIn S`, `l = T.facesMeet S 2` the
length of the exterior walk, `m = (T.rim S).card` the number of distinct vertices on it,
`δ = T.lowSum S`, `η = T.highSum S`; for a chordless cycle `b = T.facesMeet S 1` (`inner_side`). -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {S A B : Finset (Fin n)} {u v : Fin n}

theorem two_t (T : SphereTri n) (S : Finset (Fin n)) : 2 * T.edgesIn S = ∑ v ∈ S, T.k S v := by
  rw [two_edges, sum_k]

/-- (A1) without chords, for a side `S` -/
theorem Side.A1 (h : T.Side S) :
    T.edgesIn S + T.facesMeet S 1 + T.lowSum S = 2 * S.card + 3 + T.highSum S := by
  have := h.count eulerSides
  have := h.edges eulerSides
  have := two_t T S
  have := deg_low_high T S
  omega

/-- `t = 3r - 3 - l`, all bounded faces of the internal graph being triangles -/
theorem Side.t_eq (h : T.Side S) : T.edgesIn S + 3 + T.facesMeet S 2 = 3 * S.card := by
  have := h.edges eulerSides
  have := two_t T S
  omega

private theorem mixed_at (hu : u ∈ T.rim S) (hk : 0 < T.k S u) :
    2 ≤ T.cnt S 2 u ∧ T.cnt S 2 u = 2 * T.w S u := by
  obtain ⟨huS, w, hw, huw⟩ := mem_rim.1 hu
  have h1 := T.cnt_two S u huS
  have h2 := T.one_le_w S u hk (k_lt_of_out huw hw)
  omega

/-- a face with two corners in `S` has both of them on the exterior walk -/
private theorem mixed_corner (huS : u ∈ S) {f : Finset (Fin n)} (hf : f ∈ T.faces) (huf : u ∈ f)
    (h2 : (f ∩ S).card = 2) : ∃ a ∈ T.rim S, a ∈ f ∧ T.Adj u a ∧ ∃ c ∈ f, c ∉ S := by
  classical
  obtain ⟨a, c, h1, h3, h4, rfl⟩ := Ch2.face_form T hf huf
  rw [inter_triple S h1 h3 h4] at h2
  by_cases ha : a ∈ S <;> by_cases hc : c ∈ S <;> simp [huS, ha, hc] at h2
  · exact ⟨a, mem_rim.2 ⟨ha, c, hc, h4, _, hf, by simp, by simp⟩, by simp,
      ⟨h1, _, hf, by simp, by simp⟩, c, by simp, hc⟩
  · exact ⟨c, mem_rim.2 ⟨hc, a, ha, h4.symm, _, hf, by simp, by simp⟩, by simp,
      ⟨h3, _, hf, by simp, by simp⟩, a, by simp, ha⟩

/-- the exterior walk has at least three distinct vertices when `r ≥ 3` -/
theorem Side.rim_ge_three (h : T.Side S) (h3 : 3 ≤ S.card) : 3 ≤ (T.rim S).card := by
  classical
  by_contra hlt
  have hkp : ∀ v ∈ S, 0 < T.k S v := fun v hv => h.1.k_pos (by omega) hv
  obtain ⟨u, hu, c, hc, huc⟩ := T.exists_out h.1.1 h.2.1
  have huR : u ∈ T.rim S := mem_rim.2 ⟨hu, c, hc, huc⟩
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by have := (mixed_at huR (hkp u hu)).1; unfold cnt at this; omega :
    0 < (T.faces.filter fun f => u ∈ f ∧ (f ∩ S).card = 2).card)
  obtain ⟨hf, huf, hf2⟩ := Finset.mem_filter.1 hf
  obtain ⟨a, haR, -, hua, -⟩ := mixed_corner hu hf huf hf2
  have hrim : T.rim S = {u, a} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hua.1]; omega
  have key : ∀ x y, T.rim S = {x, y} → T.Adj x y → T.k S x = 1 := by
    intro x y hr hxy
    have hxR : x ∈ T.rim S := by rw [hr]; simp
    have hyR : y ∈ T.rim S := by rw [hr]; simp
    have hxS := rim_sub S hxR
    have hyS := rim_sub S hyR
    have hsub : (T.faces.filter fun f => x ∈ f ∧ (f ∩ S).card = 2) ⊆
        T.faces.filter fun f => x ∈ f ∧ y ∈ f := by
      intro f hf
      obtain ⟨hf, hxf, hf2⟩ := Finset.mem_filter.1 hf
      obtain ⟨z, hz, hzf, hxz, -⟩ := mixed_corner hxS hf hxf hf2
      rw [hr] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact absurd rfl hxz.1
      · exact Finset.mem_filter.2 ⟨hf, hxf, hzf⟩
    have h1 := mixed_at hxR (hkp x hxS)
    have h2 := Finset.card_le_card hsub
    rw [two_at hxy] at h2
    unfold cnt at h1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [two_at hxy]; exact h1.1)
    refine k_of_s_zero (by omega) hxy hyS ?_
    rw [s, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro f hf ⟨hxf, hyf, hall⟩
    have : f ∈ T.faces.filter fun f => x ∈ f ∧ (f ∩ S).card = 2 := by
      rw [heq]; exact Finset.mem_filter.2 ⟨hf, hxf, hyf⟩
    have h4 := (Finset.mem_filter.1 this).2.2
    rw [Finset.inter_eq_left.2 fun z hz => by
      by_cases e : z = x
      · exact e ▸ hxS
      · exact hall z hz e, T.card_face f hf] at h4
    omega
  have k1 := key u a hrim hua
  have k2 := key a u (by rw [hrim, Finset.pair_comm]) hua.symm
  have haS := rim_sub S haR
  have only : ∀ x y, T.k S x = 1 → y ∈ S → T.Adj x y → ∀ z ∈ S, T.Adj x z → z = y := by
    intro x y hx hy hxy z hz hxz
    rw [k_eq_card] at hx
    exact Finset.card_le_one.1 hx.le z (Finset.mem_filter.2 ⟨hz, hxz⟩) y (Finset.mem_filter.2 ⟨hy, hxy⟩)
  have := h.1.2 {u, a} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) ⟨u, by simp⟩ (by
    intro x hx z hz hxz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact .inr (only x a k1 haS hua z hz hxz)
    · exact .inl (only x u k2 hu hua.symm z hz hxz))
  rw [← this, Finset.card_pair hua.1] at h3
  omega

/-- the exterior walk has length at least three when `r ≥ 3` -/
theorem Side.three_le_l (h : T.Side S) (h3 : 3 ≤ S.card) : 3 ≤ T.facesMeet S 2 :=
  (h.rim_ge_three h3).trans (KeplerHand.rimLe n T S h (by omega))

theorem edgesIn_le (T : SphereTri n) (S : Finset (Fin n)) : 2 * T.edgesIn S ≤ S.card * (S.card - 1) := by
  rw [two_t, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun v hv => T.k_le_pred hv

/-- a component of `S` also has a connected complement -/
private theorem comp_side (hc : T.Conn Sᶜ) {C : Finset (Fin n)} (hCS : C ⊆ S) (hC : T.Conn C)
    (hcl : ∀ a ∈ C, ∀ b ∈ S, T.Adj a b → b ∈ C) : T.Side C ∧ T.Conn (S \ C)ᶜ := by
  classical
  have out : ∀ D ⊆ S, D.Nonempty → (∀ a ∈ D, ∀ b ∈ S, T.Adj a b → b ∈ D) →
      ∃ a ∈ D, ∃ b ∈ Sᶜ, T.Adj a b := by
    intro D hD h0 hcl
    obtain ⟨y, hy⟩ := hc.1
    obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out h0
      ⟨y, Finset.mem_compl.2 fun h => Finset.mem_compl.1 hy (hD h)⟩
    exact ⟨a, ha, b, Finset.mem_compl.2 fun h => hb (hcl a ha b h hab), hab⟩
  refine ⟨⟨hC, ?_⟩, ?_⟩
  · have : Cᶜ = Sᶜ ∪ (S \ C) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      have := @hCS x; tauto
    rw [this]
    refine hc.union fun D hD h0 hDcl => out D (hD.trans Finset.sdiff_subset) h0 fun a ha b hb hab => ?_
    refine hDcl a ha b (Finset.mem_sdiff.2 ⟨hb, fun hbC => ?_⟩) hab
    exact (Finset.mem_sdiff.1 (hD ha)).2 (hcl b hbC a (Finset.mem_sdiff.1 (hD ha)).1 hab.symm)
  · have : (S \ C)ᶜ = Sᶜ ∪ C := by
      ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [this]
    refine hc.union fun D hD h0 hDcl => ?_
    have hDC := hC.2 D hD h0 hDcl
    exact out D (hD.trans hCS) h0 (hDC ▸ hcl)

private theorem edges_split (hCS : A ⊆ S) (hcl : ∀ a ∈ A, ∀ b ∈ S, T.Adj a b → b ∈ A) :
    T.edgesIn S = T.edgesIn A + T.edgesIn (S \ A) := by
  classical
  have h1 := two_t T S
  have h2 := two_t T A
  have h3 := two_t T (S \ A)
  have h4 := T.sum_k_split (S := S) (A := A) (B := S \ A) Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset hCS)
  have h5 : ∑ v ∈ S \ A, T.k A v = 0 := Finset.sum_eq_zero fun v hv => T.k_zero.2 fun a ha hva =>
    (Finset.mem_sdiff.1 hv).2 (hcl a ha v (Finset.mem_sdiff.1 hv).1 hva.symm)
  omega

/-- `t ≤ 3r - 6` for `r ≥ 3`, also when the internal graph is not connected; in that case even
`t ≤ 3r - 9` for `r ≥ 4`, so at most twelve edges on seven vertices and fifteen on eight -/
theorem t_le (hc : T.Conn Sᶜ) : (3 ≤ S.card → T.edgesIn S + 6 ≤ 3 * S.card) ∧
    (4 ≤ S.card → ¬ T.Conn S → T.edgesIn S + 9 ≤ 3 * S.card) := by
  classical
  induction hr : S.card using Nat.strong_induction_on generalizing S with
  | _ r ih =>
    subst hr
    by_cases hS : T.Conn S
    · refine ⟨fun h3 => ?_, fun _ h => absurd hS h⟩
      have h := Side.t_eq ⟨hS, hc⟩
      have := Side.three_le_l ⟨hS, hc⟩ h3
      omega
    · rcases S.eq_empty_or_nonempty with rfl | h0
      · simp
      obtain ⟨C, hCS, hC, hcl⟩ := T.exists_comp S h0
      obtain ⟨h1, h2⟩ := comp_side hc hCS hC hcl
      have hne : C ≠ S := fun e => hS (e ▸ hC)
      have hcard := Finset.card_sdiff_add_card_eq_card hCS
      have hCp := Finset.card_pos.2 hC.1
      have hlt : C.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hCS, hne⟩)
      have e := edges_split hCS hcl
      have i1 := (ih C.card hlt h1.2 rfl).1
      have i2 := (ih (S \ C).card (by omega) h2 rfl).1
      have b1 := edgesIn_le T C
      have b2 := edgesIn_le T (S \ C)
      have small : ∀ X : Finset (Fin n), 2 * T.edgesIn X ≤ X.card * (X.card - 1) →
          (X.card = 1 → T.edgesIn X = 0) ∧ (X.card = 2 → T.edgesIn X ≤ 1) := fun X hX =>
        ⟨fun h => by rw [h] at hX; omega, fun h => by rw [h] at hX; omega⟩
      have s1 := small C b1
      have s2 := small _ b2
      constructor
      · intro h3; omega
      · intro h4 _; omega

/-- a disconnected graph on seven, eight vertices has at most twelve, fifteen edges -/
theorem disconnected_le (hc : T.Conn Sᶜ) (hS : ¬ T.Conn S) :
    (S.card = 7 → T.edgesIn S ≤ 12) ∧ (S.card = 8 → T.edgesIn S ≤ 15) := by
  have := (t_le hc).2
  exact ⟨fun h => by have := this (by omega) hS; omega, fun h => by have := this (by omega) hS; omega⟩

/-- equality `t = 3r - 6` requires the exterior face to be a triangle too -/
theorem Side.equality (h : T.Side S) (h3 : 3 ≤ S.card) (ht : T.edgesIn S + 6 = 3 * S.card) :
    T.facesMeet S 2 = 3 ∧ (T.rim S).card = 3 := by
  have h1 := h.t_eq
  have h2 := h.rim_ge_three h3
  have h4 := KeplerHand.rimLe n T S h (by omega)
  omega

/-- For `r ≥ 4` equality produces a separating triangle. -/
theorem Side.separating (h : T.Side S) (h4 : 4 ≤ S.card) (ht : T.edgesIn S + 6 = 3 * S.card) :
    ∃ a b c, T.Adj a b ∧ T.Adj b c ∧ T.Adj a c ∧ ({a, b, c} : Finset (Fin n)) ∉ T.faces := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := (h.equality (by omega) ht).2
  have h2 := Finset.card_sdiff_add_card_eq_card (rim_sub (T := T) S)
  have := four_le_rim hcon h.2.1 (Finset.card_pos.1 (by omega))
  omega

/-- so `t ≤ 3r - 7` where there is no separating triangle -/
theorem Side.t_le_seven (h : T.Side S) (h4 : 4 ≤ S.card)
    (ht : ∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces) :
    T.edgesIn S + 7 ≤ 3 * S.card := by
  have h1 := (t_le h.2).1 (by omega)
  by_contra hlt
  obtain ⟨a, b, c, h2, h3, h5, h6⟩ := h.separating h4 (by omega)
  exact h6 (ht a b c h2 h3 h5)

/-- a vertex off the exterior walk already has its full degree in the internal graph -/
theorem off_rim (hv : v ∈ S \ T.rim S) : T.k S v = T.deg v ∧ T.deg v + 1 ≤ S.card := by
  obtain ⟨hv, hr⟩ := Finset.mem_sdiff.1 hv
  have h0 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva =>
    hr (mem_rim.2 ⟨hv, a, Finset.mem_compl.1 ha, hva⟩)
  have h1 := T.k_compl S v
  have h2 := T.k_le_pred hv
  have := Finset.card_pos.2 ⟨v, hv⟩
  omega

/-! ### No separating triangle -/

/-- A side of a triangle: `r = 1, 2, 3` are excluded by the degrees and (A1), `r ≥ 6 - δ` for
`r ≥ 4`, and the equality cases `r = 4, 5, 6` are excluded by the vertices off the exterior face.
The conclusion is `r ≥ 7 - δ`. -/
theorem Side.triangle (h : T.Side S) (hb : T.facesMeet S 1 = 3) (h4 : ∀ v ∈ S, 4 ≤ T.deg v)
    (hδ : T.lowSum S ≤ 2) :
    (S.card = 3 → 4 ≤ T.edgesIn S) ∧ (4 ≤ S.card → 6 + T.highSum S ≤ S.card + T.lowSum S) ∧
    7 ≤ S.card + T.lowSum S := by
  classical
  have hA := h.A1
  have hle := edgesIn_le T S
  have h0 := Finset.card_pos.2 h.1.1
  have h6 := (t_le h.2).1
  have a3 : S.card = 3 → 4 ≤ T.edgesIn S := fun e => by omega
  have a4 : 4 ≤ S.card → 6 + T.highSum S ≤ S.card + T.lowSum S := fun e => by
    have := h6 (by omega); omega
  refine ⟨a3, a4, ?_⟩
  by_contra hlt
  have hr : 4 ≤ S.card := by
    by_contra hr
    obtain e | e | e : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 e
      have := h4 v (by simp)
      have : T.lowSum {v} = 5 - T.deg v := by simp [lowSum]
      rw [e] at hle; omega
    · rw [e] at hle; omega
    · rw [e] at hle; omega
  have h7 := a4 hr
  have heq : T.edgesIn S + 6 = 3 * S.card := by have := h6 (by omega); omega
  have hrim := (h.equality (by omega) heq).2
  have hO := Finset.card_sdiff_add_card_eq_card (rim_sub (T := T) S)
  obtain e | e | e : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 := by omega
  · -- a vertex of degree three
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (S \ T.rim S).card)
    have := off_rim hv; have := h4 v (Finset.mem_sdiff.1 hv).1; omega
  · -- two vertices of degree at most four
    have h8 : ∑ v ∈ S \ T.rim S, 1 ≤ ∑ v ∈ S \ T.rim S, (5 - T.deg v) :=
      Finset.sum_le_sum fun v hv => by have := off_rim hv; omega
    have h9 : ∑ v ∈ S \ T.rim S, (5 - T.deg v) ≤ T.lowSum S :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    rw [← Finset.card_eq_sum_ones] at h8
    omega
  · -- three vertices off the exterior face, each adjacent to the other five
    have h8 := KeplerHand.rimBound n T S h (by omega)
    have h9 : ∑ v ∈ S \ T.rim S, 5 ≤ ∑ v ∈ S \ T.rim S, T.deg v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have := Finset.single_le_sum (f := fun v => 5 - T.deg v) (fun _ _ => Nat.zero_le _)
        (Finset.mem_sdiff.1 hv).1
      have h' : T.lowSum S = 0 := by omega
      unfold lowSum at h'
      omega
    rw [Finset.sum_const, smul_eq_mul, show (S \ T.rim S).card = 3 by omega] at h9
    rw [show (S \ T.rim S).card = 3 by omega, show Nat.choose 3 2 = 3 by decide] at h8
    omega

/-- two sides of a triangle: `(7 - δ₁) + (7 - δ₂) ≥ 12 > 11 ≥ n - 3` -/
theorem tri_two_sides {r₁ r₂ d₁ d₂ n : ℕ} (h1 : 7 ≤ r₁ + d₁) (h2 : 7 ≤ r₂ + d₂) (hd : d₁ + d₂ ≤ 2)
    (hn : n ≤ 14) : r₁ + r₂ ≠ n - 3 := by omega

/-! ### Seven internal vertices -/

/-- `t ≥ 13`, connected, `t ≤ 18 - m`, `3 ≤ m ≤ 5` -/
theorem seven_steps (hc : T.Conn Sᶜ) (h7 : S.card = 7) (h5 : ∀ v ∈ S, 5 ≤ T.deg v)
    (ht : 2 * S.card + 3 + T.highSum S ≤ T.edgesIn S + 4 + T.lowSum S) :
    13 ≤ T.edgesIn S ∧ T.Side S ∧ T.edgesIn S + (T.rim S).card ≤ 18 ∧
      3 ≤ (T.rim S).card ∧ (T.rim S).card ≤ 5 ∧
      5 * (7 - (T.rim S).card) + (T.rim S).card ≤
        T.edgesIn S + (7 - (T.rim S).card).choose 2 := by
  classical
  have h0 : T.lowSum S = 0 := Finset.sum_eq_zero fun v hv => by have := h5 v hv; omega
  have h13 : 13 ≤ T.edgesIn S := by omega
  have hS : T.Side S := by
    refine ⟨?_, hc⟩
    by_contra h; have := (disconnected_le hc h).1 h7; omega
  have h1 := hS.t_eq
  have h2 := hS.rim_ge_three (by omega)
  have h3 := KeplerHand.rimLe n T S hS (by omega)
  have h4 := KeplerHand.rimBound n T S hS (by omega)
  have hO := Finset.card_sdiff_add_card_eq_card (rim_sub (T := T) S)
  have h8 : ∑ v ∈ S \ T.rim S, 5 ≤ ∑ v ∈ S \ T.rim S, T.deg v :=
    Finset.sum_le_sum fun v hv => h5 v (Finset.mem_sdiff.1 hv).1
  rw [Finset.sum_const, smul_eq_mul] at h8
  rw [show (S \ T.rim S).card = 7 - (T.rim S).card by omega] at h8 h4
  exact ⟨h13, hS, by omega, h2, by omega, by omega⟩

/-- the displayed inequality for `3 ≤ m ≤ 5`: `18 - 2m + C(7-m, 2) < 5(7-m)` -/
theorem seven_ineq {m : ℕ} (h3 : 3 ≤ m) (h5 : m ≤ 5) : 18 - 2 * m + (7 - m).choose 2 < 5 * (7 - m) := by
  interval_cases m <;> decide

/-! ### Chordless four-cycles -/

/-- Equation (A1) for `b = 4`: `r = 2, 3` use two units of deficit; for `r ≥ 4`, `r ≥ 6 - δ + η`
where there is no separating triangle -/
theorem Side.four (h : T.Side S) (hb : T.facesMeet S 1 = 4) :
    (S.card = 2 ∨ S.card = 3 → 2 + T.highSum S ≤ T.lowSum S) ∧
    (4 ≤ S.card → (∀ a b c, T.Adj a b → T.Adj b c → T.Adj a c → {a, b, c} ∈ T.faces) →
      6 + T.highSum S ≤ S.card + T.lowSum S) ∧
    (S.card = 8 → T.lowSum S = 0 → T.edgesIn S = 15 + T.highSum S) := by
  have hA := h.A1
  have hle := edgesIn_le T S
  refine ⟨?_, fun h4 ht => ?_, fun h8 h0 => by omega⟩
  · rintro (e | e) <;> rw [e] at hle <;> omega
  · have := h.t_le_seven h4 ht; omega

/-- eight internal vertices: `t ≤ 21 - m` -/
theorem Side.eight (h : T.Side S) (h8 : S.card = 8) : T.edgesIn S + (T.rim S).card ≤ 21 := by
  have h1 := h.t_eq
  have h3 := KeplerHand.rimLe n T S h (by omega)
  omega
/-- the second displayed inequality: `21 - 2m + C(8-m, 2) < 5(8-m)` for `m = 4, 5` -/
theorem eight_ineq {m : ℕ} (h : m = 4 ∨ m = 5) : 21 - 2 * m + (8 - m).choose 2 < 5 * (8 - m) := by
  rcases h with rfl | rfl <;> decide

end KeplerHand.SphereTri
