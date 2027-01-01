module

public import KeplerHand.Contracts.NoSep
public import KeplerHand.Contracts.DiskCounts
public import KeplerHand.Graph.Euler

/-! Chapter 2, Appendix A, "Disks": no separating triangle (`noSep`), the disk with seven internal
vertices (`sevenDisk`), and chordless four-cycles (`fourCycle`), by the counts (A1) and
`t = 3r - 3 - l`. A side of a cycle is a connected vertex set with connected complement. The
exterior walk of the graph on `S` passes `w S v` times through `v`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} {T : SphereTri n} {S : Finset (Fin n)} {u : Fin n}

/-! ### The exterior walk -/

private theorem lt_deg (h : ∃ c ∉ S, T.Adj u c) : T.k S u < T.deg u := by
  obtain ⟨c, hc, hu⟩ := h
  have h1 := T.k_compl S u
  have h2 : 0 < T.k Sᶜ u := T.k_pos.2 ⟨c, Finset.mem_compl.2 hc, hu⟩
  omega

private theorem off_deg (h0 : 0 < T.k S u) (hw : T.w S u = 0) : T.k S u = T.deg u := by
  have h1 := T.k_le_deg S u
  by_contra h
  have := T.one_le_w S u h0 (by omega)
  omega

private theorem k_lt (hu : u ∈ S) : T.k S u + 1 ≤ S.card := by
  classical
  have : T.k S u ≤ (S.erase u).card := by
    rw [k_eq_card]
    refine Finset.card_le_card fun a ha => ?_
    rw [Finset.mem_filter] at ha
    exact Finset.mem_erase.2 ⟨ha.2.1.symm, ha.1⟩
  rw [Finset.card_erase_of_mem hu] at this
  have := Finset.card_pos.2 ⟨u, hu⟩
  omega

private theorem k_pos_of_conn (h : T.Conn S) (h2 : 2 ≤ S.card) (hu : u ∈ S) : 0 < T.k S u := by
  by_contra h0
  have h0 := T.k_zero.1 (Nat.eq_zero_of_not_pos h0)
  have := h.2 {u} (Finset.singleton_subset_iff.2 hu) ⟨u, by simp⟩ (by
    intro a ha b hb hab
    rw [Finset.mem_singleton] at ha; subst ha
    exact absurd hab (h0 b hb))
  rw [← this] at h2; simp at h2

/-- the vertices on the exterior walk, and the others -/
private noncomputable def R (T : SphereTri n) (S : Finset (Fin n)) := S.filter fun v => 1 ≤ T.w S v
private noncomputable def O (T : SphereTri n) (S : Finset (Fin n)) := S.filter fun v => ¬ 1 ≤ T.w S v

/-- A step of the exterior walk at `u`: a face with a second corner in `S` and one outside. -/
private theorem mixed_form {f : Finset (Fin n)} (hu : u ∈ S)
    (hf : f ∈ T.faces.filter fun f => u ∈ f ∧ (f ∩ S).card = 2) :
    ∃ a c, a ∈ T.R S ∧ T.Adj u a ∧ c ∉ S ∧ f = {u, a, c} := by
  rw [Finset.mem_filter] at hf
  obtain ⟨hf, huf, h2⟩ := hf
  obtain ⟨a, c, h1, h3, h4, rfl⟩ := Ch2.face_form T hf huf
  rw [inter_triple S h1 h3 h4] at h2
  have aux : ∀ a c, a ∈ S → c ∉ S → u ≠ a → a ≠ c → ({u, a, c} : Finset (Fin n)) ∈ T.faces →
      a ∈ T.R S ∧ T.Adj u a := by
    intro a c ha hc h1 h4 hf
    have hua : T.Adj u a := ⟨h1, _, hf, by simp, by simp⟩
    refine ⟨Finset.mem_filter.2 ⟨ha, T.one_le_w S a (T.k_pos.2 ⟨u, hu, hua.symm⟩)
      (lt_deg ⟨c, hc, h4, _, hf, by simp, by simp⟩)⟩, hua⟩
  by_cases ha : a ∈ S <;> by_cases hc : c ∈ S <;> simp [hu, ha, hc] at h2
  · obtain ⟨x, y⟩ := aux a c ha hc h1 h4 hf
    exact ⟨a, c, x, y, hc, rfl⟩
  · have hf' : ({u, c, a} : Finset (Fin n)) ∈ T.faces := by rwa [Finset.pair_comm c a]
    obtain ⟨x, y⟩ := aux c a hc ha h3 h4.symm hf'
    exact ⟨c, a, x, y, ha, by rw [Finset.pair_comm]⟩

private theorem rim_one (hu : u ∈ T.R S) : 1 ≤ T.k (T.R S) u := by
  obtain ⟨huS, hw⟩ := Finset.mem_filter.1 hu
  have h := T.cnt_two S u huS
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by unfold cnt at h; omega :
    0 < (T.faces.filter fun f => u ∈ f ∧ (f ∩ S).card = 2).card)
  obtain ⟨a, c, ha, hua, -, -⟩ := mixed_form huS hf
  exact T.k_pos.2 ⟨a, ha, hua⟩

/-- A vertex of the walk with two neighbors inside has two neighbors on the walk. -/
private theorem rim_two (hu : u ∈ T.R S) (hk : 2 ≤ T.k S u) : 2 ≤ T.k (T.R S) u := by
  classical
  by_contra hlt
  have h1 := rim_one hu
  obtain ⟨huS, hw⟩ := Finset.mem_filter.1 hu
  have hcard : T.k (T.R S) u = 1 := by omega
  rw [k_eq_card, Finset.card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  have haR : a ∈ T.R S ∧ T.Adj u a := by
    have : a ∈ (T.R S).filter fun x => T.Adj u x := by rw [ha]; simp
    exact Finset.mem_filter.1 this
  have haS : a ∈ S := (Finset.mem_filter.1 haR.1).1
  -- all mixed faces at `u` contain `a`
  set M := T.faces.filter fun f => u ∈ f ∧ (f ∩ S).card = 2 with hM
  have hMa : M ⊆ T.faces.filter (({u, a} : Finset (Fin n)) ⊆ ·) := by
    intro f hf
    obtain ⟨b, c, hb, hub, -, hfe⟩ := mixed_form huS hf
    have : b ∈ (T.R S).filter fun x => T.Adj u x := Finset.mem_filter.2 ⟨hb, hub⟩
    rw [ha, Finset.mem_singleton] at this
    subst this
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf).1, ?_⟩
    rw [hfe]; intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hMc : M.card = 2 * T.w S u := T.cnt_two S u huS
  obtain ⟨g, hg, hug, hag⟩ := haR.2.2
  have h2 := T.edge_two g hg {u, a} (by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> assumption) (Finset.card_pair haR.2.1)
  have hle := Finset.card_le_card hMa
  have hw1 : T.w S u = 1 := by omega
  have hMe : M = T.faces.filter (({u, a} : Finset (Fin n)) ⊆ ·) :=
    Finset.eq_of_subset_of_card_le hMa (by omega)
  -- so no face at `u` has `a` and another corner in `S`
  have hq : T.q (S.erase a) u = T.q S u := by
    rw [← T.cnt_three S u huS]
    unfold cnt q Ch2.pairs
    congr 1; ext f
    simp only [Finset.mem_filter]
    refine and_congr_right fun hf => and_congr_right fun huf => ?_
    obtain ⟨b, d, e1, e2, e3, rfl⟩ := Ch2.face_form T hf huf
    rw [inter_triple S e1 e2 e3]
    have key : a = b ∨ a = d → ¬ (b ∈ S ∧ d ∈ S) := by
      rintro hab ⟨hb, hd⟩
      have : ({u, b, d} : Finset (Fin n)) ∈ M := by
        rw [hMe]; refine Finset.mem_filter.2 ⟨hf, ?_⟩
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · left; rfl
        · right; exact hab
      have := (Finset.mem_filter.1 this).2.2
      rw [inter_triple S e1 e2 e3] at this
      simp [huS, hb, hd] at this
    by_cases hb : b ∈ S <;> by_cases hd : d ∈ S <;>
      simp [huS, hb, hd, e1.symm, e2.symm]
    exact ⟨fun h => key (Or.inl h.symm) ⟨hb, hd⟩, fun h => key (Or.inr h.symm) ⟨hb, hd⟩⟩
  have hk2 : T.k S u = T.k (S.erase a) u + 1 := by
    have h1 := T.k_union {a} (S.erase a) u (by simp)
    rw [← Finset.insert_eq, Finset.insert_erase haS] at h1
    have h2 : 0 < T.k {a} u := T.k_pos.2 ⟨a, by simp, haR.2⟩
    have h3 : T.k {a} u ≤ 1 := by
      rw [k_eq_card]; exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  have e1 := T.k_eq S u
  have e2 := T.k_eq (S.erase a) u
  have e3 := T.k_le_deg S u
  have := T.one_le_w (S.erase a) u (by omega) (by omega)
  omega

/-- The counts used for every small disk: `R` on the walk, `O` off it. -/
private theorem counts (hE : EulerSides) (h : T.Side S) (h2 : 2 ≤ S.card) :
    (T.R S).card + (T.O S).card = S.card ∧ 1 ≤ (T.R S).card ∧
    (T.R S).card ≤ T.facesMeet S 2 ∧
    ∑ v ∈ T.R S, T.k S v + ∑ v ∈ T.O S, T.k S v + 2 * T.facesMeet S 2 + 6 = 6 * S.card ∧
    (∀ v ∈ T.O S, T.k S v = T.deg v ∧ T.deg v + 1 ≤ S.card) ∧
    (∑ v ∈ T.O S, T.k S v ≤ (T.O S).card * ((T.O S).card - 1) + ∑ v ∈ T.R S, T.k (T.O S) v) ∧
    ∀ v, T.k S v = T.k (T.R S) v + T.k (T.O S) v := by
  classical
  have hun : T.R S ∪ T.O S = S := Finset.filter_union_filter_not_eq _ _
  have hdis : Disjoint (T.R S) (T.O S) := Finset.disjoint_filter_filter_not _ _ _
  have hsum : ∀ g : Fin n → ℕ, ∑ v ∈ T.R S, g v + ∑ v ∈ T.O S, g v = ∑ v ∈ S, g v := fun g => by
    rw [← Finset.sum_union hdis, hun]
  have hk : ∀ v, T.k S v = T.k (T.R S) v + T.k (T.O S) v := fun v => by
    rw [← T.k_union _ _ v hdis, hun]
  refine ⟨by rw [← Finset.card_union_of_disjoint hdis, hun], ?_, ?_, ?_, ?_, ?_, hk⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out h.1.1 h.2.1
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha,
      T.one_le_w S a (k_pos_of_conn h.1 h2 ha) (lt_deg ⟨b, hb, hab⟩)⟩⟩
  · rw [T.x_eq, ← hsum]
    have : ∑ v ∈ T.R S, 1 ≤ ∑ v ∈ T.R S, T.w S v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this
    omega
  · rw [hsum]; exact h.edges hE
  · intro v hv
    obtain ⟨hvS, hw⟩ := Finset.mem_filter.1 hv
    have := off_deg (k_pos_of_conn h.1 h2 hvS) (by omega : T.w S v = 0)
    exact ⟨this, by rw [← this]; exact k_lt hvS⟩
  · rw [Finset.sum_congr rfl fun v _ => hk v, Finset.sum_add_distrib, T.sum_k_comm, add_comm]
    refine Nat.add_le_add_right ?_ _
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
    have := k_lt (T := T) hv; omega

/-- vertices of degree four in `S` -/
private def low (T : SphereTri n) (S : Finset (Fin n)) := S.filter fun v => T.deg v = 4

private theorem deg_sum (h4 : ∀ v, 4 ≤ T.deg v) : 5 * S.card ≤ ∑ v ∈ S, T.deg v + (T.low S).card := by
  unfold low
  rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun v _ => ?_
  have := h4 v
  split_ifs <;> omega

private theorem single (hE : EulerSides) (h : T.Side S) (h1 : S.card = 1) :
    ∑ v ∈ S, T.deg v = T.facesMeet S 1 := by
  have a := h.edges hE
  have b := h.count hE
  have : ∑ v ∈ S, T.k S v = 0 := Finset.sum_eq_zero fun v hv => by
    have := k_lt (T := T) hv; omega
  omega

private theorem sum_k_le : ∑ v ∈ S, T.k S v ≤ S.card * (S.card - 1) := by
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  have := k_lt (T := T) hv; omega

/-- a side of a triangle has at least `7 - δ` internal vertices -/
private theorem triSide (hE : EulerSides) (h : T.Side S) (hy : T.facesMeet S 1 = 3)
    (h4 : ∀ v, 4 ≤ T.deg v) (hz : (T.low S).card ≤ 2) : 7 ≤ S.card + (T.low S).card := by
  classical
  have hd := deg_sum (S := S) h4
  have hc := h.count hE
  have he := h.edges hE
  have hk := sum_k_le (T := T) (S := S)
  have h0 := Finset.card_pos.2 h.1.1
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge S.card 2 with h1 | h2
  · have h1 : S.card = 1 := by omega
    have := single hE h h1
    obtain ⟨v, hv⟩ := h.1.1
    have := Finset.single_le_sum (f := T.deg) (fun _ _ => Nat.zero_le _) hv
    have := h4 v
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := counts hE h h2
  have hr : S.card ≤ 6 := by omega
  obtain hS | hS | hS | hS | hS : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨ S.card = 6 := by
    omega
  · rw [hS] at hk; omega
  · rw [hS] at hk; omega
  · rw [hS] at hk
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (T.O S).card)
    have := c5 v hv; have := h4 v; omega
  · have hsub : T.O S ⊆ T.low S := fun v hv => by
      have := c5 v hv; have := h4 v
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, by omega⟩
    have := Finset.card_le_card hsub
    rw [hS] at hk; omega
  · have hlow : (T.low S).card = 0 := by omega
    have h5 : ∀ v ∈ T.O S, 5 ≤ T.k S v := fun v hv => by
      have h1 := c5 v hv; have h2 := h4 v
      by_contra h3
      have : v ∈ T.low S := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, by omega⟩
      rw [Finset.card_eq_zero.1 hlow] at this; simp at this
    have a1 : (T.O S).card * 5 ≤ ∑ v ∈ T.O S, T.k S v := by
      simpa using Finset.card_nsmul_le_sum _ _ _ h5
    have a2 : (T.R S).card ≤ ∑ v ∈ T.R S, T.k (T.R S) v := by
      have := Finset.card_nsmul_le_sum (T.R S) (T.k (T.R S)) 1 fun v hv => rim_one hv
      simpa using this
    rw [Finset.sum_congr rfl fun v _ => c7 v, Finset.sum_add_distrib] at c4
    have hR : (T.R S).card ≤ 3 := by omega
    have hO : (T.O S).card = 6 - (T.R S).card := by omega
    rw [hO] at a1 c6
    clear hd hk hO h5 c5 c7
    generalize (T.R S).card = m at *
    interval_cases m <;> omega

private theorem quadSide (hE : EulerSides) (h : T.Side S) (hy : T.facesMeet S 1 = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) (hz : (T.low S).card ≤ 1) :
    S.card = 1 ∨ 6 ≤ S.card + (T.low S).card := by
  classical
  have hd := deg_sum (S := S) h4
  have hc := h.count hE
  have he := h.edges hE
  have hk := sum_k_le (T := T) (S := S)
  have h0 := Finset.card_pos.2 h.1.1
  by_contra hlt
  push Not at hlt
  have h2 : 2 ≤ S.card := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := counts hE h h2
  obtain hS | hS | hS | hS : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  · rw [hS] at hk; omega
  · rw [hS] at hk; omega
  · rw [hS] at hk
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (T.O S).card)
    have := c5 v hv; have := h4 v; omega
  · have hsub : T.O S ⊆ T.low S := fun v hv => by
      have := c5 v hv; have := h4 v
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, by omega⟩
    have := Finset.card_le_card hsub
    rw [hS] at hk; omega

/-- The count of the paper for seven internal vertices, `m = |R|` on the exterior walk. -/
theorem sevenDisk_of (hE : EulerSides) (h : T.Side S) (h7 : S.card = 6 ∨ S.card = 7)
    (h5 : ∀ v ∈ S, 5 ≤ T.deg v) : ¬ T.facesMeet S 1 ≤ 4 := by
  classical
  intro hy
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := counts hE h (by omega)
  have hc := h.count hE
  have hd : S.card * 5 ≤ ∑ v ∈ S, T.deg v := by
    simpa using Finset.card_nsmul_le_sum _ _ _ h5
  have a1 : (T.O S).card * 5 ≤ ∑ v ∈ T.O S, T.k S v := by
    simpa using Finset.card_nsmul_le_sum (T.O S) (T.k S) 5 fun v hv => by
      rw [(c5 v hv).1]; exact h5 v (Finset.mem_filter.1 hv).1
  -- `J`: vertices of the walk with a single neighbor inside
  set J := (T.R S).filter fun v => T.k S v = 1 with hJ
  have hJR : J.card ≤ (T.R S).card := Finset.card_le_card (Finset.filter_subset _ _)
  have a2 : 2 * (T.R S).card ≤ ∑ v ∈ T.R S, T.k (T.R S) v + J.card := by
    rw [hJ, Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    have h1 := rim_one hv
    have h2 := c7 v
    split_ifs with h3
    · omega
    · have := rim_two hv (by omega); omega
  have a3 : ∑ v ∈ T.R S, T.k (T.O S) v + (T.O S).card * J.card ≤ (T.O S).card * (T.R S).card := by
    rw [hJ, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, mul_comm (T.O S).card,
      ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
    have h1 := rim_one hv
    have h2 := c7 v
    split_ifs with h3
    · omega
    · have : T.k (T.O S) v ≤ (T.O S).card := by
        rw [k_eq_card]; exact Finset.card_filter_le _ _
      omega
  rw [Finset.sum_congr rfl fun v _ => c7 v, Finset.sum_add_distrib] at c4
  have hm : (T.R S).card ≤ 5 := by omega
  have hO : (T.O S).card = S.card - (T.R S).card := by omega
  rw [hO] at a1 a3 c6
  have a4 : (T.R S).card = 1 → ∑ v ∈ T.R S, T.k (T.R S) v = 0 := fun h => by
    refine Finset.sum_eq_zero fun v hv => ?_
    have := k_lt (T := T) hv; omega
  have a5 : (T.R S).card ≤ ∑ v ∈ T.R S, T.k (T.R S) v := by
    simpa using Finset.card_nsmul_le_sum (T.R S) (T.k (T.R S)) 1 fun v hv => rim_one hv
  clear hO h5 c5 c7
  generalize (T.R S).card = m at *
  rcases h7 with h7 | h7 <;> rw [h7] at a1 a3 c6 <;> interval_cases m <;> omega

/-- a side of a four-cycle with no vertex of degree four has at least eight internal vertices -/
private theorem quadHigh (hE : EulerSides) (h : T.Side S) (hy : T.facesMeet S 1 = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) (hz : (T.low S).card = 0) : 8 ≤ S.card := by
  have h5 : ∀ v ∈ S, 5 ≤ T.deg v := fun v hv => by
    have h2 := h4 v
    by_contra h3
    have : v ∈ T.low S := Finset.mem_filter.2 ⟨hv, by omega⟩
    rw [Finset.card_eq_zero.1 hz] at this; simp at this
  by_contra hlt
  rcases quadSide hE h hy h4 (by omega) with h1 | h1
  · have := single hE h h1
    have h6 : S.card * 5 ≤ ∑ v ∈ S, T.deg v := by simpa using Finset.card_nsmul_le_sum _ _ _ h5
    omega
  · exact sevenDisk_of hE h (by omega) h5 hy.le

/-! ### The two sides of a chordless cycle -/

private theorem conn_singleton (v : Fin n) : T.Conn {v} := by
  refine ⟨⟨v, by simp⟩, fun C hC hne _ => ?_⟩
  exact (Finset.subset_singleton_iff.1 hC).resolve_left hne.ne_empty

private theorem conn_insert (h : T.Conn S) {a : Fin n} (ha : a ∈ S) (hua : T.Adj u a) :
    T.Conn (insert u S) := by
  classical
  rw [Finset.insert_eq, Finset.union_comm]
  refine h.union fun C hC hne _ => ⟨u, ?_, a, ha, hua⟩
  obtain ⟨x, hx⟩ := hne
  have := hC hx
  rw [Finset.mem_singleton] at this; exact this ▸ hx

/-- a tree on two or three vertices does not separate -/
private theorem conn_compl_tree (hE : EulerSides) (h : T.Conn S) (h' : Sᶜ.Nonempty)
    (h3 : T.facesMeet S 3 = 0) (hk : ∑ v ∈ S, T.k S v + 2 = 2 * S.card) : T.Conn Sᶜ := by
  refine conn_compl hE h h' ?_
  have := T.sum_k S
  unfold chi; rw [h3]; omega

private theorem phi_zero (h : ∀ f ∈ T.faces, ¬ f ⊆ S) : T.facesMeet S 3 = 0 := by
  unfold facesMeet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf h3
  apply h f hf
  rw [← T.card_face f hf] at h3
  have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h3.ge
  rw [← this]; exact Finset.inter_subset_right

/-- closed parts of the complement of a cycle -/
private def Closed (T : SphereTri n) (C D : Finset (Fin n)) : Prop :=
  D ⊆ Cᶜ ∧ ∀ a ∈ D, ∀ b ∈ Cᶜ, T.Adj a b → b ∈ D

/-- If `C` is a cycle without chords (each vertex sees two others, and no smaller part of it
separates), it has exactly two sides and each edge of `C` has one face on either side. -/
private theorem split (hE : EulerSides) {C : Finset (Fin n)} (hC : T.Conn C) (hCc : Cᶜ.Nonempty)
    (h3 : T.facesMeet C 3 = 0) (hk : ∀ v ∈ C, T.k C v = 2)
    (hP : ∀ v ∈ C, T.Conn (C.erase v)ᶜ) :
    ∃ A B : Finset (Fin n), T.Side A ∧ T.Side B ∧ Disjoint A B ∧ A ∪ B = Cᶜ ∧
      T.facesMeet A 1 = C.card ∧ T.facesMeet B 1 = C.card ∧
      (∀ v ∈ C, 0 < T.k A v) ∧ (∀ v ∈ C, 0 < T.k B v) := by
  classical
  have hq : ∀ v ∈ C, T.q C v = 0 := by
    have := T.phi_eq C
    rw [h3, mul_zero] at this
    exact fun v hv => Finset.sum_eq_zero_iff.1 this.symm v hv
  have hw : ∀ v ∈ C, T.w C v = 2 := fun v hv => by
    have := T.k_eq C v; rw [hk v hv, hq v hv] at this; omega
  -- the complement is not connected
  have hnc : ¬ T.Conn Cᶜ := by
    intro h
    have e := euler (T := T) hE hC.1 hCc
    rw [(T.conn_iff _).1 hC, (T.conn_iff _).1 h] at e
    have : T.chi C = 0 := by
      unfold chi; rw [h3, T.x_eq, Finset.sum_congr rfl hw]; simp; ring
    rw [this] at e; norm_num at e
  -- a closed part touches every vertex of the cycle
  have touch : ∀ D, T.Closed C D → D.Nonempty → ∀ v ∈ C, 0 < T.k D v := by
    intro D hD hne v hv
    by_contra h0
    have h0 := T.k_zero.1 (Nat.eq_zero_of_not_pos h0)
    have hsub : D ⊆ (C.erase v)ᶜ := fun x hx => by
      have := hD.1 hx
      rw [Finset.mem_compl] at this ⊢
      exact fun h => this (Finset.mem_of_mem_erase h)
    have := (hP v hv).2 D hsub hne (by
      intro a ha b hb hab
      by_cases hbv : b = v
      · subst hbv; exact absurd hab.symm (h0 a ha)
      · refine hD.2 a ha b ?_ hab
        rw [Finset.mem_compl] at hb ⊢
        exact fun h => hb (Finset.mem_erase.2 ⟨hbv, h⟩))
    have hvD : v ∈ D := by rw [this]; simp
    exact (Finset.mem_compl.1 (hD.1 hvD)) hv
  have ltd : ∀ D, T.Closed C D → ∀ v ∈ C, T.k D v < T.deg v := by
    intro D hD v hv
    have h1 := T.k_mono D Cᶜ v hD.1
    have h2 := T.k_compl C v
    have := hk v hv; omega
  -- the arcs of a closed part and of the rest add up
  have qadd : ∀ E, T.Closed C E → ∀ D ⊆ E, T.Closed C D → ∀ v ∈ C,
      T.w E v = T.w D v + T.w (E \ D) v := by
    intro E hEc D hDE hD v hv
    have k1 : T.k E v = T.k D v + T.k (E \ D) v := by
      rw [← T.k_union _ _ v Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hDE]
    have q1 : T.q E v = T.q D v + T.q (E \ D) v := by
      unfold q Ch2.pairs
      refine Eq.trans ?_ (Finset.card_union_of_disjoint ?_)
      · congr 1; ext f
        simp only [Finset.mem_union, Finset.mem_filter]
        rw [← and_or_left]
        refine and_congr_right fun hf => ?_
        rw [← and_or_left]
        refine and_congr_right fun hvf => ?_
        obtain ⟨a, b, e1, e2, e3, rfl⟩ := Ch2.face_form T hf hvf
        have hab : T.Adj a b := ⟨e3, _, hf, by simp, by simp⟩
        have hh : a ∈ E → b ∈ E → (a ∈ D ↔ b ∈ D) := fun ha hb =>
          ⟨fun h => hD.2 a h b (hEc.1 hb) hab, fun h => hD.2 b h a (hEc.1 ha) hab.symm⟩
        have i1 : a ∈ D → a ∈ E := fun h => hDE h
        have i2 : b ∈ D → b ∈ E := fun h => hDE h
        simp [e1.symm, e2.symm]
        tauto
      · refine Finset.disjoint_left.2 fun f h1 h2 => ?_
        simp only [Finset.mem_filter] at h1 h2
        obtain ⟨a, b, e1, e2, e3, rfl⟩ := Ch2.face_form T h1.1 h1.2.1
        have a1 := h1.2.2 a (by simp) e1.symm
        have a2 := h2.2.2 a (by simp) e1.symm
        exact (Finset.mem_sdiff.1 a2).2 a1
    have a1 := T.k_eq E v
    have a2 := T.k_eq D v
    have a3 := T.k_eq (E \ D) v
    omega
  have hself : T.Closed C Cᶜ := ⟨subset_rfl, fun _ _ _ hb _ => hb⟩
  have diffc : ∀ E, T.Closed C E → ∀ D, T.Closed C D → T.Closed C (E \ D) := by
    intro E hEc D hD
    refine ⟨Finset.sdiff_subset.trans hEc.1, fun a ha b hb hab => ?_⟩
    rw [Finset.mem_sdiff] at ha ⊢
    exact ⟨hEc.2 a ha.1 b hb hab, fun h => ha.2 (hD.2 b h a (hEc.1 ha.1) hab.symm)⟩
  obtain ⟨A, hAs, hAc, hAcl⟩ := T.exists_comp Cᶜ hCc
  have cA : T.Closed C A := ⟨hAs, hAcl⟩
  set B := Cᶜ \ A with hB
  have cB : T.Closed C B := diffc _ hself A cA
  have hBne : B.Nonempty := by
    rw [hB, Finset.sdiff_nonempty]
    intro h
    exact hnc (Finset.Subset.antisymm hAs h ▸ hAc)
  obtain ⟨c0, hc0⟩ := hC.1
  have one : ∀ D, T.Closed C D → D.Nonempty → ∀ v ∈ C, 1 ≤ T.w D v := fun D hD hne v hv =>
    T.one_le_w D v (touch D hD hne v hv) (ltd D hD v hv)
  have htot : ∀ v ∈ C, T.w A v + T.w B v = 2 := fun v hv => by
    rw [← qadd _ hself A hAs cA v hv, T.w_compl, hw v hv]
  have hBc : T.Conn B := by
    refine ⟨hBne, fun D hDB hne hcl => ?_⟩
    have cD : T.Closed C D := ⟨hDB.trans cB.1, fun a ha b hb hab =>
      hcl a ha b (cB.2 a (hDB ha) b hb hab) hab⟩
    by_contra hDne
    have hne' : (B \ D).Nonempty := by
      rw [Finset.sdiff_nonempty]; exact fun h => hDne (Finset.Subset.antisymm hDB h)
    have a1 := one A cA hAc.1 c0 hc0
    have a2 := one D cD hne c0 hc0
    have a3 := one _ (diffc B cB D cD) hne' c0 hc0
    have a4 := qadd B cB D hDB cD c0 hc0
    have a5 := htot c0 hc0
    omega
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hU : A ∪ B = Cᶜ := Finset.union_sdiff_of_subset hAs
  -- the complement of one side is the cycle with the other side
  have compl : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = Cᶜ → T.Conn B → T.Closed C B →
      T.Conn Aᶜ := by
    intro A B hAB hU hBc cB
    have : Aᶜ = C ∪ B := by
      ext x
      have h1 : x ∈ A ∪ B ↔ x ∈ Cᶜ := by rw [hU]
      have h2 : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.1 hAB h
      simp only [Finset.mem_union, Finset.mem_compl] at h1 ⊢
      tauto
    rw [this]
    refine hC.union fun D hD hne hcl => ?_
    have hDB := hBc.2 D hD hne hcl
    subst hDB
    obtain ⟨b, hb, hab⟩ := T.k_pos.1 (touch D cB hne c0 hc0)
    exact ⟨b, hb, c0, hc0, hab.symm⟩
  have yy : ∀ A B : Finset (Fin n), A ∪ B = Cᶜ → Disjoint A B → T.Closed C A → A.Nonempty →
      T.Closed C B → B.Nonempty → (∀ v ∈ C, T.w A v + T.w B v = 2) → T.facesMeet A 1 = C.card := by
    intro A B hU hAB cA hA cB hB' htot
    rw [T.y_eq' A]
    have hsub : C ⊆ Aᶜ := fun x hx => Finset.mem_compl.2 fun h => Finset.mem_compl.1 (cA.1 h) hx
    rw [← Finset.sum_subset hsub, Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro v hv
      have := htot v hv
      have := one A cA hA v hv
      have := one B cB hB' v hv
      omega
    · intro v hv hvC
      have hvA : v ∉ A := Finset.mem_compl.1 hv
      have : T.k A v = 0 := T.k_zero.2 fun a ha hva =>
        hvA (cA.2 a ha v (Finset.mem_compl.2 hvC) hva.symm)
      have := T.k_eq A v; omega
  refine ⟨A, B, ⟨hAc, compl A B hAB hU hBc cB⟩,
    ⟨hBc, compl B A hAB.symm (by rw [Finset.union_comm]; exact hU) hAc cA⟩, hAB, hU,
    yy A B hU hAB cA hAc.1 cB hBne htot,
    yy B A (by rw [Finset.union_comm]; exact hU) hAB.symm cB hBne cA hAc.1
      (fun v hv => by rw [add_comm]; exact htot v hv),
    touch A cA hAc.1, touch B cB hBne⟩

private theorem pair_conn (hE : EulerSides) (hn : 4 < n) {a b : Fin n} (hab : T.Adj a b) :
    T.Conn ({a, b} : Finset (Fin n))ᶜ := by
  classical
  have hc : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab.1
  refine conn_compl_tree hE (conn_insert (conn_singleton b) (by simp) hab) ?_ ?_ ?_
  · rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  · refine phi_zero fun f hf h => ?_
    have := Finset.card_le_card h
    rw [T.card_face f hf] at this; omega
  · have h1 : ¬ T.Adj a a := fun h => h.1 rfl
    have h2 : ¬ T.Adj b b := fun h => h.1 rfl
    rw [Finset.sum_pair hab.1, k_eq_card, k_eq_card, hc]
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hab, hab.symm]

private theorem path_conn (hE : EulerSides) (hn : 4 < n) {a b c : Fin n} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hac : a ≠ c) (h : ¬ T.Adj a c) :
    T.Conn ({a, b, c} : Finset (Fin n))ᶜ := by
  classical
  have hc : ({a, b, c} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab.1, hac, hbc.1, rfl⟩
  refine conn_compl_tree hE (conn_insert (conn_insert (conn_singleton c) (by simp) hbc)
    (by simp) hab) ?_ ?_ ?_
  · rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  · refine phi_zero fun f hf hs => h ?_
    have := Finset.eq_of_subset_of_card_le hs (by rw [hc, T.card_face f hf])
    exact ⟨hac, f, hf, by rw [this]; simp, by rw [this]; simp⟩
  · have h1 : ∀ x, ¬ T.Adj x x := fun x h => h.1 rfl
    have h2 : ¬ T.Adj c a := fun h' => h h'.symm
    rw [Finset.sum_insert (by simp [hab.1, hac]), Finset.sum_pair hbc.1, k_eq_card, k_eq_card,
      k_eq_card, hc]
    have e : ({a, c} : Finset (Fin n)).card = 2 := Finset.card_pair hac
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, h, hab, hab.symm, hbc, hbc.symm, e]

private theorem low_two (A B : Finset (Fin n)) (h : Disjoint A B) :
    (T.low A).card + (T.low B).card ≤ (Finset.univ.filter fun v => T.deg v = 4).card := by
  classical
  unfold low
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h), ← Finset.filter_union]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- No separating triangle, for all `n ≤ 14`. -/
theorem noSep_of_le (hE : EulerSides) (hn : 4 < n) (hn' : n ≤ 14) (h4 : ∀ v, 4 ≤ T.deg v)
    (hz : (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2) {a b c : Fin n} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hac : T.Adj a c) : ({a, b, c} : Finset (Fin n)) ∈ T.faces := by
  classical
  by_contra hf
  set C : Finset (Fin n) := {a, b, c} with hC
  have hc : C.card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab.1, hac.1, hbc.1, rfl⟩
  have h1 : ∀ x, ¬ T.Adj x x := fun x h => h.1 rfl
  obtain ⟨A, B, sA, sB, hd, hU, yA, yB, -, -⟩ := split (T := T) hE (C := C)
    (conn_insert (conn_insert (conn_singleton c) (by simp) hbc) (by simp) hab)
    (by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega)
    (phi_zero fun f hf' hs => hf (by
      rw [← Finset.eq_of_subset_of_card_le hs (by rw [hc, T.card_face f hf'])]; exact hf'))
    (by
      intro v hv
      have e1 : ({b, c} : Finset (Fin n)).card = 2 := Finset.card_pair hbc.1
      have e2 : ({a, c} : Finset (Fin n)).card = 2 := Finset.card_pair hac.1
      have e3 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab.1
      rw [k_eq_card, hC]
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h1, hab, hab.symm, hbc, hbc.symm,
          hac, hac.symm, e1, e2, e3])
    (by
      intro v hv
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hv
      have n1 := hab.1
      have n2 := hbc.1
      have n3 := hac.1
      rcases hv with rfl | rfl | rfl
      · have : C.erase v = {b, c} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [n1.symm, n3.symm]
        rw [this]; exact pair_conn hE hn hbc
      · have : C.erase v = {a, c} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [n1, n2.symm]
        rw [this]; exact pair_conn hE hn hac
      · have : C.erase v = {a, b} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [n2, n3]
        rw [this]; exact pair_conn hE hn hab)
  have hl := low_two (T := T) A B hd
  have tA := triSide hE sA (by rw [yA, hc]) h4 (by omega)
  have tB := triSide hE sB (by rw [yB, hc]) h4 (by omega)
  have hs := Finset.card_union_of_disjoint hd
  rw [hU, Finset.card_compl, Fintype.card_fin, hc] at hs
  omega

theorem fourCycle_of_le (hE : EulerSides) (hn : 4 < n) (h4 : ∀ v, 4 ≤ T.deg v)
    (hz : (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2)
    (hn' : n + (Finset.univ.filter fun v => T.deg v = 4).card ≤ 15) {a b c d : Fin n} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a) (hac : a ≠ c) (hbd : b ≠ d)
    (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b d) :
    ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x d := by
  classical
  set C : Finset (Fin n) := {a, b, c, d} with hC
  have n1 := hab.1
  have n2 := hbc.1
  have n3 := hcd.1
  have n4 := hda.1
  have hc : C.card = 4 := by
    rw [hC, Finset.card_insert_of_notMem (by simp [n1, hac, n4.symm]),
      Finset.card_eq_three.2 ⟨b, c, d, n2, hbd, n3, rfl⟩]
  have h1 : ∀ x, ¬ T.Adj x x := fun x h => h.1 rfl
  have nca : ¬ T.Adj c a := fun h => nac h.symm
  have ndb : ¬ T.Adj d b := fun h => nbd h.symm
  obtain ⟨A, B, sA, sB, hd, hU, yA, yB, tA, tB⟩ := split (T := T) hE (C := C)
    (conn_insert (conn_insert (conn_insert (conn_singleton d) (by simp) hcd) (by simp) hbc)
      (by simp) hab)
    (by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega)
    (phi_zero fun f hf hs => by
      have hle := Finset.card_sdiff_add_card_eq_card hs
      rw [T.card_face f hf, hc] at hle
      -- `f` misses one corner, so it has two opposite ones
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (by omega : (C \ f).card = 1)
      have mem : ∀ x ∈ C, x ≠ z → x ∈ f := fun x hx hxz => by
        by_contra h
        have : x ∈ C \ f := Finset.mem_sdiff.2 ⟨hx, h⟩
        rw [hz, Finset.mem_singleton] at this; exact hxz this
      by_cases hz1 : z = a ∨ z = c
      · refine nbd ⟨hbd, f, hf, mem b (by simp [hC]) ?_, mem d (by simp [hC]) ?_⟩
        · rintro rfl; rcases hz1 with h | h
          · exact n1 h.symm
          · exact n2 h
        · rintro rfl; rcases hz1 with h | h
          · exact n4 h
          · exact n3 h.symm
      · push Not at hz1
        exact nac ⟨hac, f, hf, mem a (by simp [hC]) hz1.1.symm, mem c (by simp [hC]) hz1.2.symm⟩)
    (by
      intro v hv
      have e1 : ({b, d} : Finset (Fin n)).card = 2 := Finset.card_pair hbd
      have e2 : ({a, c} : Finset (Fin n)).card = 2 := Finset.card_pair hac
      rw [k_eq_card, hC]
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h1, hab, hab.symm, hbc, hbc.symm,
          hcd, hcd.symm, hda, hda.symm, nac, nca, nbd, ndb, e1, e2])
    (by
      intro v hv
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · have : C.erase v = {b, c, d} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl | rfl) <;> simp [n1.symm, hac.symm, n4]
        rw [this]; exact path_conn hE hn hbc hcd hbd nbd
      · have : C.erase v = {c, d, a} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl | rfl) <;> simp [n2.symm, hbd.symm, n1]
        rw [this]; exact path_conn hE hn hcd hda hac.symm nca
      · have : C.erase v = {d, a, b} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl | rfl) <;> simp [n3.symm, hac, n2]
        rw [this]; exact path_conn hE hn hda hab hbd.symm ndb
      · have : C.erase v = {a, b, c} := by
          ext x; simp only [hC, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl | rfl) <;> simp [n4.symm, hbd, n3]
        rw [this]; exact path_conn hE hn hab hbc hac nac)
  have hl := low_two (T := T) A B hd
  have hs := Finset.card_union_of_disjoint hd
  rw [hU, Finset.card_compl, Fintype.card_fin, hc] at hs
  have fin : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = C.card → (∀ v ∈ C, 0 < T.k A v) →
      A.card = 1 → ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x d := by
    intro A sA yA tA h
    have hs := single hE sA h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    have adj : ∀ v ∈ C, T.Adj x v := fun v hv => by
      obtain ⟨y, hy, hvy⟩ := T.k_pos.1 (tA v hv)
      rw [Finset.mem_singleton] at hy; exact hy ▸ hvy.symm
    rw [Finset.sum_singleton, yA, hc] at hs
    exact ⟨x, hs, adj a (by simp [hC]), adj b (by simp [hC]), adj c (by simp [hC]),
      adj d (by simp [hC])⟩
  by_cases zA : (T.low B).card = 2
  · have := quadHigh hE sA (by rw [yA, hc]) h4 (by omega)
    have : (T.low B).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  by_cases zB : (T.low A).card = 2
  · have := quadHigh hE sB (by rw [yB, hc]) h4 (by omega)
    have : (T.low A).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  rcases quadSide hE sA (by rw [yA, hc]) h4 (by omega) with h | h
  · exact fin A sA yA tA h
  rcases quadSide hE sB (by rw [yB, hc]) h4 (by omega) with h' | h'
  · exact fin B sB yB tB h'
  omega

end KeplerHand.SphereTri

namespace KeplerHand
open SphereTri

theorem noSep : NoSep := fun _ _ hn h4 hz _ _ _ hab hbc hac =>
  noSep_of_le eulerSides (by omega) (by omega) h4 hz hab hbc hac

theorem noSepTriangle : NoSepTriangle := fun _ _ hn h4 hz _ _ _ hab hbc hac =>
  noSep_of_le eulerSides (by omega) (by omega) h4 hz hab hbc hac

theorem fourCycle : FourCycle := fun _ _ hn h4 hz _ _ _ _ hab hbc hcd hda hac hbd nac nbd =>
  fourCycle_of_le eulerSides (by omega) h4 (by omega) (by omega) hab hbc hcd hda hac hbd nac nbd

/-- The same for twelve or thirteen vertices, at most two of degree four. -/
theorem fourCycle_two {n : ℕ} (T : SphereTri n) (hn : n = 12 ∨ n = 13) (h4 : ∀ v, 4 ≤ T.deg v)
    (hz : (Finset.univ.filter fun v => T.deg v = 4).card ≤ 2) {a b c d : Fin n}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a) (hac : a ≠ c)
    (hbd : b ≠ d) (nac : ¬ T.Adj a c) (nbd : ¬ T.Adj b d) :
    ∃ x, T.deg x = 4 ∧ T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ T.Adj x d :=
  fourCycle_of_le eulerSides (by omega) h4 hz (by omega) hab hbc hcd hda hac hbd nac nbd

theorem sevenDisk : SevenDisk := fun _ _ _ h h7 h5 => by
  have := sevenDisk_of eulerSides h (Or.inr h7) h5
  omega

/-- The same with six internal vertices. -/
theorem sixDisk {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (h : T.Side S) (h6 : S.card = 6)
    (h5 : ∀ v ∈ S, 5 ≤ T.deg v) : T.facesMeet S 1 ≠ 3 ∧ T.facesMeet S 1 ≠ 4 := by
  have := sevenDisk_of eulerSides h (Or.inl h6) h5
  omega

end KeplerHand

