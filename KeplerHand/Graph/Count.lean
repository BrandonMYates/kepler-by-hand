module

public import KeplerHand.Contracts.Disk
public import KeplerHand.Ch2Sum.Links
public import KeplerHand.Graph.Basic

/-! Chapter 2, Appendix A: counts for a set `S` of vertices and its complement.

`k S v` is the number of neighbors of `v` in `S`, `q S v` the number of faces at `v` with both other
corners in `S`, and `w S v = k - q` the number of arcs that `S` cuts out of the link of `v`.
A side of a cycle is a connected set with connected complement. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} (T : SphereTri n)

theorem Adj.symm {T : SphereTri n} {a b : Fin n} (h : T.Adj a b) : T.Adj b a :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩

noncomputable def k (S : Finset (Fin n)) (v : Fin n) : ℕ := Ch2.nbrs T (· ∈ S) v
noncomputable def q (S : Finset (Fin n)) (v : Fin n) : ℕ := Ch2.pairs T (· ∈ S) v
noncomputable def w (S : Finset (Fin n)) (v : Fin n) : ℕ := T.k S v - T.q S v

variable (S A B : Finset (Fin n)) (v : Fin n)

theorem k_eq_card [DecidablePred (T.Adj v)] : T.k S v = (S.filter fun a => T.Adj v a).card := by
  classical
  unfold k Ch2.nbrs
  congr 1; ext a; simp [and_comm]

theorem q_le_k : T.q S v ≤ T.k S v := Ch2.pairs_le T _ v
theorem k_le_deg : T.k S v ≤ T.deg v := Ch2.nbrs_le T _ v
theorem k_eq : T.k S v = T.q S v + T.w S v := by have := T.q_le_k S v; unfold w; omega
theorem one_le_w (h0 : 0 < T.k S v) (h1 : T.k S v < T.deg v) : 1 ≤ T.w S v := by
  have := Ch2.pairs_lt T (· ∈ S) v h0 h1
  have : T.q S v + 1 ≤ T.k S v := this
  unfold w; omega

theorem k_univ : T.k Finset.univ v = T.deg v := by
  rw [← Ch2.nbrs_true]; unfold k; congr 1; funext a; simp

theorem k_union (h : Disjoint A B) : T.k (A ∪ B) v = T.k A v + T.k B v := by
  classical
  rw [k_eq_card, k_eq_card, k_eq_card, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem k_mono (h : A ⊆ B) : T.k A v ≤ T.k B v := by
  classical
  rw [k_eq_card, k_eq_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem k_compl : T.k S v + T.k Sᶜ v = T.deg v := by
  rw [← k_union _ _ _ _ disjoint_compl_right, Finset.union_compl, k_univ]

theorem k_pos {S v} : 0 < T.k S v ↔ ∃ a ∈ S, T.Adj v a := by
  classical
  rw [k_eq_card, Finset.card_pos]
  simp [Finset.Nonempty]

theorem k_zero {S v} : T.k S v = 0 ↔ ∀ a ∈ S, ¬ T.Adj v a := by
  have := T.k_pos (S := S) (v := v)
  constructor
  · intro h a ha hva; have := this.2 ⟨a, ha, hva⟩; omega
  · intro h; by_contra h0
    obtain ⟨a, ha, hva⟩ := this.1 (by omega); exact h a ha hva

/-- the sum of degrees into `B` over `A` is symmetric -/
theorem sum_k_comm : ∑ v ∈ A, T.k B v = ∑ v ∈ B, T.k A v := by
  classical
  simp_rw [k_eq_card, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

/-- faces at `v` with exactly `j` corners in `S` -/
def cnt (S : Finset (Fin n)) (j : ℕ) (v : Fin n) : ℕ :=
  (T.faces.filter fun f => v ∈ f ∧ (f ∩ S).card = j).card

theorem sum_cnt (j : ℕ) : ∑ v ∈ S, T.cnt S j v = j * T.facesMeet S j := by
  unfold cnt facesMeet
  simp_rw [Finset.card_filter _ T.faces]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.card_filter]
  by_cases h : (f ∩ S).card = j
  · simp only [h, and_true, ite_true, mul_one]
    rw [← h]; congr 1; ext x; simp [and_comm]
  · simp [h]

theorem inter_triple {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) :
    (({v, a, b} : Finset (Fin n)) ∩ S).card
      = (if v ∈ S then 1 else 0) + ((if a ∈ S then 1 else 0) + if b ∈ S then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_insert (by simp [hva, hvb]),
    Finset.sum_pair hab]

theorem cnt_three (hv : v ∈ S) : T.cnt S 3 v = T.q S v := by
  classical
  unfold cnt q Ch2.pairs
  congr 1; ext f
  simp only [Finset.mem_filter]
  refine and_congr_right fun hf => and_congr_right fun hvf => ?_
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hvf
  rw [inter_triple S h1 h2 h3]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hv, ha, hb, h1.symm, h2.symm]

/-- mixed faces at `v` -/
theorem mixed_eq (j : ℕ) (hj : ∀ a b, v ≠ a → v ≠ b → a ≠ b → {v, a, b} ∈ T.faces →
    ((({v, a, b} : Finset (Fin n)) ∩ S).card = j ↔ ¬ (a ∈ S ↔ b ∈ S))) :
    T.cnt S j v = 2 * T.w S v := by
  classical
  have h := Ch2.count_split T (· ∈ S) v
  have hk := T.k_eq S v
  unfold k q at hk
  have e : T.cnt S j v + 2 * Ch2.pairs T (· ∈ S) v = 2 * Ch2.nbrs T (· ∈ S) v := by
    rw [← h]; congr 1; unfold cnt; congr 1; ext f
    simp only [Finset.mem_filter]
    refine and_congr_right fun hf => and_congr_right fun hvf => ?_
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hvf
    rw [hj a b h1 h2 h3 hf]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, h1.symm, h2.symm]
  omega

theorem cnt_two (hv : v ∈ S) : T.cnt S 2 v = 2 * T.w S v := by
  refine T.mixed_eq S v 2 fun a b h1 h2 h3 _ => ?_
  rw [inter_triple S h1 h2 h3]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hv, ha, hb]

theorem cnt_out (hv : v ∉ S) : T.cnt S 1 v = 2 * T.w S v := by
  refine T.mixed_eq S v 1 fun a b h1 h2 h3 _ => ?_
  rw [inter_triple S h1 h2 h3]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hv, ha, hb]

theorem cnt_one (hv : v ∈ S) : T.cnt S 1 v = T.q Sᶜ v := by
  classical
  unfold cnt q Ch2.pairs
  congr 1; ext f
  simp only [Finset.mem_filter]
  refine and_congr_right fun hf => and_congr_right fun hvf => ?_
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hvf
  rw [inter_triple S h1 h2 h3]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hv, ha, hb, h1.symm, h2.symm]

/-- the arcs of `S` and of its complement alternate in the link -/
theorem w_compl : T.w Sᶜ v = T.w S v := by
  have e : ∀ i j, i + j = 3 → T.cnt Sᶜ i v = T.cnt S j v := by
    intro i j hij
    unfold cnt; congr 1
    refine Finset.filter_congr fun f hf => and_congr_right fun _ => ?_
    have : (f ∩ S).card + (f ∩ Sᶜ).card = 3 := by
      rw [← T.card_face f hf, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)
    omega
  by_cases hv : v ∈ S
  · have a := T.cnt_two S v hv
    have b := T.cnt_out Sᶜ v (by simpa using hv)
    have := e 1 2 rfl; omega
  · have a := T.cnt_out S v hv
    have b := T.cnt_two Sᶜ v (by simpa using hv)
    have := e 2 1 rfl; omega

/-! ### Sums over a set -/

/-- `x`: faces with two corners in `S`, the length of the exterior walk -/
theorem x_eq : T.facesMeet S 2 = ∑ v ∈ S, T.w S v := by
  have h := T.sum_cnt S 2
  rw [Finset.sum_congr rfl fun v hv => T.cnt_two S v hv, ← Finset.mul_sum] at h
  omega
theorem phi_eq : 3 * T.facesMeet S 3 = ∑ v ∈ S, T.q S v := by
  rw [← T.sum_cnt S 3]; exact Finset.sum_congr rfl fun v hv => T.cnt_three S v hv
theorem y_eq : T.facesMeet S 1 = ∑ v ∈ S, T.q Sᶜ v := by
  have h := T.sum_cnt S 1
  rw [Finset.sum_congr rfl fun v hv => T.cnt_one S v hv, one_mul] at h
  exact h.symm

theorem inter_card_le {f} (hf : f ∈ T.faces) : (f ∩ S).card + (f ∩ Sᶜ).card = 3 := by
  rw [← T.card_face f hf, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
    Finset.union_compl, Finset.inter_univ]
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)

theorem meet_compl {i j : ℕ} (h : i + j = 3) : T.facesMeet Sᶜ i = T.facesMeet S j := by
  unfold facesMeet; congr 1
  refine Finset.filter_congr fun f hf => ?_
  have := T.inter_card_le S hf; omega

theorem y_eq' : T.facesMeet S 1 = ∑ v ∈ Sᶜ, T.w S v := by
  rw [← T.meet_compl S (i := 2) (j := 1) rfl, x_eq]
  exact Finset.sum_congr rfl fun v _ => T.w_compl S v

theorem meet_total : T.facesMeet S 0 + T.facesMeet S 1 + T.facesMeet S 2 + T.facesMeet S 3
    + 4 = 2 * n := by
  rw [← T.card_faces]
  have : T.faces.card = ∑ j ∈ Finset.range 4, T.facesMeet S j :=
    Finset.card_eq_sum_card_fiberwise fun f hf => by
      have := T.inter_card_le S hf
      simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [this]; simp [Finset.sum_range_succ]

theorem sum_k : ∑ v ∈ S, T.k S v = T.facesMeet S 2 + 3 * T.facesMeet S 3 := by
  rw [phi_eq, x_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [k_eq]; ring

theorem sum_deg_side : ∑ v ∈ S, T.deg v
    = T.facesMeet S 1 + 2 * T.facesMeet S 2 + 3 * T.facesMeet S 3 := by
  have : ∀ v ∈ S, T.deg v = T.k S v + (T.q Sᶜ v + T.w S v) := by
    intro v _; rw [← T.k_compl S v, T.k_eq Sᶜ, w_compl]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_k, ← y_eq,
    ← x_eq]; ring

theorem two_edges : 2 * T.edgesIn S = T.facesMeet S 2 + 3 * T.facesMeet S 3 := by
  classical
  have h1 : ∑ e ∈ (S.powersetCard 2).filter (fun e => ∃ f ∈ T.faces, e ⊆ f),
      (T.faces.filter (e ⊆ ·)).card = 2 * T.edgesIn S := by
    rw [Finset.sum_congr rfl (g := fun _ => 2)]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    · intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨⟨_, h2⟩, f, hf, hef⟩ := he
      exact T.edge_two f hf e hef h2
  have h2 : ∑ e ∈ (S.powersetCard 2).filter (fun e => ∃ f ∈ T.faces, e ⊆ f),
      (T.faces.filter (e ⊆ ·)).card = ∑ f ∈ T.faces, (f ∩ S).card.choose 2 := by
    simp_rw [Finset.card_filter _ T.faces]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, _⟩, c⟩; exact ⟨⟨c, a⟩, b⟩
    · rintro ⟨⟨c, a⟩, b⟩; exact ⟨⟨⟨a, b⟩, f, hf, c⟩, c⟩
  have h3 : ∑ f ∈ T.faces, (f ∩ S).card.choose 2
      = ∑ f ∈ T.faces, ((if (f ∩ S).card = 2 then 1 else 0)
        + 3 * if (f ∩ S).card = 3 then 1 else 0) := by
    refine Finset.sum_congr rfl fun f hf => ?_
    have := T.inter_card_le S hf
    have : (f ∩ S).card ≤ 3 := by omega
    interval_cases (f ∩ S).card <;> simp [Nat.choose]
  rw [← h1, h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
    ← Finset.card_filter]
  rfl

/-! ### Connected sets -/

/-- `S` induces a connected graph: no proper nonempty part is closed under adjacency. -/
def Conn (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ C ⊆ S, C.Nonempty → (∀ a ∈ C, ∀ b ∈ S, T.Adj a b → b ∈ C) → C = S

theorem comps_pos (h : S.Nonempty) : 1 ≤ T.comps S := by
  obtain ⟨a, ha⟩ := h
  have : Nonempty (T.graph.induce (S : Set (Fin n))).ConnectedComponent :=
    ⟨SimpleGraph.connectedComponentMk _ ⟨a, ha⟩⟩
  exact Nat.card_pos

theorem conn_iff : T.Conn S ↔ T.comps S = 1 := by
  classical
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    unfold comps
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨SimpleGraph.connectedComponentMk _ ⟨a, ha⟩⟩⟩
    have key : ∀ x : (T.graph.induce (S : Set (Fin n))).ConnectedComponent,
        x = SimpleGraph.connectedComponentMk _ ⟨a, ha⟩ := by
      intro x
      obtain ⟨⟨b, hb⟩, rfl⟩ := x.exists_rep
      have := h (S.filter fun z => ∃ hz : z ∈ S,
        (T.graph.induce (S : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨z, hz⟩)
        (Finset.filter_subset _ _) ⟨a, Finset.mem_filter.2 ⟨ha, ha, .refl _⟩⟩ (by
          intro c hc d hd hcd
          rw [Finset.mem_filter] at hc ⊢
          obtain ⟨_, hz, hr⟩ := hc
          refine ⟨hd, hd, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
          exact hcd)
      have hb' : b ∈ S := hb
      rw [← this, Finset.mem_filter] at hb'
      obtain ⟨_, _, hr⟩ := hb'
      exact (SimpleGraph.ConnectedComponent.eq.2 hr).symm
    rw [key x, key y]
  · intro h
    unfold comps at h
    rw [Nat.card_eq_one_iff_unique] at h
    obtain ⟨hs, ⟨x⟩⟩ := h
    obtain ⟨⟨a, ha⟩, rfl⟩ := x.exists_rep
    refine ⟨⟨a, ha⟩, fun C hC hne hcl => Finset.Subset.antisymm hC fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hne
    have hr := SimpleGraph.ConnectedComponent.eq.1 (hs.elim
      (SimpleGraph.connectedComponentMk (T.graph.induce (S : Set (Fin n))) ⟨c, hC hc⟩)
      (SimpleGraph.connectedComponentMk _ ⟨b, hb⟩))
    obtain ⟨p⟩ := hr
    have key : ∀ x y : (S : Set (Fin n)),
        (T.graph.induce (S : Set (Fin n))).Walk x y → x.1 ∈ C → y.1 ∈ C := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (hcl _ hx _ (Subtype.prop _) h)
    exact key _ _ p hc

/-- a component: a connected closed part -/
theorem exists_comp (h : S.Nonempty) : ∃ C ⊆ S, T.Conn C ∧
    ∀ a ∈ C, ∀ b ∈ S, T.Adj a b → b ∈ C := by
  classical
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
    (S.powerset.filter fun C => C.Nonempty ∧ ∀ a ∈ C, ∀ b ∈ S, T.Adj a b → b ∈ C) Finset.card
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset_self S, h, fun _ _ _ hb _ => hb⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC hmin
  refine ⟨C, hC.1, ⟨hC.2.1, fun D hD hne hcl => ?_⟩, hC.2.2⟩
  refine Finset.eq_of_subset_of_card_le hD (hmin D ⟨hD.trans hC.1, hne, ?_⟩)
  intro a ha b hb hab
  exact hcl a ha b (hC.2.2 a (hD ha) b hb hab) hab

theorem conn_univ : T.Conn Finset.univ ∨ n = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inr h
  left
  refine ⟨⟨⟨0, h⟩, Finset.mem_univ _⟩, fun C _ ⟨c, hc⟩ hcl => Finset.eq_univ_iff_forall.2 fun b => ?_⟩
  obtain ⟨p⟩ := T.conn.preconnected c b
  induction p with
  | nil => exact hc
  | cons h _ ih =>
    apply ih
    rw [SimpleGraph.fromRel_adj] at h
    refine hcl _ hc _ (Finset.mem_univ _) ⟨h.1, ?_⟩
    rcases h.2 with h | ⟨f, hf, h1, h2⟩
    · exact h
    · exact ⟨f, hf, h2, h1⟩

/-- a nonempty proper set has a neighbor outside -/
theorem exists_out {C : Finset (Fin n)} (h : C.Nonempty) (h' : Cᶜ.Nonempty) :
    ∃ a ∈ C, ∃ b ∉ C, T.Adj a b := by
  rcases T.conn_univ with hc | rfl
  · by_contra hn
    push Not at hn
    have := hc.2 C (Finset.subset_univ _) h fun a ha b _ hab => by
      by_contra hb; exact hn a ha b hb hab
    subst this; simp at h'
  · obtain ⟨a, _⟩ := h; exact a.elim0

/-- adding vertices each adjacent to a connected set keeps it connected -/
theorem Conn.union {T : SphereTri n} {A B : Finset (Fin n)} (hA : T.Conn A)
    (hB : ∀ C ⊆ B, C.Nonempty → (∀ a ∈ C, ∀ b ∈ B, T.Adj a b → b ∈ C) →
      ∃ a ∈ C, ∃ b ∈ A, T.Adj a b) : T.Conn (A ∪ B) := by
  classical
  refine ⟨hA.1.mono Finset.subset_union_left, fun C hC hne hcl => ?_⟩
  have key : ∀ D ⊆ A ∪ B, D.Nonempty → (∀ a ∈ D, ∀ b ∈ A ∪ B, T.Adj a b → b ∈ D) →
      (D ∩ A).Nonempty := by
    intro D hD ⟨d, hd⟩ hcl
    by_cases hdA : d ∈ A
    · exact ⟨d, Finset.mem_inter.2 ⟨hd, hdA⟩⟩
    have hdB : d ∈ B := (Finset.mem_union.1 (hD hd)).resolve_left hdA
    obtain ⟨a, ha, b, hb, hab⟩ := hB (D ∩ B) Finset.inter_subset_right
      ⟨d, Finset.mem_inter.2 ⟨hd, hdB⟩⟩ (fun a ha b hb hab => Finset.mem_inter.2
        ⟨hcl a (Finset.mem_inter.1 ha).1 b (Finset.mem_union_right _ hb) hab, hb⟩)
    exact ⟨b, Finset.mem_inter.2 ⟨hcl a (Finset.mem_inter.1 ha).1 b (Finset.mem_union_left _ hb) hab, hb⟩⟩
  have hCA : A ⊆ C := by
    have := hA.2 (C ∩ A) Finset.inter_subset_right (key C hC hne hcl) fun a ha b hb hab =>
      Finset.mem_inter.2 ⟨hcl a (Finset.mem_inter.1 ha).1 b (Finset.mem_union_left _ hb) hab, hb⟩
    rw [← this]; exact Finset.inter_subset_left
  by_contra hne'
  have hD : ((A ∪ B) \ C).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun h => hne' (Finset.Subset.antisymm hC h)
  obtain ⟨x, hx⟩ := key _ Finset.sdiff_subset hD fun a ha b hb hab => by
    rw [Finset.mem_sdiff] at ha ⊢
    exact ⟨hb, fun h => ha.2 (hcl b h a ha.1 hab.symm)⟩
  rw [Finset.mem_inter, Finset.mem_sdiff] at hx
  exact hx.1.2 (hCA hx.2)

/-! ### Euler's formula -/

/-- `2χ(S) = 2r - x - φ` -/
def chi (S : Finset (Fin n)) : ℤ := 2 * S.card - T.facesMeet S 2 - T.facesMeet S 3

theorem chi_compl : T.chi S + T.chi Sᶜ = 4 := by
  have h := T.meet_total S
  have a := T.meet_compl S (i := 2) (j := 1) rfl
  have b := T.meet_compl S (i := 3) (j := 0) rfl
  have c := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at c
  unfold chi; rw [a, b]; omega

variable {T S A B v}

theorem euler (hE : EulerSides) (h : S.Nonempty) (h' : Sᶜ.Nonempty) :
    T.chi S = 2 * (T.comps S + 1 - T.comps Sᶜ) := by
  have := hE n T S h h'
  have e := T.two_edges S
  unfold chi; omega

/-- a side: `S` and its complement connected -/
def Side (T : SphereTri n) (S : Finset (Fin n)) : Prop := T.Conn S ∧ T.Conn Sᶜ

theorem Side.compl (h : T.Side S) : T.Side Sᶜ := ⟨h.2, by rw [compl_compl]; exact h.1⟩
theorem Side.chi (hE : EulerSides) (h : T.Side S) : T.chi S = 2 := by
  rw [euler hE h.1.1 h.2.1, (T.conn_iff S).1 h.1, (T.conn_iff _).1 h.2]; norm_num
theorem chi_ge (hE : EulerSides) (h : S.Nonempty) (h' : T.Conn Sᶜ) : 2 ≤ T.chi S := by
  have := T.comps_pos S h
  rw [euler hE h h'.1, (T.conn_iff _).1 h']; omega
theorem conn_of_chi (hE : EulerSides) (h : S.Nonempty) (h' : T.Conn Sᶜ) (h2 : T.chi S = 2) :
    T.Conn S := by
  rw [euler hE h h'.1, (T.conn_iff _).1 h'] at h2
  rw [conn_iff]; omega

/-- the complement of a connected set with `χ = 1` is connected -/
theorem conn_compl (hE : EulerSides) (h : T.Conn S) (h' : Sᶜ.Nonempty) (h2 : T.chi S = 2) :
    T.Conn Sᶜ := by
  rw [euler hE h.1 h', (T.conn_iff _).1 h] at h2
  rw [conn_iff]; omega

/-- (A1): `x = y + r - 6 + δ - η` in the form `x + ∑ d + 6 = y + 6r`. -/
theorem Side.count (hE : EulerSides) (h : T.Side S) :
    T.facesMeet S 2 + ∑ v ∈ S, T.deg v + 6 = T.facesMeet S 1 + 6 * S.card := by
  have := h.chi hE
  have e := T.sum_deg_side S
  unfold SphereTri.chi at this; omega
/-- `t = 3r - 3 - x`, as a sum of internal degrees -/
theorem Side.edges (hE : EulerSides) (h : T.Side S) :
    ∑ v ∈ S, T.k S v + 2 * T.facesMeet S 2 + 6 = 6 * S.card := by
  have := h.chi hE
  have e := T.sum_k S
  unfold SphereTri.chi at this; omega

end KeplerHand.SphereTri
