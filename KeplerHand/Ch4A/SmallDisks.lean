module

public import KeplerHand.Graph.Rim
public import KeplerHand.Contracts.Ch4A

/-! Chapter 4, "Small disks" (`High13.tex`): at excess four a separating triangle cuts off a
single vertex of degree three.

A side `S` of the triangle has `r = S.card` internal vertices, `t = T.edgesIn S` internal edges and
exterior walk of length `l = T.facesMeet S 2` with `m = (T.rim S).card` distinct vertices.
`dfc T S` is the internal deficit `δ`.
* `Side.rim_cycle`, `Side.three_le_rim`: the vertices of the exterior walk carry at least `m` edges,
  so `3 ≤ m`, unless there are fewer than three internal vertices.
* `Side.seven`: (F7), with the exact number of edges off the walk in place of the binomial.
* `small_side`: two or three vertices need deficit three, four need deficit two.
* `large_side`: the excluded cases with five to eight vertices.
* `sepThree_of_excess_four`, `excessFourSepThree`: the statement. No hypotheses. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {S : Finset (Fin n)}

/-- the deficit `δ` of a set of vertices -/
def dfc (T : SphereTri n) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, (5 - T.deg v)

theorem dfc_mono {A B : Finset (Fin n)} (h : A ⊆ B) : T.dfc A ≤ T.dfc B :=
  sum_le_sum_of_subset h
theorem five_le (T : SphereTri n) (A : Finset (Fin n)) : 5 * A.card ≤ ∑ v ∈ A, T.deg v + T.dfc A := by
  unfold dfc
  rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun v _ => by omega

theorem edges_eq (S : Finset (Fin n)) : 2 * T.edgesIn S = ∑ v ∈ S, T.k S v := by
  rw [two_edges, sum_k]
theorem edges_le (S : Finset (Fin n)) : 2 * T.edgesIn S ≤ S.card * (S.card - 1) := by
  rw [edges_eq, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun v hv => k_le_pred hv

theorem inner_nbr {v w : Fin n} (hv : v ∈ S \ T.rim S) (h : T.Adj v w) : w ∈ S := by
  by_contra hw
  rw [mem_sdiff] at hv
  exact hv.2 (mem_rim.2 ⟨hv.1, w, hw, h⟩)

/-- the complement of the vertices off the walk is connected -/
theorem Side.conn_off (h : T.Side S) : T.Conn (S \ T.rim S)ᶜ := by
  have : (S \ T.rim S)ᶜ = Sᶜ ∪ T.rim S := by
    ext x
    have : x ∈ T.rim S → x ∈ S := fun h => rim_sub S h
    simp only [mem_compl, mem_sdiff, mem_union]; tauto
  rw [this]
  refine h.2.union fun C hC ⟨c, hc⟩ _ => ⟨c, hc, ?_⟩
  obtain ⟨_, w, hw, hcw⟩ := mem_rim.1 (hC hc)
  exact ⟨w, by simpa using hw, hcw⟩

/-- If some vertex is off the exterior walk, its vertices carry at least `m` edges. -/
theorem Side.rim_cycle (h : T.Side S) (h0 : (S \ T.rim S).Nonempty) :
    2 * (T.rim S).card ≤ ∑ v ∈ T.rim S, T.k (T.rim S) v := by
  have hchi : T.chi S = T.chi (T.rim S) + T.chi (S \ T.rim S) := by
    refine chi_add disjoint_sdiff (union_sdiff_of_subset (rim_sub S)) fun f hf => ?_
    rcases (f ∩ (S \ T.rim S)).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact .inl h
    · rw [mem_inter] at hv
      refine .inr fun w hw => ?_
      by_cases e : v = w
      · subst e; exact (mem_sdiff.1 hv.2).1
      · exact inner_nbr hv.2 (adj_of_face hf hv.1 hw e)
  have h1 := chi_ge eulerSides h0 h.conn_off
  have h2 := h.chi eulerSides
  have h3 := T.sum_k (T.rim S)
  have h4 : T.chi (T.rim S) = 2 * ((T.rim S).card : ℤ) - T.facesMeet (T.rim S) 2
      - T.facesMeet (T.rim S) 3 := rfl
  omega

theorem Side.rim_nonempty (h : T.Side S) : (T.rim S).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := T.exists_out h.1.1 h.2.1
  exact ⟨a, mem_rim.2 ⟨ha, b, hb, hab⟩⟩

theorem Side.three_le_rim (h : T.Side S) (h3 : 3 ≤ S.card) : 3 ≤ (T.rim S).card := by
  have hc : (S \ T.rim S).card + (T.rim S).card = S.card := card_sdiff_add_card_eq_card (rim_sub S)
  rcases (S \ T.rim S).eq_empty_or_nonempty with h0 | h0
  · rw [h0] at hc; simp at hc; omega
  have h1 := h.rim_cycle h0
  have h2 := edges_le (T := T) (T.rim S)
  rw [edges_eq] at h2
  have h4 := card_pos.2 h.rim_nonempty
  by_contra hcon
  have h5 : (T.rim S).card ≤ 2 := by omega
  interval_cases (T.rim S).card <;> omega

/-- (F7), sharp form: `m + ∑ d ≤ t + t'`, the sum over the vertices off the walk and `t'` the number of
edges among them. -/
theorem Side.seven (h : T.Side S) (h0 : (S \ T.rim S).Nonempty) :
    (T.rim S).card + ∑ v ∈ S \ T.rim S, T.deg v ≤ T.edgesIn S + T.edgesIn (S \ T.rim S) := by
  have hd : Disjoint (T.rim S) (S \ T.rim S) := disjoint_sdiff
  have hU : T.rim S ∪ (S \ T.rim S) = S := union_sdiff_of_subset (rim_sub S)
  have h4 := h.rim_cycle h0
  have h5 := sum_k_split (T := T) hd hU
  have h6 : ∑ v ∈ S \ T.rim S, T.deg v = ∑ v ∈ S \ T.rim S, T.k (T.rim S) v
      + ∑ v ∈ S \ T.rim S, T.k (S \ T.rim S) v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← T.k_union _ _ _ hd, hU, ← T.k_compl S v,
      T.k_zero.2 fun a ha hva => (mem_compl.1 ha) (inner_nbr hv hva)]
    rfl
  have h7 := edges_eq (T := T) S
  have h8 := edges_eq (T := T) (S \ T.rim S)
  omega

/-- A side of a triangle with two to four vertices: `t ≤ C(r,2)`. -/
theorem small_side (h : T.Side S) (hy : T.facesMeet S 1 = 3) :
    (S.card = 2 → 3 ≤ T.dfc S) ∧ (S.card = 3 → 3 ≤ T.dfc S) ∧ (S.card = 4 → 2 ≤ T.dfc S) := by
  have h1 := h.count eulerSides
  have h2 := h.edges eulerSides
  have h3 := edges_le (T := T) S
  have h4 := edges_eq (T := T) S
  have h5 := T.five_le S
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h1 h2 h3 h5 <;> omega

/-- Five vertices off a walk cannot form a complete graph. -/
theorem Side.not_complete (h : T.Side S) (h5 : (S \ T.rim S).card = 5) :
    T.edgesIn (S \ T.rim S) < 10 := by
  by_contra hcon
  have hne : (S \ T.rim S).Nonempty := card_pos.1 (by omega)
  have hc := h.conn_off
  generalize S \ T.rim S = D at h5 hcon hne hc
  have h1 := chi_ge eulerSides hne hc
  have h2 := T.two_edges D
  have e : T.chi D = 2 * (D.card : ℤ) - T.facesMeet D 2 - T.facesMeet D 3 := rfl
  have h3 : T.chi D = 2 := by omega
  have hD : T.Side D := ⟨conn_of_chi eulerSides hne hc h3, hc⟩
  have h4 := hD.three_le_rim (by omega)
  have h6 := SphereTri.rimLe n T D hD (by omega)
  omega

/-- A side of a triangle with five to eight vertices and small deficit. -/
theorem large_side (h : T.Side S) (hy : T.facesMeet S 1 = 3) :
    (S.card = 5 → 2 ≤ T.dfc S) ∧ (S.card = 6 → 2 ≤ T.dfc S) ∧ (S.card = 7 → 1 ≤ T.dfc S) ∧
      (S.card = 8 → 1 ≤ T.dfc S) := by
  have key : 5 ≤ S.card → S.card ≤ 8 → (S.card ≤ 6 → T.dfc S ≤ 1) → (7 ≤ S.card → T.dfc S = 0) →
      False := by
    intro a1 a2 a3 a4
    have h1 := h.count eulerSides
    have h2 := h.edges eulerSides
    have h4 := edges_eq (T := T) S
    have h5 := T.five_le S
    have m1 := h.three_le_rim (by omega)
    have m2 := SphereTri.rimLe n T S h (by omega)
    have hc : (S \ T.rim S).card + (T.rim S).card = S.card :=
      card_sdiff_add_card_eq_card (rim_sub S)
    have h0 : (S \ T.rim S).Nonempty := card_pos.1 (by omega)
    have h7 := h.seven h0
    have h8 := T.five_le (S \ T.rim S)
    have h9 := dfc_mono (T := T) (sdiff_subset (s := S) (t := T.rim S))
    have h10 := edges_le (T := T) (S \ T.rim S)
    have h11 := h.not_complete
    generalize (S \ T.rim S).card = o at *
    generalize S.card = r at *
    have : o ≤ 5 := by omega
    interval_cases o <;> omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> by_contra hcon <;>
    exact key (by omega) (by omega) (by omega) (by omega)

theorem card_three_faces {a b c : Fin n} (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c)
    (hf : ({a, b, c} : Finset (Fin n)) ∉ T.faces) : T.IsHole {a, b, c} := by
  classical
  have two : ∀ {x y z : Fin n}, T.Adj x y → T.Adj x z → y ≠ z → T.k {x, y, z} x = 2 := by
    intro x y z h1 h2 h3
    rw [k_eq_card, ← card_pair h3]
    congr 1; ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact absurd rfl h'.1
      · exact h
    · rintro (rfl | rfl)
      exacts [⟨by simp, h1⟩, ⟨by simp, h2⟩]
  refine ⟨?_, ⟨⟨a, by simp⟩, ?_⟩, hf⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact two hab hac hbc.1
    · rw [insert_comm]; exact two hab.symm hbc hac.1
    · rw [pair_comm, insert_comm]; exact two hac.symm hbc.symm hab.1
  · intro C hC ⟨x, hx⟩ hcl
    refine Subset.antisymm hC fun y hy => ?_
    by_cases e : x = y
    · exact e ▸ hx
    refine hcl x hx y hy ?_
    have hx' := hC hx
    simp only [mem_insert, mem_singleton] at hx' hy
    rcases hx' with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl e | exact hab | exact hbc | exact hac | exact hab.symm
            | exact hbc.symm | exact hac.symm

/-- the arithmetic of the four cases `r = 2, 3, 4, 5` -/
theorem split_ten {r r' δ δ' : ℕ} (hr : r + r' = 10) (h0 : 0 < r) (h0' : 0 < r') (h1 : r ≠ 1)
    (h1' : r' ≠ 1) (hδ : δ + δ' ≤ 3)
    (s : (r = 2 → 3 ≤ δ) ∧ (r = 3 → 3 ≤ δ) ∧ (r = 4 → 2 ≤ δ))
    (s' : (r' = 2 → 3 ≤ δ') ∧ (r' = 3 → 3 ≤ δ') ∧ (r' = 4 → 2 ≤ δ'))
    (l : (r = 5 → 2 ≤ δ) ∧ (r = 6 → 2 ≤ δ) ∧ (r = 7 → 1 ≤ δ) ∧ (r = 8 → 1 ≤ δ))
    (l' : (r' = 5 → 2 ≤ δ') ∧ (r' = 6 → 2 ≤ δ') ∧ (r' = 7 → 1 ≤ δ') ∧ (r' = 8 → 1 ≤ δ')) :
    False := by
  have : r ≤ 9 := by omega
  interval_cases r <;> omega

/-- a side with one internal vertex -/
theorem Side.one (h : T.Side S) (hy : T.facesMeet S 1 = 3) (h1 : S.card = 1) :
    ∃ t, S = {t} ∧ T.deg t = 3 := by
  obtain ⟨t, rfl⟩ := card_eq_one.1 h1
  have e1 := h.count eulerSides
  have e2 := h.edges eulerSides
  have e3 : ∑ v ∈ ({t} : Finset (Fin n)), T.k {t} v = 0 := by
    rw [sum_singleton]; have := k_le_pred (T := T) (mem_singleton_self t); simpa using this
  rw [sum_singleton, card_singleton] at e1
  rw [card_singleton] at e2
  exact ⟨t, rfl, by omega⟩

/-- "Any separating triangle must cut off a single vertex of degree three", for `H = 4`. -/
theorem sepThree_of_excess_four (h13 : n = 13) (hT : T.excess = 4) {a b c : Fin n}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) :
    ({a, b, c} : Finset (Fin n)) ∈ T.faces ∨
      ∃ t, T.deg t = 3 ∧ T.Adj t a ∧ T.Adj t b ∧ T.Adj t c := by
  by_cases hf : ({a, b, c} : Finset (Fin n)) ∈ T.faces
  · exact .inl hf
  right
  by_contra hno
  have hC := card_three_faces hab hbc hac hf
  have hC3 : ({a, b, c} : Finset (Fin n)).card = 3 := card_eq_three.2 ⟨a, b, c, hab.1, hac.1, hbc.1, rfl⟩
  have ha : a ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
  obtain ⟨S, S', hS, hS', hd, hU, -, y, y', hsee⟩ := SphereTri.holeSides n T _ hC
  rw [hC3] at y y'
  have hcard : S.card + S'.card = 10 := by
    rw [← card_union_of_disjoint hd, hU, card_compl, hC3, Fintype.card_fin, h13]
  have hdef : T.dfc S + T.dfc S' ≤ 3 := by
    have h1 := T.excess_add
    have h2 : T.dfc S + T.dfc S' ≤ T.dfc univ := by
      have : T.dfc S + T.dfc S' = T.dfc (S ∪ S') := (sum_union hd).symm
      rw [this]; exact dfc_mono (subset_univ _)
    have h3 : T.dfc univ = ∑ v, (5 - T.deg v) := rfl
    omega
  generalize ({a, b, c} : Finset (Fin n)) = C at ha hb hc hsee
  have one : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 →
      (∀ c' ∈ C, ∃ x ∈ A, T.Adj c' x) → A.card ≠ 1 := by
    intro A hA hy hs h1
    obtain ⟨t, rfl, ht⟩ := hA.one hy h1
    have adj : ∀ c' ∈ C, T.Adj t c' := fun c' hc' => by
      obtain ⟨x, hx, h⟩ := hs c' hc'
      rw [mem_singleton] at hx; subst hx; exact h.symm
    exact hno ⟨t, ht, adj a ha, adj b hb, adj c hc⟩
  exact split_ten hcard (card_pos.2 hS.1.1) (card_pos.2 hS'.1.1)
    (one S hS y fun c' h => (hsee c' h).1) (one S' hS' y' fun c' h => (hsee c' h).2) hdef
    (small_side hS y) (small_side hS' y') (large_side hS y) (large_side hS' y')

end SphereTri

theorem excessFourSepThree : ExcessFourSepThree := fun _ hT _ _ _ hab hbc hac =>
  SphereTri.sepThree_of_excess_four rfl hT hab hbc hac

end KeplerHand
