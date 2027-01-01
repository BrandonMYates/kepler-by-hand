module

public import KeplerHand.Ch4A.SmallDisks
public import KeplerHand.Contracts.Ch4AText

/-! Chapter 4, "Small disks" (`High13.tex`): the second case of the printed statement, excess five
without vertices of degree three and with at most one vertex of degree seven. No triangle separates.
The bullets of the paper are `r = 2` (`two_five`), `r = 3` (`small_side`, `seven_five`), `r = 4` (`four_five`,
`large_side`) and `r = 5` (`five_five`). Notation as in `SmallDisks.lean`; `exc T S` is `η`. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {S : Finset (Fin n)}

/-- the excess `η` of a set of vertices -/
def exc (T : SphereTri n) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, (T.deg v - 5)

theorem deg_dfc (T : SphereTri n) (A : Finset (Fin n)) :
    ∑ v ∈ A, T.deg v + T.dfc A = 5 * A.card + T.exc A := by
  unfold dfc exc
  rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by omega

theorem dfc_le_card (h4 : ∀ v, 4 ≤ T.deg v) (A : Finset (Fin n)) : T.dfc A ≤ A.card := by
  have := sum_le_card_nsmul A (fun v => 5 - T.deg v) 1 fun v _ => by have := h4 v; omega
  simpa [dfc] using this

/-- the counts of a side of a triangle -/
theorem Side.data (h : T.Side S) (hy : T.facesMeet S 1 = 3) :
    T.facesMeet S 2 + 3 + T.exc S = S.card + T.dfc S ∧
      T.edgesIn S + T.dfc S = 2 * S.card + T.exc S := by
  have h1 := h.count eulerSides
  have h2 := h.edges eulerSides
  have h4 := edges_eq (T := T) S
  have h5 := T.deg_dfc S
  omega

theorem two_five (h : T.Side S) (hy : T.facesMeet S 1 = 3) (h4 : ∀ v, 4 ≤ T.deg v) :
    S.card ≠ 2 := by
  intro e
  have h1 := (small_side h hy).1 e
  have h2 := dfc_le_card h4 S
  omega

/-- (F7) for a side with some vertex off the walk, in terms of `l`, `m`, `δ`, `η`. -/
theorem Side.data' (h : T.Side S) (h3 : 3 ≤ S.card) (h0 : (T.rim S).card < S.card) :
    3 ≤ (T.rim S).card ∧ (T.rim S).card ≤ T.facesMeet S 2 ∧ ∃ o t' : ℕ,
      o + (T.rim S).card = S.card ∧ 2 * t' ≤ o * (o - 1) ∧
      (T.rim S).card + 5 * o ≤ T.edgesIn S + t' + T.dfc (S \ T.rim S) ∧
      T.dfc (S \ T.rim S) ≤ T.dfc S := by
  have hc : (S \ T.rim S).card + (T.rim S).card = S.card :=
    card_sdiff_add_card_eq_card (rim_sub S)
  have h7 := h.seven (card_pos.1 (by omega))
  have h8 := T.five_le (S \ T.rim S)
  exact ⟨h.three_le_rim h3, SphereTri.rimLe n T S h (by omega), _, T.edgesIn (S \ T.rim S), hc, edges_le _, by omega,
    dfc_mono sdiff_subset⟩

/-- the side with seven vertices opposite one with three -/
theorem seven_five (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 7)
    (hd : T.dfc S ≤ 1) (he : 1 ≤ T.exc S) : False := by
  obtain ⟨a1, a2⟩ := h.data hy
  have m2 := SphereTri.rimLe n T S h (by omega)
  obtain ⟨b1, b2, o, t', c1, c2, c3, c4⟩ := h.data' (by omega) (by omega)
  have : o ≤ 4 := by omega
  interval_cases o <;> omega


/-- Four vertices with deficit two and no excess form a complete graph, with a center of degree three. -/
theorem four_five (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 4)
    (h4 : ∀ v, 4 ≤ T.deg v) : 3 + T.exc S ≤ T.dfc S := by
  obtain ⟨a1, a2⟩ := h.data hy
  have a3 := edges_le (T := T) S
  rw [hc] at a3
  by_contra hcon
  have m2 := SphereTri.rimLe n T S h (by omega)
  obtain ⟨v, hv⟩ : (S \ T.rim S).Nonempty := by
    rw [← card_pos]
    have : (S \ T.rim S).card + (T.rim S).card = S.card :=
      card_sdiff_add_card_eq_card (rim_sub S)
    omega
  have h1 : T.k Sᶜ v = 0 := T.k_zero.2 fun a ha hva => (mem_compl.1 ha) (inner_nbr hv hva)
  have h2 := T.k_compl S v
  have h3 := k_le_pred (T := T) (mem_sdiff.1 hv).1
  have := h4 v
  omega

theorem five_five (h : T.Side S) (hy : T.facesMeet S 1 = 3) (hc : S.card = 5)
    (h4 : ∀ v, 4 ≤ T.deg v) : 2 + T.exc S ≤ T.dfc S := by
  obtain ⟨a1, a2⟩ := h.data hy
  have m1 := h.three_le_rim (by omega)
  have m2 := SphereTri.rimLe n T S h (by omega)
  by_contra hcon
  have hc' : (S \ T.rim S).card + (T.rim S).card = S.card :=
    card_sdiff_add_card_eq_card (rim_sub S)
  have h2 : (S \ T.rim S).card = 2 := by omega
  have h7 := h.seven (card_pos.1 (by omega))
  have h8 := card_nsmul_le_sum (S \ T.rim S) (fun v => T.deg v) 4 fun v _ => h4 v
  have h9 := edges_le (T := T) (S \ T.rim S)
  rw [smul_eq_mul] at h8
  rw [h2] at h8 h9
  omega

/-- the arithmetic of the cases -/
theorem split_ten_five {r r' δ δ' η η' : ℕ} (hr : r + r' = 10) (h0 : 0 < r) (h0' : 0 < r')
    (h1 : r ≠ 1) (h1' : r' ≠ 1) (h2 : r ≠ 2) (h2' : r' ≠ 2) (hδ : δ + δ' ≤ 4) (hη : 1 ≤ η + η')
    (s3 : r = 3 → δ = 3 ∧ η = 0) (s3' : r' = 3 → δ' = 3 ∧ η' = 0)
    (s4 : r = 4 → 3 + η ≤ δ) (s4' : r' = 4 → 3 + η' ≤ δ')
    (s5 : r = 5 → 2 + η ≤ δ) (s5' : r' = 5 → 2 + η' ≤ δ')
    (s6 : r = 6 → 2 ≤ δ) (s6' : r' = 6 → 2 ≤ δ')
    (s7 : r = 7 → δ ≤ 1 → η = 0) (s7' : r' = 7 → δ' ≤ 1 → η' = 0) : False := by
  have : r ≤ 9 := by omega
  interval_cases r <;> omega

/-- "Any separating triangle must cut off a single vertex of degree three", for `H = 5` without
degree-threes: so there is none. -/
theorem flag_of_excess_five (h13 : n = 13) (hT : T.excess = 5) (h4 : ∀ v, 4 ≤ T.deg v)
    (h7 : ∀ v, T.deg v ≤ 7) (h77 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {a b c : Fin n}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) :
    ({a, b, c} : Finset (Fin n)) ∈ T.faces := by
  by_contra hf
  have hC := card_three_faces hab hbc hac hf
  have hC3 : ({a, b, c} : Finset (Fin n)).card = 3 := card_eq_three.2 ⟨a, b, c, hab.1, hac.1, hbc.1, rfl⟩
  have hCe : T.exc ({a, b, c} : Finset (Fin n)) ≤ 4 := by
    unfold exc
    rw [sum_insert (by simp [hab.1, hac.1]), sum_pair hbc.1]
    have := h7 a; have := h7 b; have := h7 c
    have : ¬ (T.deg a = 7 ∧ T.deg b = 7) := fun h => hab.1 (h77 a b h.1 h.2)
    have : ¬ (T.deg a = 7 ∧ T.deg c = 7) := fun h => hac.1 (h77 a c h.1 h.2)
    have : ¬ (T.deg b = 7 ∧ T.deg c = 7) := fun h => hbc.1 (h77 b c h.1 h.2)
    omega
  obtain ⟨S, S', hS, hS', hd, hU, -, y, y', -⟩ := SphereTri.holeSides n T _ hC
  rw [hC3] at y y'
  have hcard : S.card + S'.card = 10 := by
    rw [← card_union_of_disjoint hd, hU, card_compl, hC3, Fintype.card_fin, h13]
  have hdef : T.dfc S + T.dfc S' ≤ 4 := by
    have h1 := T.excess_add
    have h2 : T.dfc S + T.dfc S' ≤ T.dfc univ := by
      have : T.dfc S + T.dfc S' = T.dfc (S ∪ S') := (sum_union hd).symm
      rw [this]; exact dfc_mono (subset_univ _)
    have h3 : T.dfc univ = ∑ v, (5 - T.deg v) := rfl
    omega
  have hexc : 1 ≤ T.exc S + T.exc S' := by
    have h1 : T.exc S + T.exc S' = T.exc ({a, b, c} : Finset (Fin n))ᶜ := by
      rw [← hU]; exact (sum_union hd).symm
    have h2 : T.exc ({a, b, c} : Finset (Fin n)) + T.exc ({a, b, c} : Finset (Fin n))ᶜ = T.excess :=
      sum_add_sum_compl _ _
    omega
  have one : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 → A.card ≠ 1 := by
    intro A hA hy h1
    obtain ⟨t, -, ht⟩ := hA.one hy h1
    have := h4 t; omega
  have three : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 → A.card = 3 →
      T.dfc A = 3 ∧ T.exc A = 0 := by
    intro A hA hy h1
    obtain ⟨a1, a2⟩ := hA.data hy
    have a3 := edges_le (T := T) A
    have a4 := dfc_le_card h4 A
    rw [h1] at a3; omega
  have six : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 → A.card = 6 → 2 ≤ T.dfc A :=
    fun A hA hy h1 => (large_side hA hy).2.1 h1
  have seven : ∀ A : Finset (Fin n), T.Side A → T.facesMeet A 1 = 3 → A.card = 7 → T.dfc A ≤ 1 →
      T.exc A = 0 := fun A hA hy h1 h2 => by
    by_contra h; exact seven_five hA hy h1 h2 (by omega)
  exact split_ten_five hcard (card_pos.2 hS.1.1) (card_pos.2 hS'.1.1) (one S hS y) (one S' hS' y')
    (two_five hS y h4) (two_five hS' y' h4) hdef hexc (three S hS y) (three S' hS' y')
    (fun e => four_five hS y e h4) (fun e => four_five hS' y' e h4)
    (fun e => five_five hS y e h4) (fun e => five_five hS' y' e h4)
    (six S hS y) (six S' hS' y') (seven S hS y) (seven S' hS' y')

end SphereTri

/-- At excess five without degree-threes and with at most one seven every triangle is a face. -/
theorem excessFiveFlag : ExcessFiveFlag := fun T hT h3 h7 h77 _ _ _ hab hbc hac =>
  SphereTri.flag_of_excess_five rfl hT
    (fun v => lt_of_le_of_ne (T.three_le_deg v) (Ne.symm (h3 v))) h7 h77 hab hbc hac

end KeplerHand
