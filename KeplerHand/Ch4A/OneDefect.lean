module

public import KeplerHand.Ch4A.TwoSevens

/-! Chapter 4, "How to choose the supported set" (`High13.tex`): the third row of the table, a set
with one defect. A defect is an edge with both ends in `S` and both opposite vertices outside.
`transfer_defect` is "add the cost of the single defect to the right side of the sum of (S1)", and
`oneDefect` the bound `-.43809 + .46 (5Y₆ + 5Y₅) - .59 (.8362) > .26 (4.98)`. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace Ch4A
open Supported FaceSum

/-- Every edge inside `S`, except possibly `P Q`, is on a face inside `S`. -/
def SupportedBut {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (P Q : Fin n) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → ((a = P ∧ b = Q) ∨ (a = Q ∧ b = P)) ∨
    ∃ f ∈ T.faces, a ∈ f ∧ b ∈ f ∧ f ⊆ S

/-- the transfers on a supported edge -/
theorem transfer_edge {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    {S : Finset (Fin n)} {j k c d : Fin n} (hc : IsF T c j k)
    (hall : ∀ i, IsF T i j k → i = c ∨ i = d)
    (hs : j ∈ S → k ∈ S → ∃ f ∈ T.faces, j ∈ f ∧ k ∈ f ∧ f ⊆ S) :
    Tf 0.295 (labS S c) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) +
      Tf 0.295 (labS S d) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) ≤ 0 := by
  have hD : 0 ≤ 0.295 * (contact (1 + lift p j) (1 + lift p k) - dot p j k) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 (dot_le_contact hp hc.2.1))
  by_cases hj : j ∈ S
  swap
  · simp only [labS, hj, ite_false]; split_ifs <;> simp [Tf]
  by_cases hk : k ∈ S
  swap
  · simp only [labS, hk, ite_false]; split_ifs <;> simp [Tf]
  have : c ∈ S ∨ d ∈ S := by
    obtain ⟨f, hf, h1, h2, h3⟩ := hs hj hk
    obtain ⟨a, ha, hak, rfl⟩ := T.face_eq_of_mem hf h1 h2 hc.2.1.symm
    have e : ({j, k, a} : Finset (Fin n)) = {a, j, k} := by ext x; simp; tauto
    rcases hall a ⟨ha, hc.2.1, hak, e ▸ hf⟩ with rfl | rfl
    · exact Or.inl (h3 (by simp))
    · exact Or.inr (h3 (by simp))
  simp only [labS, hj, hk, ite_true]
  rcases this with h | h <;> simp only [h, ite_true] <;> split_ifs <;> simp only [Tf] <;> linarith

/-- The transfers cost at most `2(.295)(.63 + .2062)`, written over both orders. -/
theorem transfer_defect {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {S : Finset (Fin n)} {P Q : Fin n}
    (hS : SupportedBut T S P Q) :
    osum T (fun i j k => Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) ≤ 4 * (0.295 * 0.8362) := by
  let g : Fin n → Fin n → ℝ := fun j k => (if j = P ∧ k = Q then 0.295 * 0.8362 else 0) +
    if j = Q ∧ k = P then 0.295 * 0.8362 else 0
  have h1 : 0 ≤ osum T (fun i j k => g j k + -Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) := by
    refine osum_nonneg_of_edge T _ fun j k c d hcd hc hd hall => ?_
    have g0 : 0 ≤ g j k := by simp only [g]; split_ifs <;> norm_num
    by_cases h : (j = P ∧ k = Q) ∨ (j = Q ∧ k = P)
    · have a1 := transfer_le hp hT hU hc (labS S c) (labS S j) (labS S k)
      have a2 := transfer_le hp hT hU hd (labS S d) (labS S j) (labS S k)
      have : 0.295 * 0.8362 ≤ g j k := by
        simp only [g]
        rcases h with h | h
        · rw [ite_eq_left h]; split_ifs <;> norm_num
        · rw [ite_eq_left h]; split_ifs <;> norm_num
      linarith
    · have := transfer_edge (S := S) hp hc hall fun hj hk =>
        (hS j hj k hk ⟨hc.2.1, _, hc.2.2.2, by simp, by simp⟩).resolve_left h
      linarith
  have h2 : osum T (fun _ j k => g j k) ≤ 4 * (0.295 * 0.8362) := by
    have e : osum T (fun _ j k => g j k) = ∑ j, ∑ k, ∑ i, if IsF T i j k then g j k else 0 := by
      unfold osum
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_comm
    have g0 : ∀ j k, 0 ≤ g j k := fun j k => by simp only [g]; split_ifs <;> norm_num
    have e2 : ∑ j, ∑ k, 2 * g j k = 4 * (0.295 * 0.8362) := by
      have one : ∀ a b : Fin n, (∑ j, ∑ k, if j = a ∧ k = b then (0.295 * 0.8362 : ℝ) else 0) =
          0.295 * 0.8362 := by
        intro a b
        simp only [ite_and]
        rw [sum_eq_single a] <;> simp +contextual
      simp only [← mul_sum, g, sum_add_distrib, one]; ring
    rw [e, ← e2]
    exact sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_third T j k (g0 j k) fun _ _ => le_rfl
  have h3 := osum_add T (fun _ j k => g j k) (fun i j k => -Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k))
  have h4 := osum_add T (fun i j k => Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) (fun i j k => -Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k))
  have h5 : osum T (fun _ _ _ => (0 : ℝ)) = 0 := by unfold osum; simp
  simp only [add_neg_cancel] at h4
  linarith

/-- Third row of the table: no set with one defect has `Z(S) ≥ 5Y₆ + 5Y₅`. -/
theorem oneDefect (hA : AstarBounds) (hP : PiBounds) (h : S1) {p : Fin 13 → V3} {T : SphereTri 13}
    (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) (hd : ∀ v, T.deg v ≤ 7)
    {S : Finset (Fin 13)} {P Q : Fin 13} (hS : SupportedBut T S P Q) :
    Zsum T S < 5 * Y 6 + 5 * Y 5 := by
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have h1 := osum_nonneg_of_cyc T (fun i j k =>
    (Wt (labS S i) (lift p i) * (angAt p i j k - Astar) + pr3 (labS S i) * lift p i)
      + (-(Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) * sgnAt p i j k)
      + Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k)))
    (fun i j k hf => by
      have := h (labS S i) (labS S j) (labS S k) _ _ _ _ _ _ (adm_of_face hp hT hU hf)
      unfold score at this
      unfold angAt sgnAt
      linarith)
  rw [osum_add, osum_vertex hT, osum_add] at h1
  have h2 := edge_sum_nonneg hT
    (fun j k => Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))
    (fun j k => Cf_nonneg _ _ _ _ _)
  have h3 := transfer_defect hp hT hU hS
  have hneg : ∀ g : Fin 13 → Fin 13 → Fin 13 → ℝ, osum T (fun i j k => -g i j k) = -osum T g := by
    intro g
    have := osum_add T g (fun i j k => -g i j k)
    simp only [add_neg_cancel] at this
    have h0 : osum T (fun _ _ _ => (0 : ℝ)) = 0 := by unfold osum; simp
    linarith
  rw [hneg] at h1
  have hl : ∀ v, 0 ≤ lift p v := fun v => by have := hp.one_le v; unfold lift; linarith
  have h4 : ∑ i, (-(Wt (labS S i) (lift p i) * Y (T.deg i))
      + T.deg i * (pr3 (labS S i) * lift p i)) ≤
      ∑ i, (4.98 * lift p i - Y (T.deg i) - 0.46 * (if i ∈ S then Y (T.deg i) else 0)) := by
    refine sum_le_sum fun i _ => ?_
    have d7 : (T.deg i : ℝ) ≤ 7 := by exact_mod_cast hd i
    by_cases hi : i ∈ S
    · have : (T.deg i : ℝ) * 0.798 - 0.26 * Y (T.deg i) ≤ 4.98 := by unfold Y; nlinarith
      have := mul_le_mul_of_nonneg_right this (hl i)
      simp only [labS, hi, ite_true, Wt, pr3]; linarith
    · have : (T.deg i : ℝ) * 0.943 - 0.72 * Y (T.deg i) ≤ 4.98 := by unfold Y; nlinarith
      have := mul_le_mul_of_nonneg_right this (hl i)
      simp only [labS, hi, ite_false, Wt, pr3]; linarith
  have hY : ∑ i, Y (T.deg i) = 66 * Astar - 26 * Real.pi := by
    have := FaceSum.sum_deg T
    have hf := T.card_faces
    have hf' : (T.faces.card : ℝ) = 22 := by
      have : T.faces.card = 22 := by omega
      exact_mod_cast this
    unfold Y
    rw [sum_sub_distrib, ← sum_mul, this, hf']
    simp; ring
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hY] at h4
  rw [show (∑ i, if i ∈ S then Y (T.deg i) else 0) = Zsum T S by simp [Zsum]] at h4
  have h5 : (4.98 : ℝ) * ∑ i, lift p i ≤ 4.98 * 0.26 := mul_le_mul_of_nonneg_left hU (by norm_num)
  by_contra hZ
  push Not at hZ
  unfold Y at hZ; push_cast at hZ
  linarith

end Ch4A
end KeplerHand
