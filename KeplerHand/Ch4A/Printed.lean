module

public import KeplerHand.Ch4A.TwoSevens

/-! Chapter 4 (`High13.tex`): printed statements that the main proof does not use in this form.
* the census table for `H = 4, 5` and the sum over the vertices that are not low;
* "Two sevens are impossible": the coefficients `4.57` and `4.18`, and the closing display.
(F7) and the first claim of "Small disks" are in `SmallDisksFirst.lean`. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

/-! ### The census -/

/-- the number of vertices of degree `d` -/
def num (T : SphereTri n) (d : ℕ) : ℕ := (univ.filter fun v => T.deg v = d).card

theorem sum_deg_fiber (h3 : ∀ v, 3 ≤ T.deg v) (h7 : ∀ v, T.deg v ≤ 7) (f : ℕ → ℕ) :
    ∑ v, f (T.deg v) = T.num 3 * f 3 + T.num 4 * f 4 + T.num 5 * f 5 + T.num 6 * f 6 + T.num 7 * f 7 := by
  have hm : ∀ v ∈ (univ : Finset (Fin n)), T.deg v ∈ Icc 3 7 := fun v _ => mem_Icc.2 ⟨h3 v, h7 v⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have : ∀ d ∈ Icc 3 7, ∑ v ∈ univ.filter (fun v => T.deg v = d), f (T.deg v) = T.num d * f d := by
    intro d _
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, smul_eq_mul]; rfl
  rw [sum_congr rfl this, show Icc 3 7 = ({3, 4, 5, 6, 7} : Finset ℕ) from rfl]
  simp [add_assoc]

/-- The census for excess `H` on thirteen vertices, with `i` threes and `j` sevens. -/
theorem census {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) :
    T.num 4 + 2 * T.num 3 + 1 = T.excess ∧ T.num 6 + 2 * T.num 7 = T.excess ∧
      T.num 5 + 2 * T.excess = 14 + T.num 3 + T.num 7 := by
  have h3 := T.three_le_deg
  have e1 := sum_deg_fiber h3 h7 fun _ => 1
  have e2 := sum_deg_fiber h3 h7 fun d => d - 5
  have e3 := sum_deg_fiber h3 h7 fun d => 5 - d
  have e4 := T.excess_add
  have e5 : T.excess = ∑ v, (T.deg v - 5) := rfl
  simp at e1 e2 e3
  omega

/-- **The census table.** Columns: degrees `4, 5, 6`; `i` threes and `j ≤ 1` sevens. -/
theorem census_table {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7)
    (h77 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) :
    T.num 7 ≤ 1 ∧
    (T.excess = 4 → T.num 4 = 3 - 2 * T.num 3 ∧ 2 * T.num 3 ≤ 3 ∧ T.num 5 = 6 + T.num 3 + T.num 7 ∧
      T.num 6 = 4 - 2 * T.num 7) ∧
    (T.excess = 5 → T.num 4 = 4 - 2 * T.num 3 ∧ 2 * T.num 3 ≤ 4 ∧ T.num 5 = 4 + T.num 3 + T.num 7 ∧
      T.num 6 = 5 - 2 * T.num 7) := by
  have h := census h7
  refine ⟨card_le_one.2 fun v hv w hw => h77 v w (mem_filter.1 hv).2 (mem_filter.1 hw).2, ?_, ?_⟩ <;>
    intro e <;> omega

theorem Y_seven : Y 7 = 2 * Y 6 - Y 5 := by unfold Y; push_cast; ring

/-- "The sum starts at `H Y₆ + (14 - 2H + i) Y₅`": all lows marked. -/
theorem sum_nonlow {T : SphereTri 13} (h7 : ∀ v, T.deg v ≤ 7) :
    ∑ v ∈ univ.filter (fun v => 5 ≤ T.deg v), Y (T.deg v) =
      T.excess * Y 6 + (14 - 2 * T.excess + T.num 3) * Y 5 := by
  obtain ⟨-, h2, h3⟩ := census h7
  have hm : ∀ v ∈ univ.filter (fun v => 5 ≤ T.deg v), T.deg v ∈ Icc 5 7 := fun v hv =>
    mem_Icc.2 ⟨(mem_filter.1 hv).2, h7 v⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have : ∀ d ∈ Icc 5 7, ∑ v ∈ (univ.filter (fun v => 5 ≤ T.deg v)).filter (fun v => T.deg v = d),
      Y (T.deg v) = T.num d * Y d := by
    intro d hd
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul, filter_filter]
    congr 3; ext v
    have := (mem_Icc.1 hd).1
    simp only [mem_filter, mem_univ, true_and]; omega
  rw [sum_congr rfl this, show Icc 5 7 = ({5, 6, 7} : Finset ℕ) from rfl]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, Y_seven]
  have h2' : (T.num 6 : ℝ) + 2 * T.num 7 = T.excess := by exact_mod_cast h2
  have h3' : (T.num 5 : ℝ) + 2 * T.excess = 14 + T.num 3 + T.num 7 := by exact_mod_cast h3
  linear_combination Y 6 * h2' + Y 5 * h3'

end SphereTri

namespace Ch4A
open Supported FaceSum

/-! ### Two sevens -/

/-- At either seven: `5(.716) + 2(.798) - .26 Y₇ < 4.57`. -/
theorem coef_seven (hA : AstarBounds) (hP : PiBounds) :
    5 * 0.716 + 2 * 0.798 - 0.26 * Y 7 < (4.57 : ℝ) := by
  obtain ⟨A1, A2⟩ := hA; obtain ⟨P1, P2⟩ := hP
  unfold Y; push_cast; linarith

/-- Elsewhere: `.48d + .566k + .404q - .46 Y_d < 4.18` for `d ≥ 3`, `k ≤ 2`, `q ≤ 1`. -/
theorem coef_other (hA : AstarBounds) (hP : PiBounds) {d k q : ℕ} (hd : 3 ≤ d) (hk : k ≤ 2) (hq : q ≤ 1) :
    0.48 * (d : ℝ) + 0.566 * k + 0.404 * q - 0.46 * Y d < 4.18 := by
  obtain ⟨A1, A2⟩ := hA; obtain ⟨P1, P2⟩ := hP
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have := mul_nonneg (sub_nonneg.2 hd') (by linarith : (0:ℝ) ≤ 0.46 * Astar - 0.48)
  unfold Y; linarith

/-- The coefficient of `u_i` in the sum, at a seven and elsewhere (`osum` counts each face twice). -/
theorem coef_sum (hA : AstarBounds) (hP : PiBounds) (T : SphereTri 13) {S : Finset (Fin 13)}
    (hS : S.card = 2) (h7 : ∀ v ∈ S, T.deg v = 7) (i : Fin 13) :
    (∑ j, ∑ k, if IsF T i j k then pr7 (labS S i) (labS S j) (labS S k) else 0) / 2 -
      (if i ∈ S then 0.26 else 0.46) * Y (T.deg i) < if i ∈ S then (4.57 : ℝ) else 4.18 := by
  have h := price_sum T hS i
  by_cases hi : i ∈ S
  · simp only [hi, ite_true] at h ⊢
    have := coef_seven hA hP
    rw [h7 i hi] at h ⊢
    push_cast at h; linarith
  · simp only [hi, ite_false] at h ⊢
    have := coef_other hA hP (T.three_le_deg i) le_rfl le_rfl
    push_cast at this; linarith

/-- The first half of the closing display: `4.57 U ≥ B₁₃ + .92 Y₇ - .59 (.8362)`. -/
theorem two_sevens_sum (hA : AstarBounds) (hP : PiBounds) (hTI : Ch2.TriangleIneq) (hS1 : S1)
    (hG : SuppAngle) (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) (v w : Fin 13) (dv : T.deg v = 7) (dw : T.deg w = 7) (hvw : v ≠ w) :
    B 13 + 0.92 * Y 7 - 0.59 * 0.8362 ≤ 4.57 * U p := by
  set S : Finset (Fin 13) := {v, w} with hSdef
  have hS : S.card = 2 := card_pair hvw
  have hl : ∀ v, 0 ≤ lift p v := fun v => by have := hp.one_le v; unfold lift; linarith
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have h1 := osum_nonneg_of_cyc T (fun i j k =>
    (W7 (labS S i) (lift p i) * (angAt p i j k - Astar) + 0)
      + (pr7 (labS S i) (labS S j) (labS S k) * lift p i
      + (-(Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) * sgnAt p i j k)
      + Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))))
    (fun i j k hf => by
      have hn : ¬ (labS S i = .H ∧ labS S j = .H ∧ labS S k = .H) := by
        have key : ∀ x, labS S x = .H → x ∈ S := by
          intro x hx; by_contra hc; simp [labS, hc] at hx
        rintro ⟨a, b, c⟩
        have : ({i, j, k} : Finset (Fin 13)) ⊆ S := by
          intro x; simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl | rfl)
          exacts [key _ a, key _ b, key _ c]
        have := card_le_card this
        rw [T.card_face _ hf.2.2.2, hS] at this; omega
      have := s7 hA hP hTI hS1 hG hn (adm_of_face hp hT hU hf)
      unfold score7 cor7 at this
      unfold angAt sgnAt
      linarith)
  rw [osum_add, osum_vertex hT, osum_add, osum_add] at h1
  have h2 := edge_sum_nonneg hT
    (fun j k => Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))
    (fun j k => Cf_nonneg _ _ _ _ _)
  have h3 := transfer_sum hp hT hU hS
  have hneg : ∀ g : Fin 13 → Fin 13 → Fin 13 → ℝ,
      osum T (fun i j k => -g i j k) = -osum T g := by
    intro g
    unfold osum
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp
  rw [hneg] at h1
  have h4 : osum T (fun i j k => pr7 (labS S i) (labS S j) (labS S k) * lift p i) ≤
      ∑ i, (if i ∈ S then 2 * (0.716 * (T.deg i : ℝ)) + 0.328 else 2 * (0.48 * (T.deg i : ℝ)) + 3.072)
        * lift p i := by
    unfold osum
    refine sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (price_sum T hS i) (hl i))
    simp only [sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have h5 : ∑ i, (2 * -(W7 (labS S i) (lift p i) * Y (T.deg i)) +
      (if i ∈ S then 2 * (0.716 * (T.deg i : ℝ)) + 0.328 else 2 * (0.48 * (T.deg i : ℝ)) + 3.072) * lift p i)
      ≤ ∑ i, (9.14 * lift p i - 2 * Y (T.deg i) - 0.92 * (if i ∈ S then Y (T.deg i) else 0)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hd : T.deg i = 7 := by
        simp only [hSdef, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      simp only [labS, hi, ite_true, W7, hd]
      unfold Y; push_cast
      have := mul_nonneg (hl i) (by linarith :
        (0:ℝ) ≤ 9.14 - (2 * (0.716 * 7) + 0.328) + 0.52 * (7 * Astar - 2 * Real.pi))
      linarith
    · simp only [labS, hi, ite_false, W7]
      unfold Y
      have hd : (0:ℝ) ≤ T.deg i := Nat.cast_nonneg _
      have := mul_nonneg hd (by linarith : (0:ℝ) ≤ 0.92 * Astar - 0.96)
      have := mul_nonneg (hl i) (by linarith :
        (0:ℝ) ≤ 9.14 - (2 * (0.48 * (T.deg i : ℝ)) + 3.072) + 0.92 * (T.deg i * Astar - 2 * Real.pi))
      linarith
  have hY : ∑ i, Y (T.deg i) = 66 * Astar - 26 * Real.pi := by
    have := sum_deg T
    have hf := T.card_faces
    have hf' : (T.faces.card : ℝ) = 22 := by
      have : T.faces.card = 22 := by omega
      exact_mod_cast this
    unfold Y
    rw [sum_sub_distrib, ← sum_mul, this, hf']
    simp; ring
  have hZ : (∑ i, if i ∈ S then Y (T.deg i) else 0) = 2 * Y 7 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, hSdef, sum_pair hvw, dv, dw]; ring
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hY, hZ] at h5
  have hu : ∑ i, lift p i = U p := rfl
  rw [hu] at h5
  have hB : B 13 = 66 * Astar - 26 * Real.pi := by unfold B; push_cast; ring
  rw [hB]
  simp only [mul_zero, add_zero] at h1
  linarith

/-- The second half: `B₁₃ + .92 Y₇ - .59 (.8362) > .26 (4.67)`, a contradiction. -/
theorem two_sevens_close (hA : AstarBounds) (hP : PiBounds) :
    0.26 * 4.67 < B 13 + 0.92 * Y 7 - 0.59 * (0.8362 : ℝ) := by
  obtain ⟨A1, A2⟩ := hA; obtain ⟨P1, P2⟩ := hP
  unfold B Y; push_cast; linarith

end Ch4A
end KeplerHand
