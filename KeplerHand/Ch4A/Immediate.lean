module

public import KeplerHand.Ch2Sum.Fourteen
public import KeplerHand.Contracts.Ch4A

/-! Chapter 4, "Immediate cases from the fourteen-point inequality", and the numerical form of
Lemma `newS`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace Ch4A
open Ch2 Ch2.Lab

theorem B13_gt (hA : AstarBounds) (hP : PiBounds) : -0.43809 < B 13 := by
  unfold B; push_cast; linarith [hA.1, hP.2]

/-- `H ≥ 6` is excluded. -/
theorem excessLeFive (hA : AstarBounds) (hP : PiBounds) (h5 : Sum5) : ExcessLeFive := by
  classical
  intro p T hp hT hu
  by_contra hH
  have hH : 6 ≤ T.excess := by omega
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  let l : Fin 13 → Lab := fun v => if 6 ≤ T.deg v then H else L
  have lH : ∀ v, l v = H ↔ 6 ≤ T.deg v := by intro v; simp only [l]; split_ifs <;> simp_all
  have lF : ∀ v, l v ≠ F := by intro v; simp only [l]; split_ifs <;> simp
  have hl : GoodLab T l := good_of T l fun i _ _ h => absurd h (lF i)
  have hS : (l · = H) = (6 ≤ T.deg ·) := by funext v; simp [lH]
  have hc : 0.23 * T.excess * Y 6 ≤ ∑ v, (wt (l v) - 1) * Y (T.deg v) := by
    unfold SphereTri.excess
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : 6 ≤ T.deg v
    · rw [(lH v).2 h]
      have h' : (6 : ℝ) ≤ T.deg v := by exact_mod_cast h
      rw [Nat.cast_sub (by omega)]
      unfold wt Y; push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)]
    · have : l v = L := by simp [l, h]
      rw [this, show T.deg v - 5 = 0 by omega]; simp [wt]
  have h' : (6 : ℝ) ≤ T.excess := by exact_mod_cast hH
  refine sum5_absurd h5 hp hT hu (by norm_num) hl (0.252 + 0.331 * (T.excess + 5)) _
    (by linarith) ?_ hc ?_
  · intro v
    by_cases hv : l v = H
    · rw [mstar_high hl hv, hS]
      have h1 := high_nbrs T v
      have h6 := (lH v).1 hv
      have h2 : nbrs T (6 ≤ T.deg ·) v + T.deg v ≤ T.excess + 5 := by omega
      have h2' : (nbrs T (6 ≤ T.deg ·) v : ℝ) + T.deg v ≤ T.excess + 5 := by exact_mod_cast h2
      have h3 : (0:ℝ) ≤ pairs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
      have h4 : (0:ℝ) ≤ nbrs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
      generalize (nbrs T (6 ≤ T.deg ·) v : ℝ) = k at *
      generalize (pairs T (6 ≤ T.deg ·) v : ℝ) = q at *
      generalize (T.deg v : ℝ) = d at *
      generalize (T.excess : ℝ) = E at *
      have h7 := mul_nonneg (by linarith : (0:ℝ) ≤ E + 5 - d)
        (by linarith : (0:ℝ) ≤ 0.05 - 0.04 * Astar)
      have h8 := mul_nonneg (by linarith : (0:ℝ) ≤ E + 5)
        (by linarith : (0:ℝ) ≤ 0.04 * Astar - 0.049)
      linarith
    · have h6 : ¬ 6 ≤ T.deg v := fun h => hv ((lH v).2 h)
      have hv' : l v = L := by simp [l, h6]
      have := price_low_le' hl lF hv'
      unfold Mstar
      rw [hv']
      have h7 : (T.deg v : ℝ) ≤ 5 := by exact_mod_cast (by omega : T.deg v ≤ 5)
      unfold sl Y
      have := mul_nonneg (sub_nonneg.2 h7) (by linarith : (0:ℝ) ≤ 0.7195 - 0.46 * Astar)
      linarith
  · have := B13_gt hA hP
    have := Y6_gt hA hP
    have := mul_nonneg (by linarith : (0:ℝ) ≤ T.excess) (by linarith : (0:ℝ) ≤ Y 6 - 1.10257)
    linarith

/-- An independent set of excess three contains one vertex of degree at least eight, or at most
three of degrees six and seven with total excess three. -/
theorem select {T : SphereTri 13} {S : Finset (Fin 13)} (h : 3 ≤ ∑ v ∈ S, (T.deg v - 5)) :
    ∃ I ⊆ S, (∀ v ∈ I, 6 ≤ T.deg v) ∧ ((∃ v, I = {v} ∧ 8 ≤ T.deg v) ∨
      (I.card ≤ 3 ∧ (∀ v ∈ I, T.deg v ≤ 7) ∧ 3 ≤ ∑ v ∈ I, (T.deg v - 5))) := by
  by_cases h8 : ∃ v ∈ S, 8 ≤ T.deg v
  · obtain ⟨v, hv, h8⟩ := h8
    exact ⟨{v}, by simpa using hv, by simp; omega, .inl ⟨v, rfl, h8⟩⟩
  push Not at h8
  have hs : ∑ v ∈ S.filter (6 ≤ T.deg ·), (T.deg v - 5) = ∑ v ∈ S, (T.deg v - 5) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
  by_cases h3 : 3 ≤ (S.filter (6 ≤ T.deg ·)).card
  · obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq h3
    have hI' : ∀ v ∈ I, v ∈ S ∧ 6 ≤ T.deg v := fun v hv => Finset.mem_filter.1 (hI hv)
    refine ⟨I, fun v hv => (hI' v hv).1, fun v hv => (hI' v hv).2,
      .inr ⟨hc.le, fun v hv => ?_, ?_⟩⟩
    · have := h8 v (hI' v hv).1; omega
    · rw [← hc, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v hv => by have := (hI' v hv).2; omega
  · refine ⟨_, Finset.filter_subset _ _, fun v hv => (Finset.mem_filter.1 hv).2,
      .inr ⟨by omega, fun v hv => ?_, by rw [hs]; exact h⟩⟩
    have := h8 v (Finset.mem_filter.1 hv).1; omega

/-- Selected neighbors that are pairwise nonadjacent are nonconsecutive in the link. -/
theorem nbrs_half {n : ℕ} (T : SphereTri n) (S : Fin n → Prop) (v : Fin n)
    (h : ∀ a b, S a → S b → ¬ T.Adj a b) : 2 * nbrs T S v ≤ T.deg v := by
  classical
  have hq : pairs T S v = 0 := by
    unfold pairs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro f hf ⟨hvf, h'⟩
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := face_form T hf hvf
    exact h a b (h' a (by simp) h1.symm) (h' b (by simp) h2.symm) ⟨h3, _, hf, by simp, by simp⟩
  have hd := count_split T S v
  rw [hq, mul_zero, add_zero] at hd
  rw [← hd]
  exact Finset.card_le_card fun f hf => by
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, hf.2.1⟩

/-- No independent set of excess three. -/
theorem noIndepThreeHull (hA : AstarBounds) (hP : PiBounds) (h5 : Sum5) :
    NoIndepThreeHull := by
  classical
  intro p T hp hT hu S hS
  by_contra hS3
  obtain ⟨I, hIS, hI6, hI⟩ := select (T := T) (S := S) (by omega)
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b := fun a ha b hb => hS a (hIS ha) b (hIS hb)
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have hB := B13_gt hA hP
  have hY := Y6_gt hA hP
  let l : Fin 13 → Lab := fun v => if v ∈ I then F else L
  have lF : ∀ v, l v = F ↔ v ∈ I := by intro v; simp only [l]; split_ifs <;> simp_all
  have lH : ∀ v, l v ≠ H := by intro v; simp only [l]; split_ifs <;> simp
  have lL : ∀ v, v ∉ I → l v = L := by intro v h; simp [l, h]
  have hl : GoodLab T l := good_of T l fun i j h hi =>
    lL j fun hj => hind i ((lF i).1 hi) j hj h
  have hsum : ∑ v, (wt (l v) - 1) * Y (T.deg v) = ∑ v ∈ I, 0.46 * Y (T.deg v) := by
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [(lF v).2 hv]; unfold wt; norm_num
    · intro v _ hv
      rw [lL v hv]; simp [wt]
  -- the coefficient of an unselected vertex
  have low : I.card ≤ 3 → ∀ v, v ∉ I → Mstar T l v ≤ 4.071 := by
    intro hc v hv
    rw [mstar_low hl (lL v hv)]
    have k0 : nbrs T (l · = H) v ≤ 0 :=
      nbrs_le_card T (l · = H) v ∅ fun x _ h => absurd h (lH x)
    have q0 := pairs_le T (l · = H) v
    have k3 : nbrs T (l · = F) v ≤ 3 :=
      (nbrs_le_card T (l · = F) v I fun x _ h => (lF x).1 h).trans hc
    have hd' : 2 * nbrs T (l · = F) v ≤ T.deg v :=
      nbrs_half T (l · = F) v fun a b ha hb => hind a ((lF a).1 ha) b ((lF b).1 hb)
    rw [show nbrs T (l · = H) v = 0 by omega, show pairs T (l · = H) v = 0 by omega]
    have k3' : (nbrs T (l · = F) v : ℝ) ≤ 3 := by exact_mod_cast k3
    have hd'' : 2 * (nbrs T (l · = F) v : ℝ) ≤ T.deg v := by exact_mod_cast hd'
    push_cast
    generalize (nbrs T (l · = F) v : ℝ) = k at *
    generalize (T.deg v : ℝ) = d at *
    have := mul_nonneg (sub_nonneg.2 hd'') (by linarith : (0:ℝ) ≤ 0.46 * Astar - 0.48)
    have := mul_nonneg (sub_nonneg.2 k3') (by linarith : (0:ℝ) ≤ 0.566 + 0.96 - 0.92 * Astar)
    linarith
  rcases hI with ⟨v, rfl, h8⟩ | ⟨hc, h7, h3⟩
  · have h8' : (8 : ℝ) ≤ T.deg v := by exact_mod_cast h8
    refine sum5_absurd h5 hp hT hu (by norm_num) hl (0.536 * T.deg v) _ (by linarith) ?_ hsum.ge ?_
    · intro w
      by_cases hw : w ∈ ({v} : Finset (Fin 13))
      · rw [mstar_F hl ((lF w).2 hw), Finset.mem_singleton.1 hw]
      · refine (low (by simp) w hw).trans (by linarith)
    · rw [Finset.sum_singleton]; unfold Y
      have := mul_nonneg (sub_nonneg.2 h8') (by linarith : (0:ℝ) ≤ Astar - 1.23)
      linarith
  · refine sum5_absurd h5 hp hT hu (by norm_num) hl 4.071 (1.38 * Y 6) (by norm_num) ?_ ?_
      (by linarith)
    · intro w
      by_cases hw : w ∈ I
      · rw [mstar_F hl ((lF w).2 hw)]
        have : (T.deg w : ℝ) ≤ 7 := by exact_mod_cast h7 w hw
        linarith
      · exact low hc w hw
    · rw [hsum]
      have e : ∑ v ∈ I, 0.46 * Y 6 * ((T.deg v - 5 : ℕ) : ℝ) ≤ ∑ v ∈ I, 0.46 * Y (T.deg v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h' : (6 : ℝ) ≤ T.deg v := by exact_mod_cast hI6 v hv
        have := hI6 v hv
        rw [Nat.cast_sub (by omega)]
        unfold Y; push_cast
        nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)]
      rw [← Finset.mul_sum, ← Nat.cast_sum] at e
      have h3' : (3 : ℝ) ≤ ((∑ v ∈ I, (T.deg v - 5) : ℕ) : ℝ) := by exact_mod_cast h3
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 0.46 * Y 6) (sub_nonneg.2 h3')
      linarith

/-- No degree is eight or more. -/
theorem degLeSeven (h : NoIndepThreeHull) : DegLeSeven := by
  intro p T hp hT hu v
  have := h p T hp hT hu {v} (by
    intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact hab.1 (by rw [ha, hb]))
  rw [Finset.sum_singleton] at this
  omega

/-- The two sums of Lemma `newS` in whole numbers. -/
theorem noGoodSet (hA : AstarBounds) (hP : PiBounds) (hS : NewS) (h7 : DegLeSeven) :
    NoGoodSet := by
  intro p T hp hT hu S hs hg
  obtain ⟨n1, n2⟩ := hS p T hp hT hu S hs
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have hZ : Zsum T S = (∑ v ∈ S, T.deg v : ℕ) * Astar - 2 * Real.pi * S.card := by
    unfold Zsum Y
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [hZ] at n1 n2
  obtain ⟨g1, g2⟩ := hg
  have g1' : 5 * (S.card : ℝ) + 4 ≤ (∑ v ∈ S, T.deg v : ℕ) := by exact_mod_cast g1
  rcases g2 with g2 | ⟨g2, g3, g4⟩
  · have := n1 (h7 p T hp hT hu)
    have g2' : 46 * (S.card : ℝ) + 27 ≤ 9 * (∑ v ∈ S, T.deg v : ℕ) := by exact_mod_cast g2
    generalize ((∑ v ∈ S, T.deg v : ℕ) : ℝ) = D at *
    unfold Y at this; push_cast at this
    have := mul_nonneg (sub_nonneg.2 g2') (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)
    have := mul_nonneg (sub_nonneg.2 g1') (by linarith : (0:ℝ) ≤ 46 * Astar - 18 * Real.pi)
    linarith
  · have := n2 g3 g4
    have g2' : (S.card : ℝ) ≤ 10 := by exact_mod_cast g2
    generalize ((∑ v ∈ S, T.deg v : ℕ) : ℝ) = D at *
    unfold Y at this; push_cast at this
    have := mul_nonneg (sub_nonneg.2 g1') (by linarith : (0:ℝ) ≤ Astar)
    have := mul_nonneg (sub_nonneg.2 g2') (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)
    linarith

end Ch4A
end KeplerHand
