module

public import KeplerHand.Ch9Short.Mix

/-! Chapter 9, Section 8, "How to choose the mixture". -/

@[expose] public section

namespace KeplerHand.Short
open Finset

theorem split_share {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : s ≤ a + b) :
    ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ p ≤ a ∧ q ≤ b ∧ p + q = s := by
  rcases le_total s a with h' | h'
  · exact ⟨s, 0, hs, le_rfl, h', hb, by ring⟩
  · exact ⟨a, s - a, ha, by linarith, le_rfl, by linarith, by ring⟩

theorem corner_share {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u) (hbu : b ≤ u) :
    ∃ m p q, 0 ≤ m ∧ 0 ≤ p ∧ 0 ≤ q ∧ a = m + p ∧ b = m + q ∧ m + p + q ≤ u := by
  rcases le_total a b with h | h
  · exact ⟨a, 0, b - a, ha, le_rfl, by linarith, by ring, by ring, by linarith⟩
  · exact ⟨b, a - b, 0, hb, by linarith, le_rfl, by ring, by ring, by linarith⟩

/-- `m₀ m₁ m₂` are the double nodes, `p, q` lift corner 0 for side 1, 2 and `t` lifts corner 1
for side 0. Everything is multiplied by `.26`. -/
theorem masses {c₀ c₁ c₂ x₀ x₁ x₂ u₀ u₁ u₂ : ℝ} (hc : 0 ≤ c₀) (h01 : c₀ ≤ c₁) (h12 : c₁ ≤ c₂)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (h0 : 2 * x₀ ≤ u₁ + u₂) (h1 : 2 * x₁ ≤ u₀ + u₂) (h2 : 2 * x₂ ≤ u₀ + u₁) :
    ∃ m₀ m₁ m₂ p q t, 0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ t ∧
      m₀ + m₁ + m₂ + p + q + t ≤ u₀ + u₁ + u₂ ∧
      2 * x₀ = m₁ + m₂ + t ∧ 2 * x₁ = m₀ + m₂ + p ∧ 2 * x₂ = m₀ + m₁ + q ∧
      (q = 0 ∨ p = 0 ∧ t = 0) ∧
      c₀ * (m₀ + p + q) + c₁ * (m₁ + t) + c₂ * m₂ ≤ c₀ * u₀ + c₁ * u₁ + c₂ * u₂ := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha₁', ha₂', ha⟩ := split_share (by linarith) hu₁ hu₂ h0
  obtain ⟨b₀, b₂, hb₀, hb₂, hb₀', hb₂', hb⟩ := split_share (by linarith) hu₀ hu₂ h1
  obtain ⟨e₀, e₁, he₀, he₁, he₀', he₁', he⟩ := split_share (by linarith) hu₀ hu₁ h2
  obtain ⟨m₀, p₀, q₀, hm₀, hp₀, hq₀, r1, r2, r3⟩ := corner_share hb₀ he₀ hb₀' he₀'
  obtain ⟨m₁, t₁, q₁, hm₁, ht₁, hq₁, r4, r5, r6⟩ := corner_share ha₁ he₁ ha₁' he₁'
  obtain ⟨m₂, t₂, p₂, hm₂, ht₂, hp₂, r7, r8, r9⟩ := corner_share ha₂ hb₂ ha₂' hb₂'
  have k0 := mul_le_mul_of_nonneg_left r3 hc
  have k1 := mul_le_mul_of_nonneg_left r6 (hc.trans h01)
  have k2 := mul_le_mul_of_nonneg_left r9 ((hc.trans h01).trans h12)
  have k3 := mul_le_mul_of_nonneg_right h01 hq₁
  have k4 := mul_le_mul_of_nonneg_right h12 ht₂
  have k5 := mul_le_mul_of_nonneg_right (h01.trans h12) hp₂
  -- first merge `q` with `t`
  rcases le_total (q₀ + q₁) (t₁ + t₂) with h | h
  · have k6 := mul_nonneg hc (add_nonneg hq₀ hq₁)
    refine ⟨m₀, m₁ + (q₀ + q₁), m₂, p₀ + p₂, 0, t₁ + t₂ - (q₀ + q₁), hm₀, by linarith, hm₂,
      by linarith, le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith,
      Or.inl rfl, by linarith⟩
  · have k6 := mul_nonneg hc (add_nonneg ht₁ ht₂)
    rcases le_total (q₀ + q₁ - (t₁ + t₂)) (p₀ + p₂) with h' | h'
    · have k7 := mul_nonneg hc (sub_nonneg.2 h)
      refine ⟨m₀ + (q₀ + q₁ - (t₁ + t₂)), m₁ + (t₁ + t₂), m₂,
        p₀ + p₂ - (q₀ + q₁ - (t₁ + t₂)), 0, 0, by linarith, by linarith, hm₂,
        by linarith, le_rfl, le_rfl, by linarith, by linarith, by linarith, by linarith,
        Or.inl rfl, by linarith⟩
    · have k7 := mul_nonneg hc (add_nonneg hp₀ hp₂)
      refine ⟨m₀ + (p₀ + p₂), m₁ + (t₁ + t₂), m₂, 0,
        q₀ + q₁ - (t₁ + t₂) - (p₀ + p₂), 0, by linarith, by linarith, hm₂,
        le_rfl, by linarith, le_rfl, by linarith, by linarith, by linarith, by linarith,
        Or.inr ⟨rfl, rfl⟩, by linarith⟩

/-- Prices are positive for `δ ≥ -.25`. -/
def Dat.priceOK (d : Dat) : Bool := decide (∀ j, 0 ≤ d.s j ∧ 0 ≤ d.m j ∧
  0 ≤ 100 * d.P j - 25 * d.s j - 13 * ∑ i, max (d.N i j) 0)

theorem Dat.price_nonneg (d : Dat) (h : d.priceOK = true) (x δ : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 0.13) (hδ : ∀ i, -0.25 ≤ δ i) (j) : 0 ≤ d.price x δ j := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h j
  have h1' : (0:ℝ) ≤ d.s j := by exact_mod_cast h1
  have h2' : (0:ℝ) ≤ d.m j := by exact_mod_cast h2
  have h3' : (0:ℝ) ≤ 100 * d.P j - 25 * d.s j - 13 * ∑ i, max (d.N i j : ℝ) 0 := by
    exact_mod_cast h3
  have a : ∑ i, (d.N i j : ℝ) * x i ≤ 0.13 * ∑ i, max (d.N i j : ℝ) 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (le_max_left (d.N i j : ℝ) 0) (hx i).1
    have := mul_le_mul_of_nonneg_left (hx i).2 (le_max_right (d.N i j : ℝ) 0)
    linarith
  have b := mul_nonneg h2' (le_max_right (δ j) 0)
  have c := mul_le_mul_of_nonneg_left (hδ j) h1'
  unfold Dat.price
  linarith

theorem Dat.score_sorted (d : Dat) (hd : ∀ σ, (d.perm σ).Good) (x u δ : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i) (hU : u 0 + u 1 + u 2 ≤ 0.26)
    (h0 : 2 * x 0 ≤ u 1 + u 2) (h1 : 2 * x 1 ≤ u 0 + u 2) (h2 : 2 * x 2 ≤ u 0 + u 1)
    (hc0 : 0 ≤ d.price x δ 0) (hc1 : d.price x δ 0 ≤ d.price x δ 1)
    (hc2 : d.price x δ 1 ≤ d.price x δ 2)
    (hδ0 : √2 * LQ (x 0) (x 1) (x 2) ≤ δ 0) (hδ1 : √2 * LQ (x 1) (x 2) (x 0) ≤ δ 1)
    (hδ2 : √2 * LQ (x 2) (x 0) (x 1) ≤ δ 2) : 0 ≤ d.score x u δ := by
  obtain ⟨m₀, m₁, m₂, p, q, t, hm₀, hm₁, hm₂, hp, hq, ht, hs, e0, e1, e2, hor, hcost⟩ :=
    masses hc0 hc1 hc2 (hx 0) (hx 1) (hx 2) (hu 0) (hu 1) (hu 2) h0 h1 h2
  set u' : Fin 3 → ℝ := ![m₀ + p + q, m₁ + t, m₂] with hu'
  have hle : d.score x u' δ ≤ d.score x u δ := by
    simp only [Dat.score, Fin.sum_univ_three, hu', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  refine le_trans ?_ hle
  rcases hor with rfl | ⟨rfl, rfl⟩
  · refine score_ge_of_mass ![1 - (m₀ + m₁ + m₂ + p + t) * (50 / 13), m₀ * (50 / 13), m₁ * (50 / 13), m₂ * (50 / 13),
      p * (50 / 13), t * (50 / 13)] d (by simpa [Dat.perm] using hd 1) ?_ ?_ x u' δ ?_ ?_ ?_
    · have : 0 ≤ 1 - (m₀ + m₁ + m₂ + p + t) * (50 / 13) := by
        linarith
      intro i; fin_cases i <;> simp <;> first | positivity | (norm_num at this ⊢; linarith)
    · simp [Fin.sum_univ_six]; ring
    · intro i; fin_cases i <;> simp [E1, Fin.sum_univ_six, xi] <;> linarith
    · intro i; fin_cases i <;> simp [E1, Fin.sum_univ_six, ep, hu'] <;> linarith
    · intro i; fin_cases i <;> simpa [nx] using by assumption
  · rw [← d.score_perm (Equiv.swap 1 2)]
    refine score_ge_of_mass ![1 - (m₀ + m₁ + m₂ + q) * (50 / 13), m₀ * (50 / 13), m₂ * (50 / 13), m₁ * (50 / 13),
      q * (50 / 13), 0] _ (hd _) ?_ ?_ _ _ _ ?_ ?_ ?_
    · have : 0 ≤ 1 - (m₀ + m₁ + m₂ + q) * (50 / 13) := by
        linarith
      intro i; fin_cases i <;> simp <;> first | positivity | (norm_num at this ⊢; linarith)
    · simp [Fin.sum_univ_six]; ring
    · have s0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      intro i; fin_cases i <;> simp [E1, Fin.sum_univ_six, xi, s0] <;> linarith
    · have s0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      intro i; fin_cases i <;> simp [E1, Fin.sum_univ_six, ep, hu', s0] <;> linarith
    · have s0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      intro i; fin_cases i
      · simpa [nx, s0, LQ_swap (x 0) (x 1) (x 2)] using hδ0
      · simpa [nx, s0, LQ_swap (x 2) (x 0) (x 1)] using hδ2
      · simpa [nx, s0, LQ_swap (x 1) (x 2) (x 0)] using hδ1

theorem Dat.score_nonneg (d : Dat) (hd : ∀ σ, (d.perm σ).Good) (hpr : d.priceOK = true)
    (x u δ : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 0.13) (hu : ∀ i, 0 ≤ u i)
    (hU : u 0 + u 1 + u 2 ≤ 0.26)
    (hxu : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 2 * x i ≤ u j + u k)
    (hδ : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → √2 * LQ (x i) (x j) (x k) ≤ δ i) :
    0 ≤ d.score x u δ := by
  have hδ' : ∀ i, -0.25 ≤ δ i := by
    intro i
    obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by revert i; decide
    have a := hδ i j k h1 h2 h3
    have b := LQ_ge (hx i).1 (hx i).2 (hx j).1 (hx j).2 (hx k).1 (hx k).2
    have c : |x j - x k| ≤ 0.13 := abs_le.2
      ⟨by linarith [(hx j).1, (hx k).2], by linarith [(hx k).1, (hx j).2]⟩
    have e : -0.15 ≤ LQ (x i) (x j) (x k) := by
      linarith [(hx i).2, (hx j).1, (hx k).1]
    nlinarith [sqrt2_lo, sqrt2_hi]
  have hP := d.price_nonneg hpr x δ hx hδ'
  set σ := Tuple.sort (d.price x δ) with hσ
  have hm := Tuple.monotone_sort (d.price x δ)
  have inj := fun {i j : Fin 3} (h : i ≠ j) => σ.injective.ne h
  rw [← d.score_perm σ]
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) = u 0 + u 1 + u 2 := by
    have := Equiv.sum_comp σ u
    simpa only [Fin.sum_univ_three] using this
  refine (d.perm σ).score_sorted (fun τ => ?_) _ _ _ (fun i => (hx _).1) (fun i => hu _) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hd (τ.trans σ)
  · exact hsum.le.trans hU
  · exact hxu _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))
  · exact hxu _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))
  · exact hxu _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))
  · rw [d.price_perm]; exact hP _
  · rw [d.price_perm, d.price_perm]; exact hm (by decide : (0 : Fin 3) ≤ 1)
  · rw [d.price_perm, d.price_perm]; exact hm (by decide : (1 : Fin 3) ≤ 2)
  · exact hδ _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))
  · exact hδ _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))
  · exact hδ _ _ _ (inj (by decide)) (inj (by decide)) (inj (by decide))

end KeplerHand.Short
