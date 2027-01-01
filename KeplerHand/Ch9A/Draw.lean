module

public import KeplerHand.Ch9A.Lifts

/-! Chapter 9, section 4, `draw-law.tex`: two draws, (D). The proof is the paper's: add the
quadratic form, split segments at their ends until one coordinate is left, insert the rays. -/

@[expose] public section

open scoped BigOperators
open Matrix
namespace KeplerHand.Ch9
variable {n : ℕ}

/-- half of the quadratic form of `M` -/
noncomputable def qf (M : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ := (∑ i, ∑ j, M i j * p i * p j) / 2

theorem qf_eq (M : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    qf M p = (p ⬝ᵥ (Matrix.of M) *ᵥ p) / 2 := by
  unfold qf dotProduct mulVec dotProduct
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply]; ring

theorem merge_eq (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    Function.update (Function.update p i (p i + p j)) j 0
      = p + p j • (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) := by
  funext l
  by_cases h1 : l = j
  · subst h1; simp [hij.symm]
  · by_cases h2 : l = i
    · subst h2; simp [hij]
    · simp [h1, h2]

theorem qf_merge (M : Fin n → Fin n → ℝ) (h0 : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    p i * qf M (Function.update (Function.update p i (p i + p j)) j 0)
      + p j * qf M (Function.update (Function.update p j (p i + p j)) i 0)
      = (p i + p j) * (qf M p - M i j * p i * p j) := by
  have e2 := merge_eq p hij.symm
  rw [add_comm (p j)] at e2
  rw [merge_eq p hij, e2]
  simp only [qf_eq]
  set d : Fin n → ℝ := Pi.single i 1 - Pi.single j 1 with hd
  have e : (Pi.single j 1 - Pi.single i 1 : Fin n → ℝ) = -d := by rw [hd]; ring
  have hq : d ⬝ᵥ (Matrix.of M) *ᵥ d = -2 * M i j := by
    rw [hd]
    simp [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, h0, hs j i]; ring
  rw [e]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul,
    hq]
  ring

theorem sum_merge (p g : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ l, Function.update (Function.update p i (p i + p j)) j 0 l * g l
      = ∑ l, p l * g l + p j * (g i - g j) := by
  rw [merge_eq p hij]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  simp [Pi.single_apply]

theorem to_rays (F : (Fin n → ℝ) → ℝ) (M : Fin n → Fin n → ℝ)
    (h0 : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (seg : ∀ (p : Fin n → ℝ) (i j : Fin n), i ≠ j → (∀ l, 0 ≤ p l) → ∑ l, p l ≤ 1 →
      p i * F (Function.update (Function.update p i (p i + p j)) j 0)
        + p j * F (Function.update (Function.update p j (p i + p j)) i 0)
        - (p i + p j) * (M i j * p i * p j) ≤ (p i + p j) * F p)
    (N : ℕ) : ∀ p : Fin n → ℝ, (Finset.univ.filter fun l => p l ≠ 0).card ≤ N →
      (∀ l, 0 ≤ p l) → ∑ l, p l ≤ 1 →
      ∑ l, p l * F (Pi.single l (∑ l, p l)) ≤ (∑ l, p l) * (F p + qf M p) := by
  induction N with
  | zero =>
    intro p hc hp _
    have : ∀ l, p l = 0 := by
      intro l; by_contra h
      have := Finset.card_pos.2 (⟨l, by simpa using h⟩ : (Finset.univ.filter fun l => p l ≠ 0).Nonempty)
      omega
    simp [this]
  | succ N ih =>
    intro p hc hp h1
    by_cases hex : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0
    · obtain ⟨i, j, hij, hi, hj⟩ := hex
      have hi' := lt_of_le_of_ne (hp i) hi.symm
      have hj' := lt_of_le_of_ne (hp j) hj.symm
      have step : ∀ i j : Fin n, i ≠ j → p i ≠ 0 → p j ≠ 0 →
          ∑ l, p l * F (Pi.single l (∑ l, p l)) + p j * (F (Pi.single i (∑ l, p l))
            - F (Pi.single j (∑ l, p l))) ≤
          (∑ l, p l) * (F (Function.update (Function.update p i (p i + p j)) j 0)
            + qf M (Function.update (Function.update p i (p i + p j)) j 0)) := by
        intro i j hij hi hj
        have hsum : ∑ l, Function.update (Function.update p i (p i + p j)) j 0 l = ∑ l, p l := by
          simpa using sum_merge p (fun _ => 1) hij
        have := ih (Function.update (Function.update p i (p i + p j)) j 0) ?_ ?_ ?_
        · rw [hsum, sum_merge p _ hij] at this; exact this
        · have hlt : (Finset.univ.filter fun l =>
              Function.update (Function.update p i (p i + p j)) j 0 l ≠ 0).card
              < (Finset.univ.filter fun l => p l ≠ 0).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨j, by simp [hj], by simp⟩
            · intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              by_cases h1 : l = j
              · subst h1; exact hj
              by_cases h2 : l = i
              · subst h2; exact hi
              simpa [h1, h2] using hl
          omega
        · intro l
          by_cases h1 : l = j
          · subst h1; simp
          by_cases h2 : l = i
          · subst h2; simpa [h1] using add_nonneg (hp l) (hp j)
          simpa [h1, h2] using hp l
        · rw [hsum]; exact h1
      have a := mul_le_mul_of_nonneg_left (step i j hij hi hj) hi'.le
      have b := mul_le_mul_of_nonneg_left (step j i hij.symm hj hi) hj'.le
      rw [add_comm (p j) (p i)] at b
      have c := mul_le_mul_of_nonneg_left (seg p i j hij hp h1) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hp l)
      have q := qf_merge M h0 hs p hij
      have q' := congrArg (fun x => (∑ l, p l) * x) q
      have hpos : 0 < p i + p j := by linarith
      refine le_of_mul_le_mul_left ?_ hpos
      linarith
    · push Not at hex
      by_cases hz : ∃ i, p i ≠ 0
      · obtain ⟨i, hi⟩ := hz
        have hpi : p = Pi.single i (p i) := by
          funext l
          by_cases h : l = i
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]; by_contra h'; exact hi (hex l i h h')
        have hS : ∑ l, p l = p i := by
          rw [hpi]; simp
        have hQ : qf M p = 0 := by
          unfold qf
          rw [Finset.sum_eq_zero, zero_div]
          intro a _; apply Finset.sum_eq_zero; intro b _
          by_cases h : a = b
          · subst h; rw [h0]; ring
          · by_cases ha : p a = 0
            · rw [ha]; ring
            · rw [hex a b h ha]; ring
        rw [hS, hQ, Finset.sum_eq_single i, ← hpi, add_zero]
        · intro l _ h; rw [show p l = 0 by rw [hpi]; simp [h]]; ring
        · simp
      · push Not at hz
        simp [hz]

theorem twoDraw : TwoDraw := by
  intro n F M Dv Er h0 hs seg ray p hp h1
  have h := to_rays F M h0 hs seg _ p le_rfl hp h1
  have hQ : ∑ i, ∑ j, p i * p j * ((F (Pi.single i 1) + F (Pi.single j 1) - M i j) / 2)
      = (∑ l, p l) * (∑ i, p i * F (Pi.single i 1)) - qf M p := by
    have e : ∀ i j, p i * p j * ((F (Pi.single i 1) + F (Pi.single j 1) - M i j) / 2)
        = (p i * F (Pi.single i 1)) * p j / 2 + p i * (p j * F (Pi.single j 1)) / 2
          - M i j * p i * p j / 2 := by intros; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, ← Finset.sum_mul]
    unfold qf; ring
  rw [hQ]
  have hs0 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hp l
  rcases hs0.eq_or_lt with hz | hpos
  · have hp0 : p = 0 := by
      funext l
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp l).1 hz.symm l (Finset.mem_univ l)
    subst hp0; simp [qf]
  · set S := ∑ l, p l with hS
    have hr := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ray i S hs0 h1) (hp i)
    have e : ∑ i, p i * ((1 - S) ^ 2 * F 0 + 2 * S * (1 - S) * (F 0 + Dv i / 2)
          + S ^ 2 * F (Pi.single i 1) - Er i * S ^ 2 * (1 - S))
        = S * ((1 - S) ^ 2 * F 0 + 2 * (1 - S) * ∑ i, p i * (F 0 + (Dv i - S * Er i) / 2)
          + S * ∑ i, p i * F (Pi.single i 1)) := by
      have e1 : ∀ i, p i * ((1 - S) ^ 2 * F 0 + 2 * S * (1 - S) * (F 0 + Dv i / 2)
          + S ^ 2 * F (Pi.single i 1) - Er i * S ^ 2 * (1 - S))
          = p i * ((1 - S) ^ 2 * F 0)
            + 2 * S * (1 - S) * (p i * (F 0 + (Dv i - S * Er i) / 2))
            + S ^ 2 * (p i * F (Pi.single i 1)) := by intro i; ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← hS]; ring
    rw [e] at hr
    have := le_of_mul_le_mul_left (hr.trans h) hpos
    linarith

/-- section 5 and (D), as other parts may assume them -/
theorem reductions : Reductions := ⟨liftMono, liftOne, liftTwo, twoDraw⟩

end KeplerHand.Ch9
