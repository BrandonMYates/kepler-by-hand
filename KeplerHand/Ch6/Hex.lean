module

public import KeplerHand.Ch6.Hex2
public import KeplerHand.Ch6.Hex3

/-! Chapter 6, Section 2: the price formulas at each vertex, the printed table of averaged
prices, and the contradiction. -/

@[expose] public section

open Finset
namespace KeplerHand.Ch6
open Ch2 (Lab ct)
open Ch2.Lab

/-- `M_i` by the three printed formulas: label, `d`, `k`, `r`. -/
noncomputable def Mform : Lab → ℕ → ℕ → ℕ → ℝ
  | F, d, _, _ => 0.536 * d
  | H, d, _, _ => 0.716 * (d - 3) + 2 * 0.798 + 0.875 - 0.26 * Y d
  | L, d, k, r => 0.48 * d + 0.566 * k + 0.130 * r - 0.46 * Y d

/-- The price sum at a vertex is given by the printed formulas. -/
lemma M_eq (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F)
    (hl : AllAllowed l F) (hd : ∀ i, 3 ≤ dF F i)
    (hm : ∀ i, l i = H → kF l F i = 2 ∧ rF l F i = 1) (i : Fin 13) (u : ℝ) :
    W (l i) u * (2 * Real.pi - ((F.filter (i ∈ ·)).card : ℝ) * Astar) + (pr l F i : ℝ) / 2000 * u =
      -(W (l i) 0 * Y (dF F i)) + Mform (l i) (dF F i) (kF l F i) (rF l F i) * u := by
  change W (l i) u * (2 * Real.pi - (dF F i : ℝ) * Astar) + _ = _
  rcases h : l i with _ | _ | _
  · rw [price_unmarked l F hF hl i h]; push_cast; simp only [W, Mform, Y]; ring
  · obtain ⟨hk, hr⟩ := hm i h
    rw [price_marked l F hF hl i h hk hr (hd i)]; push_cast [Nat.cast_sub (hd i)]
    simp only [W, Mform, Y]; ring
  · rw [price_isolated l F hF hl i h]; push_cast; simp only [W, Mform, Y]; ring

/-- "The left side divided by `.26` exceeds `3.940`." -/
lemma lhs_gt (hA : AstarBounds) : 3.940 < (B 13 + 0.46 * (3 * Y 6 + Y 5)) / 0.26 := by
  have := hA.1; have hp2 := Real.pi_lt_d20
  rw [lt_div_iff₀ (by norm_num)]; unfold B Y; norm_num at this hp2 ⊢; linarith

/-- The example in the text: `(k,r) = (3,1)` in one marking and `(2,0)` in the other. -/
lemma mean_example (hA : AstarBounds) : (Mform L 5 3 1 + Mform L 5 2 0) / 2 =
      2.40 + 2.5 * 0.566 + 0.065 - 0.46 * Y 5 ∧ (Mform L 5 3 1 + Mform L 5 2 0) / 2 < 3.9391 := by
  have := hA.1; have hp2 := Real.pi_lt_d20
  constructor <;> simp only [Mform, Y] <;> norm_num at this hp2 ⊢ <;> linarith

/-- a value and its rounding upwards to three decimals -/
lemma round_up {m t : ℝ} (k : ℤ) (hk : t = k / 1000) (h1 : t - 0.001 < m) (h2 : m ≤ t) :
    (⌈1000 * m⌉ : ℝ) / 1000 = t := by
  have : ⌈1000 * m⌉ = k := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith
  rw [this, hk]

lemma lab2a : ∀ i, l2a i = (![H, L, L, L, H, L, F, L, L, H, L, L, L] : Fin 13 → Lab) i := by decide
lemma lab2b : ∀ i, l2b i = (![L, H, L, L, F, L, H, H, L, L, L, L, L] : Fin 13 → Lab) i := by decide

/-- The printed table, row `v = 2`. Order `P Q X Y S₀ … S₅ D M E`. -/
noncomputable def tab2 : Fin 13 → ℝ := ![3.919, 3.919, 3.743, 3.460, 3.775, 3.940, 3.775, 3.481, 3.374, 3.481, 3.678, 3.940, 3.657]

/-- The mean price at every vertex is at most the printed entry. -/
lemma mean2 (hA : AstarBounds) (i : Fin 13) :
    (Mform (l2a i) (dF hex2Faces i) (kF l2a hex2Faces i) (rF l2a hex2Faces i) +
      Mform (l2b i) (dF hex2Faces i) (kF l2b hex2Faces i) (rF l2b hex2Faces i)) / 2 ≤
      tab2 i := by
  obtain ⟨h1, h2⟩ := hA
  have hp1 := Real.pi_gt_d20; have hp2 := Real.pi_lt_d20
  rw [lab2a, lab2b, deg2, k2a, k2b, r2a, r2b]
  norm_num at h1 h2 hp1 hp2
  fin_cases i <;> simp [Mform, tab2, Y] <;> norm_num <;> linarith

/-- "Rounded upwards": every printed entry is the mean price rounded up to three decimals. -/
theorem table2_rounded (hA : AstarBounds) (i : Fin 13) :
    (⌈1000 * ((Mform (l2a i) (dF hex2Faces i) (kF l2a hex2Faces i) (rF l2a hex2Faces i) +
      Mform (l2b i) (dF hex2Faces i) (kF l2b hex2Faces i) (rF l2b hex2Faces i)) / 2)⌉ : ℝ) / 1000 = tab2 i := by
  refine round_up ((![3919, 3919, 3743, 3460, 3775, 3940, 3775, 3481, 3374, 3481, 3678, 3940, 3657] : Fin 13 → ℤ) i) ?_ ?_ (mean2 hA i)
  · fin_cases i <;> simp [tab2] <;> norm_num
  · obtain ⟨h1, h2⟩ := hA
    have hp1 := Real.pi_gt_d20; have hp2 := Real.pi_lt_d20
    rw [lab2a, lab2b, deg2, k2a, k2b, r2a, r2b]
    norm_num at h1 h2 hp1 hp2
    fin_cases i <;> simp [Mform, tab2, Y] <;> norm_num <;> linarith

lemma tab2_le (i : Fin 13) : tab2 i ≤ 3.940 := by
  fin_cases i <;> simp [tab2] <;> norm_num

/-- The common left side for both markings. -/
lemma left2a : ∑ i, W (l2a i) 0 * Y (dF hex2Faces i) = B 13 + 0.46 * (3 * Y 6 + Y 5) := by
  simp only [lab2a, deg2, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [W, Fin.succ, B, Y]; ring
lemma left2b : ∑ i, W (l2b i) 0 * Y (dF hex2Faces i) = B 13 + 0.46 * (3 * Y 6 + Y 5) := by
  simp only [lab2b, deg2, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [W, Fin.succ, B, Y]; ring

lemma lab3a : ∀ i, l3a i = (![H, L, L, L, H, L, L, F, L, H, L, L, L] : Fin 13 → Lab) i := by decide
lemma lab3b : ∀ i, l3b i = (![L, H, L, L, F, L, H, H, L, L, L, L, L] : Fin 13 → Lab) i := by decide

/-- The printed table, row `v = 3`. Order `P Q X Y S₀ … S₅ D M E`. -/
noncomputable def tab3 : Fin 13 → ℝ := ![3.919, 3.919, 3.460, 3.460, 3.775, 3.657, 3.481, 3.775, 3.657, 3.481, 3.940, 3.678, 3.940]

/-- The mean price at every vertex is at most the printed entry. -/
lemma mean3 (hA : AstarBounds) (i : Fin 13) :
    (Mform (l3a i) (dF hex3Faces i) (kF l3a hex3Faces i) (rF l3a hex3Faces i) +
      Mform (l3b i) (dF hex3Faces i) (kF l3b hex3Faces i) (rF l3b hex3Faces i)) / 2 ≤
      tab3 i := by
  obtain ⟨h1, h2⟩ := hA
  have hp1 := Real.pi_gt_d20; have hp2 := Real.pi_lt_d20
  rw [lab3a, lab3b, deg3, k3a, k3b, r3a, r3b]
  norm_num at h1 h2 hp1 hp2
  fin_cases i <;> simp [Mform, tab3, Y] <;> norm_num <;> linarith

/-- "Rounded upwards": every printed entry is the mean price rounded up to three decimals. -/
theorem table3_rounded (hA : AstarBounds) (i : Fin 13) :
    (⌈1000 * ((Mform (l3a i) (dF hex3Faces i) (kF l3a hex3Faces i) (rF l3a hex3Faces i) +
      Mform (l3b i) (dF hex3Faces i) (kF l3b hex3Faces i) (rF l3b hex3Faces i)) / 2)⌉ : ℝ) / 1000 = tab3 i := by
  refine round_up ((![3919, 3919, 3460, 3460, 3775, 3657, 3481, 3775, 3657, 3481, 3940, 3678, 3940] : Fin 13 → ℤ) i) ?_ ?_ (mean3 hA i)
  · fin_cases i <;> simp [tab3] <;> norm_num
  · obtain ⟨h1, h2⟩ := hA
    have hp1 := Real.pi_gt_d20; have hp2 := Real.pi_lt_d20
    rw [lab3a, lab3b, deg3, k3a, k3b, r3a, r3b]
    norm_num at h1 h2 hp1 hp2
    fin_cases i <;> simp [Mform, tab3, Y] <;> norm_num <;> linarith

lemma tab3_le (i : Fin 13) : tab3 i ≤ 3.940 := by
  fin_cases i <;> simp [tab3] <;> norm_num

/-- The common left side for both markings. -/
lemma left3a : ∑ i, W (l3a i) 0 * Y (dF hex3Faces i) = B 13 + 0.46 * (3 * Y 6 + Y 5) := by
  simp only [lab3a, deg3, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [W, Fin.succ, B, Y]; ring
lemma left3b : ∑ i, W (l3b i) 0 * Y (dF hex3Faces i) = B 13 + 0.46 * (3 * Y 6 + Y 5) := by
  simp only [lab3b, deg3, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [W, Fin.succ, B, Y]; ring

/-- Averaging the two markings: `B₁₃ + .46 (3 Y₆ + Y₅) ≤ Σ u_i M_i` for both contradicts a table
with entries at most `3.940`. -/
lemma averaged (hA : AstarBounds) (u M₁ M₂ tab : Fin 13 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hU : ∑ i, u i ≤ 0.26) (h1 : B 13 + 0.46 * (3 * Y 6 + Y 5) ≤ ∑ i, M₁ i * u i)
    (h2 : B 13 + 0.46 * (3 * Y 6 + Y 5) ≤ ∑ i, M₂ i * u i)
    (ht : ∀ i, (M₁ i + M₂ i) / 2 ≤ tab i) (ht' : ∀ i, tab i ≤ 3.940) : False := by
  have h3 : ∑ i, (M₁ i + M₂ i) / 2 * u i ≤ ∑ i, 3.940 * u i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((ht i).trans (ht' i)) (hu i)
  have h4 : ∑ i, (M₁ i + M₂ i) / 2 * u i = (∑ i, M₁ i * u i + ∑ i, M₂ i * u i) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [← mul_sum] at h3
  have h5 := lhs_gt hA
  rw [lt_div_iff₀ (by norm_num)] at h5
  linarith

theorem beltImpossible (hS : Ch2.SphereSum) (hB : BeltLocal) (hdot : DotLeContact)
    (htri : TriDotsOfLe) (hA : AstarBounds) : BeltImpossible := by
  intro p T hp hT hU hiso
  have hu0 : ∀ i, 0 ≤ lift p i := fun i => by have := hp.one_le i; simp only [lift]; linarith
  rcases hiso with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · have hUσ : ∑ i, lift p (σ i) ≤ 0.26 := by
      rw [Equiv.sum_comp σ (fun i => lift p i)]; exact hU
    have hd : ∀ i, 3 ≤ dF hex2Faces i := by intro i; rw [deg2]; revert i; decide
    have ma : ∀ i, l2a i = H → kF l2a hex2Faces i = 2 ∧ rF l2a hex2Faces i = 1 := by
      intro i; rw [k2a, r2a]; revert i; decide
    have mb : ∀ i, l2b i = H → kF l2b hex2Faces i = 2 ∧ rF l2b hex2Faces i = 1 := by
      intro i; rw [k2b, r2b]; revert i; decide
    have h1 := belt_sum hS hB hdot htri p T hp hT hU _ σ hσ l2a al2a co2a
    have h2 := belt_sum hS hB hdot htri p T hp hT hU _ σ hσ l2b al2b co2b
    have e1 := fun i => M_eq l2a _ (closed_of_iso T σ hσ) al2a hd ma i (lift p (σ i))
    have e2 := fun i => M_eq l2b _ (closed_of_iso T σ hσ) al2b hd mb i (lift p (σ i))
    rw [sum_congr rfl fun i _ => e1 i, sum_add_distrib, sum_neg_distrib, left2a] at h1
    rw [sum_congr rfl fun i _ => e2 i, sum_add_distrib, sum_neg_distrib, left2b] at h2
    exact averaged hA _ _ _ tab2 (fun i => hu0 _) hUσ (by linarith) (by linarith)
      (mean2 hA) tab2_le
  · have hUσ : ∑ i, lift p (σ i) ≤ 0.26 := by
      rw [Equiv.sum_comp σ (fun i => lift p i)]; exact hU
    have hd : ∀ i, 3 ≤ dF hex3Faces i := by intro i; rw [deg3]; revert i; decide
    have ma : ∀ i, l3a i = H → kF l3a hex3Faces i = 2 ∧ rF l3a hex3Faces i = 1 := by
      intro i; rw [k3a, r3a]; revert i; decide
    have mb : ∀ i, l3b i = H → kF l3b hex3Faces i = 2 ∧ rF l3b hex3Faces i = 1 := by
      intro i; rw [k3b, r3b]; revert i; decide
    have h1 := belt_sum hS hB hdot htri p T hp hT hU _ σ hσ l3a al3a co3a
    have h2 := belt_sum hS hB hdot htri p T hp hT hU _ σ hσ l3b al3b co3b
    have e1 := fun i => M_eq l3a _ (closed_of_iso T σ hσ) al3a hd ma i (lift p (σ i))
    have e2 := fun i => M_eq l3b _ (closed_of_iso T σ hσ) al3b hd mb i (lift p (σ i))
    rw [sum_congr rfl fun i _ => e1 i, sum_add_distrib, sum_neg_distrib, left3a] at h1
    rw [sum_congr rfl fun i _ => e2 i, sum_add_distrib, sum_neg_distrib, left3b] at h2
    exact averaged hA _ _ _ tab3 (fun i => hu0 _) hUσ (by linarith) (by linarith)
      (mean3 hA) tab3_le

end KeplerHand.Ch6
