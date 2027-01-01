module

public import KeplerHand.Ch17.RayBound
public import KeplerHand.Ch17.ChordRayA

/-! Chapter 17 (`PureLift.tex`): two draws with a long side.

Final statements: `twoRay` (Section 1, the interpolation bound), `longDetPos`, `gramLower`,
`angle3Anti` and `angle3Diag`. Where the steps of the text are:

* Section 1: `chord` (the chord), `interp` in `Ser.lean` (the bound (1)), `er_rolle`, `er_const` (Rolle's
  alternative), and the assembly `twoRay` below.
* Section 2: `Table.lean` (the constants, the recurrence, the table `row1` ... `row8` with the printed
  degrees and lower bounds), `Coef.lean` (`dd_lt`, `jj_pos`, `jj_lt`, `kk_lt`, inequality (2) as
  `zz_ratio`, convergence `zz_le`), `Coef2.lean` (`P_n`, `f_n`, the geometric factors, `Z L`),
  `RayB.lean` (the power series of `Z` and of the angles), `Lam.lean` (`coef_lam`, the comparison
  with `λ = .6`), `EndPt.lean` (the three printed values, from the angle
  bound of Chapter 9, Section 4), `RayBound.lean` (`.042`, `angle3Diag`).
* Section 3: `Sec3.lean` (`H`, `D`, the differentiated cosine rule), `Est3.lean` (the estimates in
  the order of the text), `ChordRayA.lean` (`M` and `E_A`). -/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace KeplerHand.Ch17
open Real Set Long

theorem bt_tb (l x : ℝ) : bt l x = tb l (13 / 50 * x) := by unfold bt tb; ring
theorem pX_xb (x : ℝ) : pX x = xb (13 / 50 * x) := by unfold pX xb; ring

/-- the mixed entries on ray `B` are half the derivatives at `O` -/
theorem mixB_facts {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    mixInc 0 0.13 0 0 f = 13 / 50 * (Zb (3 / 5 * f) 0 * Pf (3 / 5 * f) 0) / 2 ∧
    mixInc 1 0.13 0.5 0.5 f =
      13 / 50 * -(Zb (3 / 5 * f) 0 * (Pf (3 / 5 * f) 0 / 2 + Lf (3 / 5 * f) 0)) / 2 := by
  have eD : gramD (lt 0 0 f) (1 / 2) (1 / 2) = Db (3 / 5 * f) 0 := by
    simp only [gramD, lt, Db, tb, xb]; ring
  have hs : √(gramD (lt 0 0 f) (1 / 2) (1 / 2)) ≠ 0 := by
    rw [eD]
    exact (sqrt_pos.2 (Db_pos (by linarith) (by linarith) (by simp))).ne'
  simp only [mixInc, Zb, ← eD]
  generalize √(gramD (lt 0 0 f) (1 / 2) (1 / 2)) = S at *
  clear eD
  obtain ⟨T, rfl⟩ : ∃ T : ℝ, f = (38 / 27 - T) * (5 / 3) := ⟨38 / 27 - 3 / 5 * f, by ring⟩
  have hT : T ≠ 0 := by intro h; subst h; norm_num at hf'
  have e : lt 0 0 ((38 / 27 - T) * (5 / 3)) = T - 1 := by simp only [lt]; ring
  have e2 : 1 + (T - 1) = T := by ring
  have e3 : m0 (3 / 5 * ((38 / 27 - T) * (5 / 3))) + 3 / 5 * ((38 / 27 - T) * (5 / 3)) * 0 = T := by
    unfold m0; ring
  unfold Pf Lf
  rw [e, e3, e2]
  constructor <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp <;> ring

theorem rayB_F {w s : Fin 3 → ℝ} (n : Fin 3) {f x : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hx : x ∈ Icc (0 : ℝ) 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    (1 - x) ^ 2 * entW w s n 0 f + 2 * x * (1 - x) * entW w s n 4 f + x ^ 2 * entW w s n 2 f
      - errB w s * (x ^ 2 * (1 - x)) ≤ Fd w s n f 0 x := by
  have h0 : (0 : ℝ) ≤ 3 / 5 * f := by linarith
  have h1 : 3 / 5 * f ≤ 3 / 5 := by linarith
  obtain ⟨m1, m2⟩ := mixB_facts hf hf'
  have d1 : ∀ y, dev 0 0 y f = b1f (3 / 5 * f) Astar (13 / 50 * y) := fun y => by
    rw [(dev_b f y).1, bt_tb, pX_xb]; rfl
  have d2 : ∀ y, dev 1 0 y f = b2f (3 / 5 * f) Astar (13 / 50 * y) := fun y => by
    rw [(dev_b f y).2.1, bt_tb, pX_xb]; rfl
  have d3 : ∀ y, dev 2 0 y f = b2f (3 / 5 * f) Astar (13 / 50 * y) := fun y => by
    rw [(dev_b f y).2.2, bt_tb, pX_xb]; rfl
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  have cmax := le_max_left (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0
  have cpos := le_max_right (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0
  simp only [errB]
  generalize max (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0 = C at *
  norm_num at cmax
  -- the part `S v α₁ + S₂ v (α₂)` of the lift choice
  have key : ∀ S S2 : ℝ, 0 ≤ S → S ≤ s 0 → 0 ≤ S2 → _ := fun S S2 hS hS' hS2 =>
    rayB_main h0 h1 Astar (W := w 0) (S := S) (W2 := w 1 + w 2) (S2 := S2) (C := C) w0 hS
      (add_nonneg w1 w2) hS2 (by linarith) cpos hx
  obtain rfl | rfl | rfl := n3 n
  · have k := key 0 (s 1 + s 2) le_rfl s0 (add_nonneg s1 s2)
    simp only [Er, mul_zero, mul_one] at k
    simp only [Fd, Fin.sum_univ_three, ent00, ent01, ent02, ent20, ent21, ent22, ent40, ent41, ent42, entW0, entW2, entW4, lf00, lf01, lf02, m1, m2, d1, d2, d3, mul_zero, mul_one]
    norm_num at k ⊢; linarith
  · have k := key (s 0) 0 s0 le_rfl le_rfl
    simp only [Er, mul_zero, mul_one] at k
    simp only [Fd, Fin.sum_univ_three, ent00, ent01, ent02, ent20, ent21, ent22, ent40, ent41, ent42, entW0, entW2, entW4, lf10, lf11, lf12, m1, m2, d1, d2, d3, mul_zero, mul_one]
    norm_num at k ⊢; linarith
  · have k := key (s 0) 0 s0 le_rfl le_rfl
    simp only [Er, mul_zero, mul_one] at k
    simp only [Fd, Fin.sum_univ_three, ent00, ent01, ent02, ent20, ent21, ent22, ent40, ent41, ent42, entW0, entW2, entW4, lf20, lf21, lf22, m1, m2, d1, d2, d3, mul_zero, mul_one]
    norm_num at k ⊢; linarith

/-- **Chapter 17.** The rays first, then the chord joining their ends. -/
theorem twoRay : TwoRay := by
  intro w s n a b f hw hs ha hb hab hf hf'
  change _ ≤ Fd w s n f a b
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    have := rayA_F n hw hs (x := 0) (by simp) hf hf'
    simp only [draw]; linarith
  have hS : a + b ∈ Icc (0 : ℝ) 1 := ⟨h0.le, hab⟩
  have hA := mul_le_mul_of_nonneg_left (rayA_F n hw hs hS hf hf') (div_nonneg ha h0.le)
  have hB := mul_le_mul_of_nonneg_left (rayB_F n hw hs hS hf hf') (div_nonneg hb h0.le)
  have hC := chordF n hw hs ha hb h0 hab hf hf'
  refine le_trans (le_of_eq ?_) ((sub_le_sub_right (add_le_add hA hB) _).trans hC)
  simp only [draw]
  field_simp
  ring

end KeplerHand.Ch17
