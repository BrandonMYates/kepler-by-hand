module

public import KeplerHand.Ch9Long.TableA
public import KeplerHand.Ch9Long.TableB
public import KeplerHand.Ch9Long.TableC
public import KeplerHand.Ch9Long.Cast
public import KeplerHand.Ch9Long.Poly
public import KeplerHand.Ch9Long.Range

/-! Chapter 9, section 9: the lower bound from Chapters 17, 19, 20 and the table. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck
open KeplerHand.Long

theorem lift_eq (n i : Fin 3) (a b : ℝ) : lift n i a b = lf n i a b := rfl

theorem Low.congr {F : ℝ → ℝ} {c e : Fin 4 → ℝ} (h : Low F c) (he : ∀ j, e j = c j) : Low F e := by
  rw [show e = c from funext he]; exact h

/-- the whole table -/
theorem low_ent (I : Fin 5) : Low (ent I 0) (thR I 0) ∧ Low (ent I 1) (thR I 1) ∧
    Low (ent I 2) (thR I 2) ∧ Low (entU I) (thR I 3) := by
  fin_cases I
  · refine ⟨low00.congr ?_, low01.congr ?_, low02.congr ?_, low03.congr ?_⟩ <;> intro j <;>
      fin_cases j <;> simp [thR, theta, thetaZ]
  · refine ⟨low10.congr ?_, low11.congr ?_, low12.congr ?_, low13.congr ?_⟩ <;> intro j <;>
      fin_cases j <;> simp [thR, theta, thetaZ]
  · refine ⟨low20.congr ?_, low21.congr ?_, low22.congr ?_, low23.congr ?_⟩ <;> intro j <;>
      fin_cases j <;> simp [thR, theta, thetaZ]
  · refine ⟨low30.congr ?_, low31.congr ?_, low32.congr ?_, low33.congr ?_⟩ <;> intro j <;>
      fin_cases j <;> simp [thR, theta, thetaZ]
  · refine ⟨low40.congr ?_, low41.congr ?_, low42.congr ?_, low43.congr ?_⟩ <;> intro j <;>
      fin_cases j <;> simp [thR, theta, thetaZ]

theorem lft_nonneg (n i : Fin 3) (I : Fin 5) : (0 : ℝ) ≤ lft n i I := by
  fin_cases n <;> fin_cases i <;> fin_cases I <;> simp [lft, lift]

/-- one of the five entries, angles and edge together -/
theorem entW_eq (w s : Fin 3 → ℝ) (n : Fin 3) (I : Fin 5) (f : ℝ) : entW w s n I f =
    (w 0 * ent I 0 f + s 0 * (13 / 50) * (lft n 0 I * ent (base I) 0 f)) +
    (w 1 * ent I 1 f + s 1 * (13 / 50) * (lft n 1 I * ent (base I) 1 f)) +
    (w 2 * ent I 2 f + s 2 * (13 / 50) * (lft n 2 I * ent (base I) 2 f)) := by
  unfold entW
  rw [Fin.sum_univ_three]
  fin_cases I <;>
    simp only [lft, base, lift_eq, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

theorem low_entry (D : Dat ℝ) (n : Fin 3) (I : Fin 5) (hw : ∀ i, 0 ≤ D.w i) (hs : ∀ i, 0 ≤ D.s i)
    (hA : 0 ≤ D.A) : Low (fun f => entW D.w D.s n I f + D.A * entU I f) (angc D thR n I) := by
  have h := low_ent I
  have k := low_ent (base I)
  have p : ∀ i, 0 ≤ D.s i * (13 / 50) := fun i => mul_nonneg (hs i) (by norm_num)
  have H := (((((h.1.smul (hw 0)).add ((k.1.smul (lft_nonneg n 0 I)).smul (p 0))).add
    ((h.2.1.smul (hw 1)).add ((k.2.1.smul (lft_nonneg n 1 I)).smul (p 1)))).add
    ((h.2.2.1.smul (hw 2)).add ((k.2.2.1.smul (lft_nonneg n 2 I)).smul (p 2)))).add
    (h.2.2.2.smul hA))
  have e : (fun f => entW D.w D.s n I f + D.A * entU I f) = _ :=
    funext fun f => congrArg (· + D.A * entU I f) (entW_eq D.w D.s n I f)
  rw [e]
  exact H

/-- the lower bound for the angular part, the edge and all other terms -/
theorem core (T17 : TwoRay) (T19 : EdgeRay) (D : Dat ℝ) (n : Fin 3) {a b f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (hw : ∀ i, 0 ≤ D.w i) (hs : ∀ i, 0 ≤ D.s i) (hA : 0 ≤ D.A)
    (hG : ∀ I, bern (angc D thR n I) f ≤ entW D.w D.s n I f + D.A * entU I f)
    (hk : ∀ k, 0 ≤ bern (col D thR n k) f)
    (eM : errM D.w D.s n ≤ D.M n) (eA : errA D.w D.s ≤ D.EA) (eB : errB D.w D.s ≤ D.EB) :
    0 ≤ (D.w 0 + D.s 0 * (13 / 50 * lf n 0 a b)) * dev 0 a b f
      + (D.w 1 + D.s 1 * (13 / 50 * lf n 1 a b)) * dev 1 a b f
      + (D.w 2 + D.s 2 * (13 / 50 * lf n 2 a b)) * dev 2 a b f
      + D.A * edgeU a b f + rest D n a b f
      + ![0, 0, 129 / 50 * (13 / 50) ^ 2 * (a * b)] n *
        (D.P 2 - (11 / 50 + 9 / 20 * f) * D.s 2 + D.e1 + 5 / 54 * D.L + f * D.e2) := by
  have ho : 0 ≤ 1 - a - b := by linarith
  have hEA : 0 ≤ D.EA := by
    refine le_trans ?_ eA
    unfold errA; have := hw 0; have := hs 0; positivity
  have t := T17 D.w D.s n a b f hw hs ha hb hab h0 h1
  have u := mul_le_mul_of_nonneg_left (T19 a b f ha hb hab h0 h1) hA
  have z := total_nonneg D thR n ha hb hab hEA hk
  rw [Fin.sum_univ_three] at t
  unfold draw at t u
  have g0 := mul_le_mul_of_nonneg_left (hG 0) (sq_nonneg (1 - a - b))
  have g1 := mul_le_mul_of_nonneg_left (hG 1) (sq_nonneg a)
  have g2 := mul_le_mul_of_nonneg_left (hG 2) (sq_nonneg b)
  have g3 := mul_le_mul_of_nonneg_left (hG 3) (by positivity : 0 ≤ 2 * (1 - a - b) * a)
  have g4 := mul_le_mul_of_nonneg_left (hG 4) (by positivity : 0 ≤ 2 * (1 - a - b) * b)
  have g5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hG 1) (hG 2)) (neg_le_neg eM))
    (by positivity : 0 ≤ a * b)
  have g6 := mul_le_mul_of_nonneg_left eA (by positivity : 0 ≤ (a + b) * (1 - a - b) * a)
  have g7 := mul_le_mul_of_nonneg_left eB (by positivity : 0 ≤ (a + b) * (1 - a - b) * b)
  norm_num at t
  nlinarith only [t, u, z, g0, g1, g2, g3, g4, g5, g6, g7]

end KeplerHand.Ch9.LongCheck
