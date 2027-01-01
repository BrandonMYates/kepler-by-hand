module

public import KeplerHand.Ch9Long.Check

/-! Chapter 9, section 9: the identity (8), with all remaining terms of the score. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- the terms outside the angles and the edge, at the lifts without the extra payment -/
noncomputable def rest (F : Dat ℝ) (n : Fin 3) (a b f : ℝ) : ℝ :=
  F.c + F.eta * F.Gl - (F.g - F.m * (13 / 50 * lift n 0 a b)) * F.Gu
  + 13 / 50 * (F.P 0 * lift n 0 a b + F.P 1 * lift n 1 a b + F.P 2 * lift n 2 a b)
  + F.D 0 * (5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
  + F.E * (3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
  + F.H * (3 / 5 * f * (1 - 13 / 100 * (a + 2 * b))) ^ 2
  + F.L * (13 / 50 * (lift n 1 a b + lift n 2 a b)) * (5 / 54 + 3 / 5 * f * (1 - 13 / 100 * (a + 2 * b)))
  - F.D 1 * (13 / 100 * (a + b)) - F.D 2 * (13 / 100 * b)
  - (F.N23 * (13 / 50 * lift n 2 a b) + F.N21 * (13 / 50 * lift n 0 a b)) * (13 / 100 * (a + b))
  - (F.N31 * (13 / 50 * lift n 0 a b) + F.N32 * (13 / 50 * lift n 1 a b)) * (13 / 100 * b)

/-- draws of the remaining terms are exact -/
theorem rest_eq (F : Dat ℝ) (n : Fin 3) (a b f : ℝ) :
    rest F n a b f =
      (1 - a - b) ^ 2 * bern (fun j => rst F n (l1 j) (l2 j) 0 0 0 0) f
      + a ^ 2 * bern (fun j => rst F n (l1 j) (l2 j) 1 0 1 0) f
      + b ^ 2 * bern (fun j => rst F n (l1 j) (l2 j) 0 1 0 1) f
      + 2 * a * b * bern (fun j => rst F n (l1 j) (l2 j) 1 0 0 1) f
      + 2 * (1 - a - b) * a * bern (fun j => rst F n (l1 j) (l2 j) 0 0 1 0) f
      + 2 * (1 - a - b) * b * bern (fun j => rst F n (l1 j) (l2 j) 0 0 0 1) f := by
  fin_cases n <;>
  · simp only [rest, bern, rst, rlin, rbil, lift, l1, l2, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

theorem extra_eq (F : Dat ℝ) (f : ℝ) : F.P 2 - (11 / 50 + 9 / 20 * f) * F.s 2 + F.e1 + 5 / 54 * F.L
    + f * F.e2 = bern (fun j => extra F (l1 j)) f := by
  simp only [bern, extra, l1, Matrix.cons_val]
  ring

/-- (8): the whole lower bound is nonnegative. `x` is the extra lift. -/
theorem total_nonneg (F : Dat ℝ) (θ : Fin 5 → Fin 4 → Fin 4 → ℝ) (n : Fin 3) {a b f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hEA : 0 ≤ F.EA)
    (hk : ∀ k, 0 ≤ bern (col F θ n k) f) :
    0 ≤ (1 - a - b) ^ 2 * bern (angc F θ n 0) f + a ^ 2 * bern (angc F θ n 1) f
      + b ^ 2 * bern (angc F θ n 2) f + 2 * (1 - a - b) * a * bern (angc F θ n 3) f
      + 2 * (1 - a - b) * b * bern (angc F θ n 4) f
      + a * b * (bern (angc F θ n 1) f + bern (angc F θ n 2) f - F.M n)
      - (a + b) * (1 - a - b) * (a * F.EA + b * F.EB) + rest F n a b f
      + ![0, 0, 129 / 50 * (13 / 50) ^ 2 * (a * b)] n *
        (F.P 2 - (11 / 50 + 9 / 20 * f) * F.s 2 + F.e1 + 5 / 54 * F.L + f * F.e2) := by
  have ho : 0 ≤ 1 - a - b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hw : 0 ≤ 1 - 3 / 4 * (1 - a - b) := by linarith
  have H := fun k => hk k
  have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3
  have h4 := H 4; have h5 := H 5; have h6 := H 6; have h7 := H 7
  have key : 0 ≤ (1 - a - b) ^ 2 * bern (col F θ n 0) f + a ^ 2 * bern (col F θ n 1) f
      + (a + b) * b ^ 2 * bern (col F θ n 2) f
      + 2 * a * b * (1 - 3 / 4 * (1 - a - b)) * bern (col F θ n 3) f
      + 2 * (1 - a - b) * a * (1 - b) * bern (col F θ n 4) f
      + 2 * (1 - a - b) ^ 2 * b * bern (col F θ n 5) f
      + (1 - a - b) * b ^ 2 * bern (col F θ n 6) f
      + 2 * (1 - a - b) * a * b * bern (col F θ n 7) f
      + (1 - a - b) * a * F.EA * (1 - (a + b)) := by
    have : 0 ≤ 1 - (a + b) := by linarith
    positivity
  refine key.trans (le_of_eq ?_)
  rw [rest_eq, extra_eq]
  simp only [bern, col, ent6, Matrix.cons_val, Fin.isValue]
  fin_cases n <;>
  · simp only [Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

end KeplerHand.Ch9.LongCheck
