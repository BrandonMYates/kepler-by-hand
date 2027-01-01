module

public import KeplerHand.Ch9Long.Data
public import KeplerHand.Contracts.Ch9Long

/-! Chapter 9, section 9: from the rational data to the real data. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- the same data over `ℝ` -/
noncomputable def toR (F : Dat ℚ) : Dat ℝ where
  c := F.c
  w := fun i => F.w i
  s := fun i => F.s i
  g := F.g
  m := F.m
  P := fun i => F.P i
  A := F.A
  D := fun i => F.D i
  E := F.E
  H := F.H
  L := F.L
  N23 := F.N23
  N21 := F.N21
  N31 := F.N31
  N32 := F.N32
  eta := F.eta
  EA := F.EA
  EB := F.EB
  M := fun i => F.M i
  e1 := F.e1
  e2 := F.e2
  Gl := F.Gl
  Gu := F.Gu

noncomputable def thR (I : Fin 5) (i j : Fin 4) : ℝ := (theta I i j : ℚ)

theorem l1_cast (j) : ((l1 j : ℚ) : ℝ) = l1 j := by fin_cases j <;> simp [l1]
theorem l2_cast (j) : ((l2 j : ℚ) : ℝ) = l2 j := by fin_cases j <;> simp [l2]
theorem lift_cast (n i) (a b : ℚ) : ((lift n i a b : ℚ) : ℝ) = lift n i (a : ℝ) (b : ℝ) := by
  fin_cases n <;> fin_cases i <;> simp [lift]
theorem lft_cast (n i I) : ((lft n i I : ℚ) : ℝ) = lft n i I := by
  have h := lift_cast n i 1 0
  have k := lift_cast n i 0 1
  push_cast at h k
  fin_cases I <;> simp [lft, h, k]
theorem angc_cast (F n I j) : ((angc F theta n I j : ℚ) : ℝ) = angc (toR F) thR n I j := by
  simp only [angc, toR, thR]; push_cast; simp only [lft_cast]
theorem rst_cast (F n) (l q a b a' b' : ℚ) : ((rst F n l q a b a' b' : ℚ) : ℝ) =
    rst (toR F) n (l : ℝ) q a b a' b' := by
  simp only [rst, rlin, rbil, toR]; push_cast; simp only [lift_cast]
theorem extra_cast (F) (l : ℚ) : ((extra F l : ℚ) : ℝ) = extra (toR F) (l : ℝ) := by
  simp only [extra, toR]; push_cast; rfl
theorem ent6_cast (F n j k) : ((ent6 F theta n j k : ℚ) : ℝ) = ent6 (toR F) thR n j k := by
  have r := fun a b a' b' => rst_cast F n (l1 j) (l2 j) a b a' b'
  simp only [l1_cast, l2_cast] at r
  have x := extra_cast F (l1 j)
  rw [l1_cast] at x
  have r1 := r 0 0 0 0; have r2 := r 1 0 1 0; have r3 := r 0 1 0 1; have r4 := r 1 0 0 1
  have r5 := r 0 0 1 0; have r6 := r 0 0 0 1
  push_cast at r1 r2 r3 r4 r5 r6
  fin_cases k <;> simp only [ent6, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · push_cast; rw [angc_cast, r1]
  · push_cast; rw [angc_cast, r2]
  · push_cast; rw [angc_cast, r3]
  · push_cast; rw [angc_cast, angc_cast, r4]
    congr 1
    fin_cases n
    · simp
    · simp
    · simp only [Matrix.cons_val, Fin.isValue, Fin.reduceFinMk]; push_cast; rw [x]
  · push_cast; rw [angc_cast, r5]; rfl
  · push_cast; rw [angc_cast, r6]
theorem col_cast (F n k j) : ((col F theta n k j : ℚ) : ℝ) = col (toR F) thR n k j := by
  fin_cases k <;> simp only [col, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    push_cast <;> simp only [ent6_cast] <;> rfl

theorem vert_cast (l k) : vert l k = (vertQ l k : ℚ) := by
  cases l <;> fin_cases k <;> simp [vert, vertQ]
theorem cT_cast (x y z) : cT x y z = (cTQ x y z : ℚ) := by
  unfold cT cTQ; split_ifs <;> simp
theorem price₀_cast (x y z) : price₀ x y z = (priceQ₀ x y z : ℚ) := by
  cases x <;> cases y <;> cases z <;> simp [price₀, priceQ₀]
theorem price_cast (x y z) : price x y z = (priceQ x y z : ℚ) := by
  unfold price priceQ; rw [price₀_cast, price₀_cast]; push_cast; rfl
theorem edge₀_cast (x y z i) : edge₀ x y z i = (edge₀Q x y z i : ℚ) := by
  cases x <;> cases y <;> cases z <;>
    first
    | (simp [edge₀, edge₀Q]; done)
    | (fin_cases i <;> simp [edge₀, edge₀Q])
theorem edge_cast (x y z i) : edge x y z i = (edgeQ x y z i : ℚ) := by
  cases x <;> cases y <;> simp only [edge, edgeQ, edge₀_cast]

end KeplerHand.Ch9.LongCheck
