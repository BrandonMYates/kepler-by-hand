module

public import KeplerHand.Ch9Long.Paper

/-! Chapter 9, section 9, "A direct condition on the weights": condition (W), the bound (B), its table,
and the chord property of every contribution. All rational. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- the forms `P = 3I - 2L - R` (`r = 0`) and `Q = 3J - L - 2R` (`r = 1`) of (C) -/
def fPQ (r : Fin 2) (c : Fin 4 → ℚ) : ℚ := ![3 * c 1 - 2 * c 0 - c 3, 3 * c 2 - c 0 - 2 * c 3] r
/-- the bounds `(t, l, u, v)` for the blocks `O, A, B, OA, OB, AB`, with three millionths subtracted -/
def tluv (r : Fin 2) (I : Fin 6) (i : Fin 4) : ℚ :=
  let b := fun I => fPQ r (theta I i) - 3 / 1000000
  ![b 0, b 1, b 2, b 3, b 4, (b 1 + b 2) / 2] I
/-- `π` -/
def piN : Fin 6 → ℚ := ![1, (87 / 100) ^ 2, (74 / 100) ^ 2, 87 / 100, 74 / 100, 87 / 100 * (74 / 100)]
/-- the bound (B), with `p = .14` in general and `p = .47` for `CAB` -/
def BB (r : Fin 2) (I : Fin 6) (p x y h : ℚ) : ℚ :=
  tluv r I 0 * x + p * max (tluv r I 1) (tluv r I 2) + (1 - p) * min (tluv r I 1) (tluv r I 2)
    + tluv r I 3 * y - 9 / 25 * piN I * h
/-- the first two lines of the printed table, unit `10⁻⁴` -/
def rowW : Fin 2 → Fin 6 → ℚ := ![![155, 31, 133, 74, 167, 111], ![20, 56, 17, 59, 117, 40]]
/-- the lines for `CAB` -/
def rowCAB : Fin 2 → Fin 6 → ℤ := ![![1087, 789, 693, 918, 800, 737], ![-40, 105, 710, 3, 172, 404]]

/-- signs in the table, and the coefficient of `h` after inserting the bound for `y` -/
theorem tluv_signs : ∀ r I, tluv r I 0 < 0 ∧ tluv r I 3 < 0 ∧ 0 < tluv r I 1 ∧ 0 < tluv r I 2 ∧
    -(28 * tluv r I 3) / 37 - 9 / 25 * piN I < 0 := by decide +kernel
/-- at `OA`, `OB` the lift at corner 1 multiplies the coefficient from `O` -/
theorem tluv_O : ∀ r, tluv r 3 0 ≤ tluv r 0 0 ∧ tluv r 4 0 ≤ tluv r 0 0 := by decide +kernel
/-- the printed table: the smaller value at `x = .4, .8` with `h = .1`, rounded down -/
theorem tableW : ∀ r I, (rowW r I / 10000 ≤ BB r I (7 / 50) (2 / 5) ((20 - 16 * (2 / 5) - 28 * (1 / 10)) / 37) (1 / 10) ∧
      rowW r I / 10000 ≤ BB r I (7 / 50) (4 / 5) ((20 - 16 * (4 / 5) - 28 * (1 / 10)) / 37) (1 / 10)) ∧
    min (BB r I (7 / 50) (2 / 5) ((20 - 16 * (2 / 5) - 28 * (1 / 10)) / 37) (1 / 10))
      (BB r I (7 / 50) (4 / 5) ((20 - 16 * (4 / 5) - 28 * (1 / 10)) / 37) (1 / 10)) < (rowW r I + 1) / 10000 := by
  decide +kernel

/-- Condition (W) makes (B) at least the printed value. -/
theorem BB_ge (r : Fin 2) (I : Fin 6) {x y h : ℚ} (x0 : 2 / 5 ≤ x) (x1 : x ≤ 4 / 5) (h1 : h ≤ 1 / 10)
    (hW : 16 * x + 37 * y + 28 * h ≤ 20) : rowW r I / 10000 ≤ BB r I (7 / 50) x y h := by
  obtain ⟨-, s3, -, -, s5⟩ := tluv_signs r I
  obtain ⟨⟨a, b⟩, -⟩ := tableW r I
  have e1 := mul_le_mul_of_nonpos_left (by linarith : y ≤ (20 - 16 * x - 28 * h) / 37) s3.le
  have e2 := mul_le_mul_of_nonpos_left h1 s5.le
  have k1 := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 4 / 5 - x)
  have k2 := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ x - 2 / 5)
  unfold BB at k1 k2 ⊢
  linarith

/-- (W) for the data of an ordered face, after multiplying by `S₀ = w₂ + w₃` -/
def condW (F : Dat ℚ) : Prop :=
  let S := F.w 1 + F.w 2
  0 < S ∧ 7 / 50 * S ≤ F.w 1 ∧ 7 / 50 * S ≤ F.w 2 ∧
    2 / 5 ≤ (F.w 0 + 13 / 50 * F.s 0) / S ∧ (F.w 0 + 13 / 50 * F.s 0) / S ≤ 4 / 5 ∧ F.H / S ≤ 1 / 10 ∧
    16 * ((F.w 0 + 13 / 50 * F.s 0) / S) + 37 * (F.A / S) + 28 * (F.H / S) ≤ 20
instance (F : Dat ℚ) : Decidable (condW F) := by unfold condW; infer_instance
/-- the first ten orders of the final table satisfy (W) -/
theorem condW_ten : ∀ r ∈ easyRows, r.1 ≠ (.C, .A, .B) →
    condW (dat r.1.1 r.1.2.1 r.1.2.2) ∧ condW (dat r.1.1 r.1.2.2 r.1.2.1) := by decide +kernel

/-- which block a term `O, A, B, W, U, V` uses -/
def blk : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

theorem fPQ_add (r : Fin 2) (c d : Fin 4 → ℚ) : fPQ r (fun j => c j + d j) = fPQ r c + fPQ r d := by
  fin_cases r <;> simp only [fPQ, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

theorem fPQ_angc (F : Dat ℚ) (r : Fin 2) (n : Fin 3) (I : Fin 5) : fPQ r (angc F theta n I) =
    F.w 0 * fPQ r (theta I 0) + F.s 0 * (13 / 50) * (lft n 0 I * fPQ r (theta (base I) 0)) +
    (F.w 1 * fPQ r (theta I 1) + F.s 1 * (13 / 50) * (lft n 1 I * fPQ r (theta (base I) 1))) +
    (F.w 2 * fPQ r (theta I 2) + F.s 2 * (13 / 50) * (lft n 2 I * fPQ r (theta (base I) 2))) +
    F.A * fPQ r (theta I 3) := by
  fin_cases r <;> simp only [fPQ, angc, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

/-- the largest lift factor at corner 1: none at `O`, half at `OA`, `OB` -/
def top (I : Fin 6) : ℚ := ![0, 1, 1, 1 / 2, 1 / 2, 1] I
theorem lft_top : ∀ (n : Fin 3) (I : Fin 5), (lft n 0 I : ℚ) ≤ top (I.castLE (by decide)) := by decide +kernel
theorem top_le : ∀ I, top I ≤ 1 := by decide +kernel
theorem lft_mem (n i : Fin 3) (I : Fin 5) : (0 : ℚ) ≤ lft n i I ∧ (lft n i I : ℚ) ≤ 1 := by
  revert n i I; decide +kernel
theorem tluv_blk : ∀ (r : Fin 2) (I : Fin 5) (i : Fin 4),
    tluv r (I.castLE (by decide)) i ≤ fPQ r (theta I i) := by decide +kernel
theorem fPQ_base : ∀ (r : Fin 2) (I : Fin 5), tluv r (I.castLE (by decide)) 0 ≤ fPQ r (theta (base I) 0) ∧
    0 ≤ fPQ r (theta (base I) 1) ∧ 0 ≤ fPQ r (theta (base I) 2) := by decide +kernel

/-- the angles and the edge at one of the five entries. A lift at corner 2 or 3 helps; at `OA`, `OB` the
lift at corner 1 multiplies the coefficient from `O`, which is not smaller. -/
theorem fPQ_angc_ge {F : Dat ℚ} (hw : ∀ i, 0 ≤ F.w i) (hs : ∀ i, 0 ≤ F.s i) (hA : 0 ≤ F.A) (r : Fin 2)
    (n : Fin 3) (I : Fin 5) :
    tluv r (I.castLE (by decide)) 0 * (F.w 0 + top (I.castLE (by decide)) * (13 / 50) * F.s 0) + tluv r (I.castLE (by decide)) 1 * F.w 1
      + tluv r (I.castLE (by decide)) 2 * F.w 2 + tluv r (I.castLE (by decide)) 3 * F.A
      ≤ fPQ r (angc F theta n I) := by
  rw [fPQ_angc]
  obtain ⟨b0, b1, b2⟩ := fPQ_base r I
  obtain ⟨t0, -, -, -, -⟩ := tluv_signs r (I.castLE (by decide))
  have h0 := mul_le_mul_of_nonneg_left (tluv_blk r I 0) (hw 0)
  have h1 := mul_le_mul_of_nonneg_left (tluv_blk r I 1) (hw 1)
  have h2 := mul_le_mul_of_nonneg_left (tluv_blk r I 2) (hw 2)
  have h3 := mul_le_mul_of_nonneg_left (tluv_blk r I 3) hA
  have l0 := (lft_mem n 0 I).1
  have l1 := lft_top n I
  have k0 : tluv r (I.castLE (by decide)) 0 * top (I.castLE (by decide)) ≤ lft n 0 I * fPQ r (theta (base I) 0) := by
    have a1 := mul_le_mul_of_nonneg_left b0 l0
    have a2 := mul_le_mul_of_nonpos_right l1 t0.le
    linarith
  have k1 := mul_nonneg (mul_nonneg (hs 1) (by norm_num : (0 : ℚ) ≤ 13 / 50))
    (mul_nonneg (lft_mem n 1 I).1 b1)
  have k2 := mul_nonneg (mul_nonneg (hs 2) (by norm_num : (0 : ℚ) ≤ 13 / 50))
    (mul_nonneg (lft_mem n 2 I).1 b2)
  have k3 := mul_le_mul_of_nonneg_left k0 (mul_nonneg (hs 0) (by norm_num : (0 : ℚ) ≤ 13 / 50))
  linarith

/-- all remaining terms but `H₁` are affine in `f` -/
theorem fPQ_rst (F : Dat ℚ) (r : Fin 2) (n : Fin 3) (a b a' b' : ℚ) :
    fPQ r (fun j => rst F n (l1 j) (l2 j) a b a' b') =
      -(9 / 25 * ((1 - 13 / 100 * (a + 2 * b)) * (1 - 13 / 100 * (a' + 2 * b'))) * F.H) := by
  fin_cases r <;> simp only [fPQ, rst, rlin, rbil, l1, l2, Matrix.cons_val, Fin.isValue, Fin.zero_eta,
    Fin.mk_one] <;> ring
theorem fPQ_const (r : Fin 2) (c : ℚ) : fPQ r (fun _ => c) = 0 := by
  fin_cases r <;> simp only [fPQ, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring
theorem fPQ_extra (F : Dat ℚ) (r : Fin 2) : fPQ r (fun j => extra F (l1 j)) = 0 := by
  fin_cases r <;> simp only [fPQ, extra, l1, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring
theorem fPQ_smul (r : Fin 2) (q : ℚ) (c : Fin 4 → ℚ) : fPQ r (fun j => q * c j) = q * fPQ r c := by
  fin_cases r <;> simp only [fPQ, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> ring

theorem tluv_AB (r : Fin 2) (i : Fin 4) : tluv r 5 i = (tluv r 1 i + tluv r 2 i) / 2 := rfl

/-- the forms of a contribution are at least `S₀` times (B) -/
theorem fPQ_ge {F : Dat ℚ} (hw : ∀ i, 0 ≤ F.w i) (hs : ∀ i, 0 ≤ F.s i) (hA : 0 ≤ F.A) (r : Fin 2)
    (n : Fin 3) (k : Fin 6) :
    tluv r (blk k) 0 * (F.w 0 + top (blk k) * (13 / 50) * F.s 0) + tluv r (blk k) 1 * F.w 1 + tluv r (blk k) 2 * F.w 2
      + tluv r (blk k) 3 * F.A - 9 / 25 * piN (blk k) * F.H ≤ fPQ r (fun j => ent6 F theta n j k) := by
  have g := fPQ_angc_ge hw hs hA r n
  fin_cases k
  · have e : fPQ r (fun j => ent6 F theta n j 0) = _ :=
      fPQ_add r (angc F theta n 0) (fun j => rst F n (l1 j) (l2 j) 0 0 0 0)
    have h : tluv r 0 0 * (F.w 0 + 0 * (13 / 50) * F.s 0) + tluv r 0 1 * F.w 1 + tluv r 0 2 * F.w 2
      + tluv r 0 3 * F.A ≤ _ := g 0
    rw [fPQ_rst] at e
    show tluv r 0 0 * (F.w 0 + 0 * (13 / 50) * F.s 0) + tluv r 0 1 * _ + tluv r 0 2 * _ + tluv r 0 3 * _ - 9 / 25 * 1 * _ ≤
      fPQ r (fun j => ent6 F theta n j 0)
    rw [e]; linarith
  · have e : fPQ r (fun j => ent6 F theta n j 1) = _ :=
      fPQ_add r (angc F theta n 1) (fun j => rst F n (l1 j) (l2 j) 1 0 1 0)
    have h : tluv r 1 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 1 1 * F.w 1 + tluv r 1 2 * F.w 2
      + tluv r 1 3 * F.A ≤ _ := g 1
    rw [fPQ_rst] at e
    show tluv r 1 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 1 1 * _ + tluv r 1 2 * _ + tluv r 1 3 * _ - 9 / 25 * (87 / 100) ^ 2 * _ ≤
      fPQ r (fun j => ent6 F theta n j 1)
    rw [e]; linarith
  · have e : fPQ r (fun j => ent6 F theta n j 2) = _ :=
      fPQ_add r (angc F theta n 2) (fun j => rst F n (l1 j) (l2 j) 0 1 0 1)
    have h : tluv r 2 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 2 1 * F.w 1 + tluv r 2 2 * F.w 2
      + tluv r 2 3 * F.A ≤ _ := g 2
    rw [fPQ_rst] at e
    show tluv r 2 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 2 1 * _ + tluv r 2 2 * _ + tluv r 2 3 * _ - 9 / 25 * (74 / 100) ^ 2 * _ ≤
      fPQ r (fun j => ent6 F theta n j 2)
    rw [e]; linarith
  · have e : fPQ r (fun j => ent6 F theta n j 3) = 1 / 2 * fPQ r (angc F theta n 1)
        + 1 / 2 * fPQ r (angc F theta n 2) + fPQ r (fun _ => -F.M n / 2)
        + fPQ r (fun j => rst F n (l1 j) (l2 j) 1 0 0 1)
        + (![0, 0, 129 / 50 * (13 / 50) ^ 2 / 2] : Fin 3 → ℚ) n * fPQ r (fun j => extra F (l1 j)) := by
      rw [← fPQ_smul, ← fPQ_smul, ← fPQ_smul, ← fPQ_add, ← fPQ_add, ← fPQ_add, ← fPQ_add]
      congr 1; funext j
      fin_cases n <;> simp only [ent6, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> ring
    rw [fPQ_extra, fPQ_const, fPQ_rst] at e
    have h1 : tluv r 1 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 1 1 * F.w 1 + tluv r 1 2 * F.w 2
      + tluv r 1 3 * F.A ≤ _ := g 1
    have h2 : tluv r 2 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 2 1 * F.w 1 + tluv r 2 2 * F.w 2
      + tluv r 2 3 * F.A ≤ _ := g 2
    show tluv r 5 0 * (F.w 0 + 1 * (13 / 50) * F.s 0) + tluv r 5 1 * _ + tluv r 5 2 * _ + tluv r 5 3 * _
      - 9 / 25 * (87 / 100 * (74 / 100)) * _ ≤ fPQ r (fun j => ent6 F theta n j 3)
    rw [e]; simp only [tluv_AB]; linarith
  · have e : fPQ r (fun j => ent6 F theta n j 4) = fPQ r (angc F theta n 3)
        + fPQ r (fun j => rst F n (l1 j) (l2 j) 0 0 1 0) + fPQ r (fun _ => -F.EA / 2) := by
      rw [← fPQ_add, ← fPQ_add]
      congr 1; funext j
      simp only [ent6, Matrix.cons_val, Fin.isValue]; ring
    rw [fPQ_const, fPQ_rst] at e
    have h : tluv r 3 0 * (F.w 0 + (1 / 2) * (13 / 50) * F.s 0) + tluv r 3 1 * F.w 1 + tluv r 3 2 * F.w 2
      + tluv r 3 3 * F.A ≤ _ := g 3
    show tluv r 3 0 * (F.w 0 + (1 / 2) * (13 / 50) * F.s 0) + tluv r 3 1 * _ + tluv r 3 2 * _ + tluv r 3 3 * _ - 9 / 25 * (87 / 100) * _ ≤
      fPQ r (fun j => ent6 F theta n j 4)
    rw [e]; linarith
  · have e : fPQ r (fun j => ent6 F theta n j 5) = _ :=
      fPQ_add r (angc F theta n 4) (fun j => rst F n (l1 j) (l2 j) 0 0 0 1)
    have h : tluv r 4 0 * (F.w 0 + (1 / 2) * (13 / 50) * F.s 0) + tluv r 4 1 * F.w 1 + tluv r 4 2 * F.w 2
      + tluv r 4 3 * F.A ≤ _ := g 4
    rw [fPQ_rst] at e
    show tluv r 4 0 * (F.w 0 + (1 / 2) * (13 / 50) * F.s 0) + tluv r 4 1 * _ + tluv r 4 2 * _ + tluv r 4 3 * _ - 9 / 25 * (74 / 100) * _ ≤
      fPQ r (fun j => ent6 F theta n j 5)
    rw [e]; linarith

theorem rowW_nonneg : ∀ (r : Fin 2) (k : Fin 6), (0 : ℚ) ≤ rowW r (blk k) / 10000 := by decide +kernel

/-- the least of `l w₂ + u w₃` at a given minimal share `p` -/
theorem share_le {p w v : ℚ} (m1 : p * (w + v) ≤ w) (m2 : p * (w + v) ≤ v) (l u : ℚ) :
    (p * max l u + (1 - p) * min l u) * (w + v) ≤ l * w + u * v := by
  rcases le_total l u with q | q
  · rw [max_eq_right q, min_eq_left q]
    nlinarith [mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 m2)]
  · rw [max_eq_left q, min_eq_right q]
    nlinarith [mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 m1)]

/-- (W) puts every contribution above its endpoint chord. -/
theorem chord_of_W {F : Dat ℚ} (hw : ∀ i, 0 ≤ F.w i) (hs : ∀ i, 0 ≤ F.s i) (hA : 0 ≤ F.A) (hW : condW F)
    (r : Fin 2) (n : Fin 3) (k : Fin 6) : 0 ≤ fPQ r (fun j => ent6 F theta n j k) := by
  obtain ⟨S0, m1, m2, x0, x1, h1, h2⟩ := hW
  have hl := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right (top_le (blk k))
    (mul_nonneg (by norm_num : (0 : ℚ) ≤ 13 / 50) (hs 0))) (tluv_signs r (blk k)).1.le
  refine le_trans ?_ (le_trans (by linarith [hl]) (fPQ_ge hw hs hA r n k) :
    tluv r (blk k) 0 * (F.w 0 + 13 / 50 * F.s 0) + tluv r (blk k) 1 * F.w 1 + tluv r (blk k) 2 * F.w 2
      + tluv r (blk k) 3 * F.A - 9 / 25 * piN (blk k) * F.H ≤ _)
  have b := BB_ge r (blk k) x0 x1 h1 h2
  have b0 : (0 : ℚ) ≤ rowW r (blk k) / 10000 := rowW_nonneg r k
  have b1 := mul_nonneg (b0.trans b) S0.le
  obtain ⟨X, hX⟩ : ∃ X, X = (F.w 0 + 13 / 50 * F.s 0) / (F.w 1 + F.w 2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = F.A / (F.w 1 + F.w 2) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = F.H / (F.w 1 + F.w 2) := ⟨_, rfl⟩
  have eX : F.w 0 + 13 / 50 * F.s 0 = X * (F.w 1 + F.w 2) := by rw [hX, div_mul_cancel₀ _ S0.ne']
  have eV : F.A = V * (F.w 1 + F.w 2) := by rw [hV, div_mul_cancel₀ _ S0.ne']
  have eh : F.H = h * (F.w 1 + F.w 2) := by rw [hh, div_mul_cancel₀ _ S0.ne']
  rw [← hX, ← hV, ← hh] at b1
  rw [eX, eV, eh]
  have e := share_le m1 m2 (tluv r (blk k) 1) (tluv r (blk k) 2)
  unfold BB at b1
  linarith

/-- the numbers `t x + .47 max + .53 min + v y - .36 π h`, times `S₀`, for `CAB`, with half a lift at `OA`, `OB`
and none at `O` in `x`: the printed lines -/
theorem tableCAB : ∀ F ∈ [dat .C .A .B, dat .C .B .A], ∀ r I,
    let S := F.w 1 + F.w 2
    let x := (F.w 0 + top I * (13 / 50) * F.s 0) / S
    47 / 100 * S ≤ F.w 1 ∧ 47 / 100 * S ≤ F.w 2 ∧
    (rowCAB r I : ℚ) / 10000 ≤ S * BB r I (47 / 100) x (F.A / S) (F.H / S) ∧
    S * BB r I (47 / 100) x (F.A / S) (F.H / S) < (rowCAB r I + 1) / 10000 := by decide +kernel
theorem signCAB : ∀ F ∈ [dat .C .A .B, dat .C .B .A], (∀ i, 0 ≤ F.w i) ∧ (∀ i, 0 ≤ F.s i) ∧ 0 ≤ F.A ∧
    0 < F.w 1 + F.w 2 := by decide +kernel
theorem rowCAB_ge : ∀ k : Fin 6, (0 : ℚ) ≤ (rowCAB 0 (blk k) : ℚ) / 10000 ∧
    (if k = 0 then -(4 / 1000) else 0 : ℚ) ≤ (rowCAB 1 (blk k) : ℚ) / 10000 := by decide +kernel
/-- (B), with the shares `.47, .53` and the actual lifts, bounds the forms for `CAB` by the printed lines -/
theorem CAB_ge {F : Dat ℚ} (hF : F ∈ [dat .C .A .B, dat .C .B .A]) (r : Fin 2) (n : Fin 3) (k : Fin 6) :
    (rowCAB r (blk k) : ℚ) / 10000 ≤ fPQ r (fun j => ent6 F theta n j k) := by
  obtain ⟨hw, hs, hA, S0⟩ := signCAB F hF
  obtain ⟨m1, m2, b, -⟩ := tableCAB F hF r (blk k)
  refine b.trans (le_trans ?_ (fPQ_ge hw hs hA r n k))
  have e := share_le m1 m2 (tluv r (blk k) 1) (tluv r (blk k) 2)
  have h : ∀ X Y Z p : ℚ, (F.w 1 + F.w 2) * BB r (blk k) p (X / (F.w 1 + F.w 2)) (Y / (F.w 1 + F.w 2))
      (Z / (F.w 1 + F.w 2)) = tluv r (blk k) 0 * X + (p * max (tluv r (blk k) 1) (tluv r (blk k) 2)
        + (1 - p) * min (tluv r (blk k) 1) (tluv r (blk k) 2)) * (F.w 1 + F.w 2) + tluv r (blk k) 3 * Y
        - 9 / 25 * piN (blk k) * Z := by
    intro X Y Z p; unfold BB; field_simp; ring
  rw [h]; linarith
/-- for `CAB` only `O` has a loss, in the second form -/
theorem chord_CAB : ∀ F ∈ [dat .C .A .B, dat .C .B .A], ∀ n k,
    0 ≤ fPQ 0 (fun j => ent6 F theta n j k) ∧
    (if k = 0 then -(4 / 1000) else 0) ≤ fPQ 1 (fun j => ent6 F theta n j k) := fun _ hF n k =>
  ⟨(rowCAB_ge k).1.trans (CAB_ge hF 0 n k), (rowCAB_ge k).2.trans (CAB_ge hF 1 n k)⟩

end KeplerHand.Ch9.LongCheck
