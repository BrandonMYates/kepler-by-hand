module

public import KeplerHand.Ch9Short.Table

/-! `short.tex`, "Two independent draws" (the table of the nine pairs) and "Checking the pairs by hand",
by the route of the paper. Only the scores in rows 1, 3, 4 and one combined inequality are evaluated for each
order; rows 2, 5, 6, 7, 8, 9 are deduced. Corners 1, 2, 3 of the paper are `0, 1, 2 : Fin 3`.

* `pairTable`: the table of `A', B'`
* `row5`: row 5 against the mean of rows 3 and 8
* `diffTable`: the table `X, Y, U, V` (tenths)
* `minTable`: the minima by face (hundredths) and the minima in rows 1, 3, 4 (units `10⁻⁷`)
* `closest`: the closest entry, row 3 in order `BBD`
* `rows_nonneg`: all nine rows; `pairs_nonneg`: all pairs of nodes. -/

@[expose] public section

namespace KeplerHand.Short
open Ch9 Finset

/-! ### The table of pairs -/

/-- nodes `p, q` of the rows; `4` is `S₁₂` and `5` is `S₂₁` -/
def rp : Fin 9 → Fin 6 := ![0, 0, 1, 1, 4, 4, 4, 4, 4]
def rq : Fin 9 → Fin 6 := ![1, 4, 1, 2, 1, 2, 3, 4, 5]
def rA : Fin 9 → Fin 3 → ℤ := ![![26000, -26000, -26000], ![13000, -39000, 13000],
  ![66646, -63166, -63166], ![2250, 2250, -52378], ![46320, -71900, -17272],
  ![-6484, -18070, -6484], ![-17272, -71900, 46320], ![24266, -82362, 24266],
  ![-28538, -28538, 35054]]
def rB : Fin 9 → Fin 3 → ℤ := ![![0, 0, 0], ![0, 0, 0], ![52000, 0, 0], ![-31583, -31583, 0],
  ![38133, 0, 0], ![-31583, -43716, 0], ![-31583, 0, 12133], ![24266, 0, 0],
  ![-43716, -43716, 0]]
theorem pairTable : ∀ l i, Ap (rp l) (rq l) i = rA l i ∧ Bp (rp l) (rq l) i = rB l i := by
  decide +kernel

/-! ### Exact values `a √2 + b` -/

noncomputable def val (a b : ℤ) : ℝ := a * √2 + b
/-- a sufficient test for `0 ≤ a √2 + b` with the bounds on `√2` of Section 4 -/
def nn (a b : ℤ) : Bool :=
  decide (0 ≤ 141421356237309 * a + 10 ^ 14 * b ∧ 0 ≤ 141421356237310 * a + 10 ^ 14 * b)
theorem val_nonneg {a b : ℤ} (h : nn a b = true) : 0 ≤ val a b := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have h1' : (0 : ℝ) ≤ 141421356237309 * a + 10 ^ 14 * b := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ 141421356237310 * a + 10 ^ 14 * b := by exact_mod_cast h2
  unfold val
  rcases le_total (0 : ℝ) a with h | h
  · nlinarith [mul_le_mul_of_nonneg_right sqrt2_lo h]
  · nlinarith [mul_le_mul_of_nonpos_right sqrt2_hi h]

/-- angular part of row `l` at corner `i`, in units of `10⁻⁹` of the scaled score -/
def Dat.T (d : Dat) (l : Fin 9) (i : Fin 3) : ℤ := d.V i (rA l i) (rB l i)
/-- polynomial part of row `l`: the coefficient of `√2` -/
def Dat.Q (d : Dat) (l : Fin 9) : ℤ := 3000 * d.J (rp l) (rq l)
/-- `10⁹ R_l`, where `R_l` is the score of row `l` scaled by `χ = 300 √2` -/
noncomputable def Dat.R (d : Dat) (l : Fin 9) : ℝ := val (d.Q l) (d.T l 0 + d.T l 1 + d.T l 2)

/-! ### Row 5 -/

/-- Row 5: the polynomial part is the mean of rows 3 and 8; the angular part exceeds the mean by
`864 (w₁ - g₁ + w₂) + 2178 w₃ + 12133 g₃` in table units (here times `100 · 10⁴`). -/
theorem row5 (d : Dat) : 2 * d.Q 4 = d.Q 2 + d.Q 7 ∧
    2 * (d.T 4 0 + d.T 4 1 + d.T 4 2) = (d.T 2 0 + d.T 2 1 + d.T 2 2) + (d.T 7 0 + d.T 7 1 + d.T 7 2)
      + 200 * (864 * (d.w 0 - d.g 0 + d.w 1) + 2178 * d.w 2 + 12133 * d.g 2) := by
  constructor
  · simp [Dat.Q, Dat.J, rp, rq, xi, ep, Fin.sum_univ_three]; ring
  · simp [Dat.T, Dat.V, rA, rB]; ring

/-! ### The five differences -/

/-- the angular part at a corner, as a function of `(w, s, g, m)` of its letter -/
def ell (L : Fin 4 → ℤ) (A B : ℤ) : ℤ :=
  100 * (L 0 - L 2) * A + (100 * L 2 - 26 * L 3) * min A 0 + 26 * L 1 * B + 26 * L 3 * min A B
/-- The three angular differences in the five comparisons, shift included, in units `10⁻⁹/2`. -/
def dif (L : Fin 4 → ℤ) : Fin 5 → Fin 3 → ℤ :=
  let t := fun (l : Fin 9) (i : Fin 3) => ell L (rA l i) (rB l i)
  let c := 2 * 10 ^ 9
  ![![2 * (t 1 0 - t 0 0), 2 * (t 1 1 - t 0 1), 2 * (t 1 2 - t 0 2)],
    ![2 * (t 6 0 - t 3 0) + 3 * c, 2 * (t 6 1 - t 3 2) + 7 * c, 2 * (t 6 2 - t 3 1) - 10 * c],
    ![2 * (t 5 1 - t 3 0) + 8 * c, 2 * (t 5 0 - t 3 1) - 3 * c, 2 * (t 5 2 - t 3 2) - 5 * c],
    ![t 7 0 - t 2 0 + 8 * c, t 7 1 - t 2 1 - 3 * c, t 7 2 - t 2 2 - 5 * c],
    ![t 8 0 - t 3 0 + 2 * c, t 8 1 - t 3 1 + 3 * c, t 8 2 - t 3 2 - 5 * c]]

/-- the printed table, in tenths -/
def tX : Lab → ℤ | .A => -185 | .B => -154 | .C => -71 | .D => -222 | .E => -203 | .X => -24
def tY : Lab → ℤ | .A => -145 | .B => -164 | .C => -80 | .D => -230 | .E => -218 | .X => -48
def tU : Lab → ℤ | .A => 385 | .B => 406 | .C => 200 | .D => 535 | .E => 485 | .X => 53
def tV : Lab → ℤ | .A => 431 | .B => 418 | .C => 174 | .D => 560 | .E => 522 | .X => 30

/-- The entries are the minima, rounded down in tenths (`2·10⁸` is one tenth). -/
theorem diffTable : ∀ L : Lab,
    ((∀ r, tX L * (2 * 10 ^ 8) ≤ dif (vertZ L) r 0) ∧ ∃ r, dif (vertZ L) r 0 < (tX L + 1) * (2 * 10 ^ 8)) ∧
    ((∀ r, tY L * (2 * 10 ^ 8) ≤ dif (vertZ L) r 1) ∧ ∃ r, dif (vertZ L) r 1 < (tY L + 1) * (2 * 10 ^ 8)) ∧
    ((∀ r, r.val ≤ 1 → tU L * (2 * 10 ^ 8) ≤ dif (vertZ L) r 2) ∧
      ∃ r : Fin 5, r.val ≤ 1 ∧ dif (vertZ L) r 2 < (tU L + 1) * (2 * 10 ^ 8)) ∧
    ((∀ r, 2 ≤ r.val → tV L * (2 * 10 ^ 8) ≤ dif (vertZ L) r 2) ∧
      ∃ r : Fin 5, 2 ≤ r.val ∧ dif (vertZ L) r 2 < (tV L + 1) * (2 * 10 ^ 8)) := by
  decide +kernel

/-- The example: `X_A` is attained by `3 - 19.522 w_A`. -/
theorem X_A : dif (vertZ .A) 1 0 * 10000 = 2 * 10 ^ 9 * (3 * 10000) - 2 * 19522 * 10 ^ 6 * 11009 ∧
    ∀ r, dif (vertZ .A) 1 0 ≤ dif (vertZ .A) r 0 := by decide +kernel

/-! ### The minima by face -/

/-- the four numbers whose minimum is the left side of the combined inequality, times `2·10⁹`,
as pairs `(a, b)` for `a √2 + b` -/
def comb (x y z : Lab) : Fin 4 → ℤ × ℤ :=
  let d := dat x y z
  let e := dat x z y
  let S := fun (d : Dat) l => d.T l 0 + d.T l 1 + d.T l 2
  let k := 2 * 3000 * 650 * d.D 2
  let n := 2 * 3000 * 169 * d.N 2 0
  let u := (tX x + tY y + tU z) * (2 * 10 ^ 8)
  let v := (tX x + tY y + tV z) * (2 * 10 ^ 8)
  ![(k + 2 * d.Q 0, u + 2 * S d 0), (k + 2 * e.Q 3, u + 2 * S e 3),
    (k + n + d.Q 2, v + S d 2), (k + n + d.Q 3, v + S d 3)]

/-- the faces with the printed minima: combined inequality in hundredths, then rows 1, 3, 4 in `10⁻⁷`
of the original score -/
def faceMin : List ((Lab × Lab × Lab) × (ℤ × ℤ × ℤ × ℤ)) :=
  [((.A, .C, .X), (155, 131961, 517, 131848)), ((.A, .B, .C), (97, 46185, 259, 7385)),
   ((.A, .B, .E), (228, 95, 285, 7363)), ((.B, .B, .C), (344, 149, 106, 3421)),
   ((.B, .D, .E), (230, 63, 133, 115496)), ((.B, .B, .D), (502, 199, 1, 7938)),
   ((.D, .D, .E), (330, 6, 4517, 154981))]

/-- the orders of a face -/
def orders (f : Lab × Lab × Lab) : List (Lab × Lab × Lab) :=
  [(f.1, f.2.1, f.2.2), (f.1, f.2.2, f.2.1), (f.2.1, f.1, f.2.2), (f.2.1, f.2.2, f.1),
   (f.2.2, f.1, f.2.1), (f.2.2, f.2.1, f.1)]

/-- `a √2 + b - c ≥ 0`, tested -/
def geC (v : ℤ × ℤ) (c : ℤ) : Bool := nn v.1 (v.2 - c)
/-- `a √2 + b - c < 0`, tested -/
def ltC (v : ℤ × ℤ) (c : ℤ) : Bool :=
  decide (141421356237309 * v.1 + 10 ^ 14 * (v.2 - c) < 0 ∧
    141421356237310 * v.1 + 10 ^ 14 * (v.2 - c) < 0)
/-- row `l` in units `10⁻⁷/(6·10⁴)` of the original score: `6000 J + √2 ∑ V` as `a √2 + b` -/
def orig (d : Dat) (l : Fin 9) : ℤ × ℤ := (d.T l 0 + d.T l 1 + d.T l 2, 2 * d.Q l)

/-- Both tables of minima. Each printed number is a lower bound, and adding one unit in the last
place it no longer is. -/
theorem minTable : ∀ f ∈ faceMin,
    (∀ o ∈ orders f.1, ∀ i, geC (comb o.1 o.2.1 o.2.2 i) (f.2.1 * (2 * 10 ^ 7)) = true) ∧
    (∃ o ∈ orders f.1, ∃ i, ltC (comb o.1 o.2.1 o.2.2 i) ((f.2.1 + 1) * (2 * 10 ^ 7)) = true) ∧
    (∀ o ∈ orders f.1, geC (orig (dat o.1 o.2.1 o.2.2) 0) (f.2.2.1 * 60000) = true ∧
      geC (orig (dat o.1 o.2.1 o.2.2) 2) (f.2.2.2.1 * 60000) = true ∧
      geC (orig (dat o.1 o.2.1 o.2.2) 3) (f.2.2.2.2 * 60000) = true) ∧
    (∃ o ∈ orders f.1, ltC (orig (dat o.1 o.2.1 o.2.2) 0) ((f.2.2.1 + 1) * 60000) = true) ∧
    (∃ o ∈ orders f.1, ltC (orig (dat o.1 o.2.1 o.2.2) 2) ((f.2.2.2.1 + 1) * 60000) = true) ∧
    (∃ o ∈ orders f.1, ltC (orig (dat o.1 o.2.1 o.2.2) 3) ((f.2.2.2.2 + 1) * 60000) = true) := by
  decide +kernel

/-- every ordered face is an order of one of the seven -/
theorem face_order : ∀ x y z, IsFace x y z → ∃ f ∈ faceMin, (x, y, z) ∈ orders f.1 := by decide

/-- The closest entry: `J` (times `10⁸`) and `∑ V` (times `10⁶`) in row 3 of `BBD`, and the comparison. -/
theorem closest :
    (dat .B .B .D).J 1 1 * 50000000 = 11733267 * 10 ^ 8 ∧
    ((dat .B .B .D).T 2 0 + (dat .B .B .D).T 2 1 + (dat .B .B .D).T 2 2) * 1000 = -99560027 * 10 ^ 6 ∧
    (600000 * ((11733267 : ℚ) / 50000000 - 1 / 10 ^ 7)) ^ 2 - 2 * (-99560027 / 1000) ^ 2
      = 499325639 / 500000 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩

/-! ### Deduction of the other rows -/

theorem nn_scale {a b : ℤ} (h : geC (a, b) 0 = true) : 0 ≤ val a b := by
  have := val_nonneg h; simpa using this

/-- rows 1, 3, 4 -/
theorem base_rows {x y z : Lab} (hf : IsFace x y z) :
    0 ≤ (dat x y z).R 0 ∧ 0 ≤ (dat x y z).R 2 ∧ 0 ≤ (dat x y z).R 3 := by
  obtain ⟨f, hm, ho⟩ := face_order x y z hf
  obtain ⟨-, -, h, -⟩ := minTable f hm
  obtain ⟨a, b, c⟩ := h _ ho
  have hp : ∀ f ∈ faceMin, 0 ≤ f.2.2.1 ∧ 0 ≤ f.2.2.2.1 ∧ 0 ≤ f.2.2.2.2 := by decide
  obtain ⟨p1, p2, p3⟩ := hp f hm
  have conv : ∀ (l : Fin 9) (c : ℤ), 0 ≤ c → geC (orig (dat x y z) l) (c * 60000) = true →
      0 ≤ (dat x y z).R l := by
    intro l c hc h
    have h' := val_nonneg h
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [orig, val] at h'
    simp only [Dat.R, val]
    push_cast at h' ⊢
    have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h2 := mul_nonneg h' (Real.sqrt_nonneg 2)
    have h3 := mul_nonneg hc' (Real.sqrt_nonneg 2)
    linear_combination (1/2) * h2 + 30000 * h3
      + (1/2 : ℝ) * ((dat x y z).T l 0 + (dat x y z).T l 1 + (dat x y z).T l 2) * s2
  exact ⟨conv 0 _ p1 a, conv 2 _ p2 b, conv 3 _ p3 c⟩

/-- the combined inequality -/
theorem comb_nonneg {x y z : Lab} (hf : IsFace x y z) (i) :
    0 ≤ val (comb x y z i).1 (comb x y z i).2 := by
  obtain ⟨f, hm, ho⟩ := face_order x y z hf
  obtain ⟨h, -⟩ := minTable f hm
  have h' := val_nonneg (h _ ho i)
  have hp : ∀ f ∈ faceMin, 0 ≤ f.2.1 := by decide
  have p : (0 : ℝ) ≤ f.2.1 := by exact_mod_cast hp f hm
  simp only [val] at h' ⊢
  push_cast at h'
  linarith

theorem isFace_perm : ∀ x y z, IsFace x y z → IsFace y x z ∧ IsFace x z y := by decide

/-- Renumbering the corners of a face gives the data of the other order. -/
theorem dat_perm (σ : Equiv.Perm (Fin 3)) (x y z : Lab) (hf : IsFace x y z) :
    IsFace (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) ∧
    (dat x y z).perm σ = dat (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) := by
  have h : ∀ (σ : Equiv.Perm (Fin 3)) (x y z : Lab), IsFace x y z →
      let d := (dat x y z).perm σ
      let e := dat (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))
      IsFace (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) ∧
      d.c = e.c ∧ d.w = e.w ∧ d.s = e.s ∧ d.g = e.g ∧ d.m = e.m ∧ d.P = e.P ∧ d.D = e.D ∧
        ∀ i, d.N i = e.N i := by decide +kernel
  obtain ⟨hf', a, b, c, d, e, f, g, i⟩ := h σ x y z hf
  refine ⟨hf', ?_⟩
  have i' := funext i
  cases hd : (dat x y z).perm σ
  cases he : dat (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))
  simp only [hd, he] at *
  subst_vars; rfl
theorem dat_swap01 (x y z) (hf : IsFace x y z) :
    (dat x y z).perm (Equiv.swap 0 1) = dat y x z := (dat_perm _ x y z hf).2
theorem dat_swap12 (x y z) (hf : IsFace x y z) :
    (dat x y z).perm (Equiv.swap 1 2) = dat x z y := (dat_perm _ x y z hf).2

theorem T_eq (x y z : Lab) (l i) : (dat x y z).T l i = ell (vertZ (![x, y, z] i)) (rA l i) (rB l i) := rfl

/-- the polynomial parts of the five differences -/
theorem poly_dif (d : Dat) (h0 : ∀ i, d.N i i = 0) :
    d.Q 1 = d.Q 0 + 3000 * (650 * d.D 2) ∧
    d.Q 6 = (d.perm (Equiv.swap 1 2)).Q 3 + 3000 * (650 * d.D 2) ∧
    (d.perm (Equiv.swap 0 1)).Q 5 = d.Q 3 + 3000 * (650 * d.D 2 + 169 * d.N 2 0) ∧
    d.Q 7 = d.Q 2 + 2 * (3000 * (650 * d.D 2 + 169 * d.N 2 0)) ∧
    d.Q 8 = d.Q 3 + 3000 * (2 * (650 * d.D 2) + 169 * (d.N 2 0 + d.N 2 1)) := by
  have s0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have a := h0 0; have b := h0 1; have c := h0 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [Dat.Q, Dat.J, Dat.perm, rp, rq, xi, ep, Fin.sum_univ_three, s0, s2, a, b, c]
    try ring

/-- All nine rows are nonnegative, in every order of every face. -/
theorem rows_nonneg {x y z : Lab} (hf : IsFace x y z) (l) : 0 ≤ (dat x y z).R l := by
  have key : ∀ x y z, IsFace x y z → 0 ≤ (dat x y z).R 1 ∧ 0 ≤ (dat x y z).R 6 ∧
      0 ≤ (dat y x z).R 5 ∧ 0 ≤ (dat x y z).R 7 ∧ 0 ≤ (dat x y z).R 8 := by
    intro x y z hf
    obtain ⟨f1, f2⟩ := isFace_perm x y z hf
    obtain ⟨q1, q2, q3, q4, q5⟩ := poly_dif (dat x y z) (fun i => by fin_cases i <;> simp [dat])
    rw [dat_swap12 x y z hf] at q2
    rw [dat_swap01 x y z hf] at q3
    obtain ⟨b1, b3, b4⟩ := base_rows hf
    have c1 := comb_nonneg hf 0
    have c2 := comb_nonneg hf 1
    have c3 := comb_nonneg hf 2
    have c4 := comb_nonneg hf 3
    have c4' := comb_nonneg f1 3
    -- the symmetry of rows 4, 9 and of the last side in the first two letters
    have sD : (dat y x z).D 2 = (dat x y z).D 2 := by rw [← dat_swap01 x y z hf]; rfl
    have sN : (dat y x z).N 2 0 = (dat x y z).N 2 1 := by rw [← dat_swap01 x y z hf]; rfl
    have sQ : (dat y x z).Q 3 = (dat x y z).Q 3 := by
      rw [← dat_swap01 x y z hf]
      have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      simp [Dat.Q, Dat.J, Dat.perm, rp, rq, xi, ep, Fin.sum_univ_three, s2]
      try ring
    obtain ⟨⟨X, -⟩, ⟨Y', -⟩, -, -⟩ := diffTable x
    obtain ⟨⟨X', -⟩, ⟨Y, -⟩, -, -⟩ := diffTable y
    obtain ⟨-, -, ⟨U, -⟩, ⟨V, -⟩⟩ := diffTable z
    have cast : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
    simp only [comb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, val, sD, sN, sQ]
      at c1 c2 c3 c4 c4'
    simp only [Dat.R, val] at b1 b3 b4 ⊢
    rw [q1, q2, q3, q4, q5]
    have X0 := cast (X 0); have X1 := cast (X 1); have X2 := cast (X 2); have X3 := cast (X 3)
    have X4 := cast (X 4); have X4' := cast (X' 4)
    have Y0 := cast (Y 0); have Y1 := cast (Y 1); have Y2 := cast (Y 2); have Y3 := cast (Y 3)
    have Y4 := cast (Y 4); have Y4' := cast (Y' 4)
    have U0 := cast (U 0 (by decide)); have U1 := cast (U 1 (by decide))
    have V2 := cast (V 2 (by decide)); have V3 := cast (V 3 (by decide))
    have V4 := cast (V 4 (by decide))
    clear X Y' X' Y U V
    simp only [dif, T_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
    have r90 : ∀ L, ell L (rA 8 0) (rB 8 0) = ell L (rA 8 1) (rB 8 1) := fun _ => rfl
    have r40 : ∀ L, ell L (rA 3 0) (rB 3 0) = ell L (rA 3 1) (rB 3 1) := fun _ => rfl
    simp only [r90, r40] at *
    push_cast at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨f1, -⟩ := isFace_perm x y z hf
  obtain ⟨b1, b3, b4⟩ := base_rows hf
  obtain ⟨r2, r7, -, r8, r9⟩ := key x y z hf
  obtain ⟨-, -, r6, -⟩ := key y x z f1
  fin_cases l
  · exact b1
  · exact r2
  · exact b3
  · exact b4
  · -- row 5 from rows 3 and 8
    obtain ⟨e1, e2⟩ := row5 (dat x y z)
    have hs : ∀ x y z, IsFace x y z → 0 ≤ 864 * ((dat x y z).w 0 - (dat x y z).g 0 + (dat x y z).w 1)
        + 2178 * (dat x y z).w 2 + 12133 * (dat x y z).g 2 := by decide +kernel
    have hs' := hs x y z hf
    have e1' : (2 * (dat x y z).Q 4 : ℝ) = (dat x y z).Q 2 + (dat x y z).Q 7 := by exact_mod_cast e1
    have e2' : ((dat x y z).T 2 0 + (dat x y z).T 2 1 + (dat x y z).T 2 2
        + ((dat x y z).T 7 0 + (dat x y z).T 7 1 + (dat x y z).T 7 2) : ℝ)
        ≤ 2 * ((dat x y z).T 4 0 + (dat x y z).T 4 1 + (dat x y z).T 4 2) := by
      have : (dat x y z).T 2 0 + (dat x y z).T 2 1 + (dat x y z).T 2 2
        + ((dat x y z).T 7 0 + (dat x y z).T 7 1 + (dat x y z).T 7 2)
        ≤ 2 * ((dat x y z).T 4 0 + (dat x y z).T 4 1 + (dat x y z).T 4 2) := by linarith
      exact_mod_cast this
    show 0 ≤ (dat x y z).R 4
    have m := congrArg (· * √2) e1'
    simp only [Dat.R, val] at b3 r8 ⊢
    push_cast at b3 r8 ⊢
    linarith
  · exact r6
  · exact r7
  · exact r8
  · exact r9

/-! ### All pairs of nodes -/

/-- Up to renumbering the corners and interchanging the two nodes, every pair of nodes other than the zero
pair is one of the nine rows. -/
theorem pair_rows : ∀ p q : Fin 6, p = 0 ∧ q = 0 ∨ ∃ (l : Fin 9) (σ : Equiv.Perm (Fin 3)),
    ((∀ i, xi (rp l) i = xi p (σ i) ∧ ep (rp l) i = ep p (σ i) ∧
        xi (rq l) i = xi q (σ i) ∧ ep (rq l) i = ep q (σ i)) ∨
      ∀ i, xi (rp l) i = xi q (σ i) ∧ ep (rp l) i = ep q (σ i) ∧
        xi (rq l) i = xi p (σ i) ∧ ep (rq l) i = ep p (σ i)) ∧
    ∀ i, Ap p q (σ i) = rA l i ∧ Bp p q (σ i) = rB l i := by decide +kernel

theorem J_comm (d : Dat) (p q) : d.J p q = d.J q p := by
  simp only [Dat.J, Fin.sum_univ_three]; ring
theorem J_perm (d : Dat) (σ : Equiv.Perm (Fin 3)) (p q p' q' : Fin 6)
    (h : ∀ i, xi p' i = xi p (σ i) ∧ ep p' i = ep p (σ i) ∧ xi q' i = xi q (σ i) ∧ ep q' i = ep q (σ i)) :
    (d.perm σ).J p' q' = d.J p q := by
  simp only [Dat.J, Dat.perm, Function.comp, fun i => (h i).1, fun i => (h i).2.1,
    fun i => (h i).2.2.1, fun i => (h i).2.2.2]
  rw [Equiv.sum_comp σ (fun i => 1300 * d.P i * (ep p i + ep q i) - 650 * d.D i * (xi p i + xi q i))]
  congr 2
  rw [← Equiv.sum_comp σ (fun i => ∑ j, d.N i j * (ep p j * xi q i + ep q j * xi p i))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => d.N (σ i) j * (ep p j * xi q (σ i) + ep q j * xi p (σ i)))]

/-- Every pair value is nonnegative, for every face in every order. -/
theorem pairs_nonneg {x y z : Lab} (hf : IsFace x y z) (p q) : (dat x y z).PairOK p q := by
  rcases pair_rows p q with ⟨rfl, rfl⟩ | ⟨l, σ, hJ, hT⟩
  · -- the zero pair gives the constant
    have h : ∀ x y z, IsFace x y z → 0 ≤ (dat x y z).J 0 0 ∧ (dat x y z).sV 0 0 = 0 := by
      decide +kernel
    obtain ⟨a, b⟩ := h x y z hf
    unfold Dat.PairOK
    rw [b]
    have : (0 : ℝ) ≤ (3000 * (dat x y z).J 0 0 : ℤ) := by exact_mod_cast (by linarith)
    have := mul_nonneg this (Real.sqrt_nonneg 2)
    simpa using this
  · obtain ⟨hf', e⟩ := dat_perm σ x y z hf
    have r := rows_nonneg hf' l
    rw [← e] at r
    have eJ : ((dat x y z).perm σ).J (rp l) (rq l) = (dat x y z).J p q := by
      rcases hJ with h | h
      · exact J_perm _ σ p q _ _ h
      · rw [J_perm _ σ q p _ _ h, J_comm]
    have eV : ((dat x y z).perm σ).T l 0 + ((dat x y z).perm σ).T l 1 + ((dat x y z).perm σ).T l 2
        = (dat x y z).sV p q := by
      unfold Dat.sV
      rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
      simp only [fun i => (hT i).1, fun i => (hT i).2]
      rfl
    unfold Dat.PairOK
    simpa only [Dat.R, Dat.Q, val, eJ, eV] using r

theorem dat_good {x y z : Lab} (hf : IsFace x y z) (σ : Equiv.Perm (Fin 3)) :
    ((dat x y z).perm σ).Good := by
  obtain ⟨hf', e⟩ := dat_perm σ x y z hf
  rw [e]
  have h : ∀ x y z, IsFace x y z → (dat x y z).signOK = true := by decide +kernel
  exact ⟨h _ _ _ hf', pairs_nonneg hf'⟩

end KeplerHand.Short
