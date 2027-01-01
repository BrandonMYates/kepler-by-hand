module

public import KeplerHand.OuterSquare
public import KeplerHand.Numerics

/-! Section 15 (`sec:OuterSquare`), everything printed there, in the printed form. The formulas for
`Q_u`, `S_i`, `X_{ip}`, `M_{pq}`, `Z_{pq}`, `e_{pq}` are written out again exactly as displayed and
evaluated with the upper bound of Section 9.4 for `G`, `2(π⁻+10⁻¹⁴) - 5 A⁻`. The two endpoints
`u = 0, h` of the lift are `false, true`. Nothing depends on this file. -/

@[expose] public section

namespace KeplerHand
namespace OuterSquarePrinted
open Ch9 OuterSq

/-! ### The parameters and the draws -/

/-- "Write `s = m x₁`, `r = m x₂`, `u = hλ`": these cover the outer square and the lifts. -/
theorem param (s u : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ mm) (u0 : 0 ≤ u) (u1 : u ≤ hh) :
    (∃ x, 0 ≤ x ∧ x ≤ 1 ∧ s = mm * x) ∧ ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ u = hh * l := by
  have hm : (0:ℝ) < mm := by unfold mm; norm_num
  have hh' : (0:ℝ) < hh := by unfold hh; norm_num
  exact ⟨⟨s / mm, by positivity, (div_le_one hm).2 s1, by field_simp⟩,
    ⟨u / hh, by positivity, (div_le_one hh').2 u1, by field_simp⟩⟩

/-- law of one bit with mean `x` -/
def bit (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

theorem bit_law (x : ℝ) : bit x false + bit x true = 1 ∧
    bit x false * ((false.toNat : ℕ) : ℝ) + bit x true * ((true.toNat : ℕ) : ℝ) = x := by
  constructor <;> simp [bit]

/-- "Draw two independent copies of a triple of independent bits with means `x₁, x₂, λ`. Write `p, q`
for the two gap counts, each in `{0,1,2}`." The counts are independent and binomial, and are
independent of the two lift bits. -/
theorem two_copies (x y l : ℝ) (φ : ℕ → ℕ → Bool → Bool → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c',
      (bit x a * bit y b * bit l c) * (bit x a' * bit y b' * bit l c') *
        φ (a.toNat + a'.toNat) (b.toNat + b'.toNat) c c' =
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j *
      ∑ c, ∑ c', bit l c * bit l c' * φ i j c c' := by
  simp only [Fintype.sum_bool, Finset.sum_range_succ, Finset.sum_range_zero, bin, bit,
    Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, zero_add, add_zero, ite_true,
    Bool.false_eq_true, ite_false]
  ring

theorem count_le (a a' : Bool) : a.toNat + a'.toNat ∈ ({0, 1, 2} : Finset ℕ) := by
  cases a <;> cases a' <;> decide

/-! ### A two-draw inequality -/

/-- "Given `p,q`, suppose the two equal lift outcomes have bounds `a, b ≥ 0` and the mixed outcome has
bound `(a+b-e)/2`. The conditional mean is at least `(1-λ)a + λb - λ(1-λ)e` = ..." -/
theorem conditional_mean (K : Bool → Bool → ℝ) (a b e l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l0 : 0 ≤ l) (l1 : l ≤ 1) (h0 : a ≤ K false false) (h1 : b ≤ K true true)
    (h2 : (a + b - e) / 2 ≤ K false true) (h3 : (a + b - e) / 2 ≤ K true false) :
    (1 - l) * a + l * b - l * (1 - l) * e ≤ ∑ c, ∑ c', bit l c * bit l c' * K c c' ∧
    (1 - l) * a + l * b - l * (1 - l) * e =
      ((1 - l) * Real.sqrt a - l * Real.sqrt b) ^ 2
        + l * (1 - l) * (a + b + 2 * Real.sqrt (a * b) - e) := by
  refine ⟨?_, two_draw_identity a b e l ha hb⟩
  have m : 0 ≤ 1 - l := by linarith
  have k0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg m m)
  have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg l0 l0)
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg m l0)
  have k3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg l0 m)
  simp only [Fintype.sum_bool, bit, ite_true, Bool.false_eq_true, ite_false]
  nlinarith

/-- with equality in the bounds the conditional mean is the displayed value -/
theorem conditional_mean_eq (a b e l : ℝ) :
    (1 - l) * (1 - l) * a + l * l * b + 2 * (l * (1 - l)) * ((a + b - e) / 2) =
      (1 - l) * a + l * b - l * (1 - l) * e := by ring

/-- "Use (9.D) on the lift, with the two endpoints as nodes": a function on `[0,1]` above its chord
less `e λ(1-λ)` is above the mean of the array with entries `a, (a+b-e)/2, b`. -/
theorem lift_draw (f : ℝ → ℝ) (e l : ℝ)
    (h : (1 - l) * f 0 + l * f 1 - e * ((1 - l) * l) ≤ f l) :
    (1 - l) * (1 - l) * f 0 + l * l * f 1 + 2 * (l * (1 - l)) * ((f 0 + f 1 - e) / 2) ≤ f l := by
  rw [conditional_mean_eq]; linarith

/-- "Since `2√(ab) ≥ 2 min(a,b)`" -/
theorem two_sqrt_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * min a b ≤ 2 * Real.sqrt (a * b) := by
  linarith [min_le_sqrt a b ha hb]

/-- "Put `J = a+b-e`. ... it suffices to have `J + 2 min(a,b) ≥ 0`." -/
theorem sufficient_test (a b e l J : ℝ) (hJ : J = a + b - e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l0 : 0 ≤ l) (l1 : l ≤ 1) (h : 0 ≤ J + 2 * min a b) :
    0 ≤ (1 - l) * a + l * b - l * (1 - l) * e :=
  two_draw a b e l ha hb l0 l1 (by rw [hJ] at h; linarith)

/-! ### Endpoint values: the displayed formulas -/
section Defs
variable {F : Type*} [Field F] [LinearOrder F]

/-- the upper bound for `G = 2π - 5 A_*` from the constants of Section 9.4 -/
def Gup : F := 2 * (314159265358980 / 10 ^ 14) - 5 * (123095941734077 / 10 ^ 14)
/-- `k = 5/54` -/
def kk : F := 5 / 54
/-- the endpoint `u = 0` or `u = h` -/
def uu : Bool → F
  | false => 0
  | true => hh
/-- lower bounds of Section 13 for `β₁ - A_* = β₂ - A_*` and for `β₃ - A_*` -/
def b1 : Bool → F
  | false => 7933 / 100000
  | true => 12565 / 100000
def b3 : Bool → F
  | false => -7223 / 100000
  | true => -25017 / 100000
/-- the four rows `(L,E,U,V)` of Section 13, divided by `1000` -/
def row : Bool → Fin 4 → Fin 4 → F
  | false => ![![1308 / 1000, 1312 / 1000, 145 / 1000, 163 / 1000],
      ![-525 / 1000, -630 / 1000, -111 / 1000, -151 / 1000],
      ![-320 / 1000, -490 / 1000, -51 / 1000, -115 / 1000],
      ![0, 83 / 1000, 602 / 1000, 426 / 1000]]
  | true => ![![1442 / 1000, 1508 / 1000, 205 / 1000, 290 / 1000],
      ![-803 / 1000, -932 / 1000, -204 / 1000, -284 / 1000],
      ![-261 / 1000, -548 / 1000, -37 / 1000, -172 / 1000],
      ![0, 206 / 1000, 653 / 1000, 467 / 1000]]

/-- `(W₁, W₂) = (w₁ + s₁u, w₂)` for the axes `i = 0, 1` (printed `1, 2`) -/
def W (p : SqP F) (u : F) : Fin 2 → F := ![p.w1 + p.s1 * u, p.w2]
def Ai (p : SqP F) : Fin 2 → F := ![p.A1, p.A2]
def Hi (p : SqP F) : Fin 2 → F := ![p.H1, p.H2]
/-- `S_i = D_i + E_i + 1_{i=2} L₂u` -/
def Si (p : SqP F) (u : F) : Fin 2 → F := ![p.D1 + p.E1, p.D2 + p.E2 + p.L2 * u]

/-- `Q_u`, with `V = -N₃₁/2` -/
def Qu (p : SqP F) (e : Bool) : F :=
  p.c + p.P * uu e + (W p (uu e) 0 + W p (uu e) 1) * b1 e + p.w3 * b3 e
    - Gup * (p.g1 + p.g2 - p.m1 * uu e)
    + kk * (p.D1 + p.D2 + p.L2 * uu e) - uu e * p.D3 / 2 + (-p.N / 2) * uu e ^ 2

/-- "Weight the four rows by the same multipliers" `(W_i, W_j, w₃, A_i)`, `j = 3 - i`; the column
`0,1,2,3` gives `L, E, U, V'`. -/
def wt (p : SqP F) (e : Bool) (i : Fin 2) (col : Fin 4) : F :=
  W p (uu e) i * row e 0 col + W p (uu e) (1 - i) * row e 1 col + p.w3 * row e 2 col
    + Ai p i * row e 3 col
/-- `l = [U]₊` -/
def ll (p : SqP F) (e : Bool) (i : Fin 2) : F := OuterSq.pos (wt p e i 2)
/-- `v = max(V', l/6)` -/
def vv (p : SqP F) (e : Bool) (i : Fin 2) : F := max (wt p e i 3) (ll p e i / 6)
/-- the entries `X_{i0}, X_{i1}, X_{i2}` -/
def X (p : SqP F) (e : Bool) (i : Fin 2) : ℕ → F
  | 0 => 0
  | 1 => mm / 2 * (Si p (uu e) i + wt p e i 0
      - 36 / 100 * (8 / 10 * ll p e i + 2 / 10 * vv p e i))
  | _ => mm * (Si p (uu e) i + mm * Hi p i + wt p e i 1
      - 16 / 100 * OuterSq.pos (12 / 10 * wt p e i 3 - 2 / 10 * wt p e i 2))

/-- `(J, I)` of Section 12: `(1.30, .65)` at `0` and `(1.66, .86)` at `h` -/
def JI : Bool → F × F
  | false => (130 / 100, 65 / 100)
  | true => (166 / 100, 86 / 100)
/-- `B(s,r,u)` of Section 12 at the two endpoints -/
def BB (p : SqP F) (e : Bool) (s r : F) : F := Bsq p (JI e).1 (JI e).2 (uu e) s r
/-- `M_{pq} = m²pq/4 · B(m(p-1), m(q-1), u)` for `pq > 0`, and `0` if `pq = 0` -/
def Mm (p : SqP F) (e : Bool) (i j : ℕ) : F :=
  if i * j = 0 then 0 else mm ^ 2 * (i * j) / 4 * BB p e (mm * (i - 1)) (mm * (j - 1))

/-- `Z_{pq}(u) = Q_u + X_{1p} + X_{2q} + M_{pq}` -/
def Z (p : SqP F) (e : Bool) (i j : ℕ) : F := Qu p e + X p e 0 i + X p e 1 j + Mm p e i j

/-- `1000 d_i = 80w_i - 20w_j + 2w₃ + 24A_i + (72 s₁ or -50 s₁)` -/
def dd (p : SqP F) : Fin 2 → F :=
  ![(80 * p.w1 - 20 * p.w2 + 2 * p.w3 + 24 * p.A1 + 72 * p.s1) / 1000,
    (80 * p.w2 - 20 * p.w1 + 2 * p.w3 + 24 * p.A2 - 50 * p.s1) / 1000]
/-- `e_{pq} = h²V + .014s₁ + .002(w₁+w₂) - .006w₃ + (m/2)(p d₁ + q d₂)` -/
def epq (p : SqP F) (i j : ℕ) : F :=
  hh ^ 2 * (-p.N / 2) + 14 / 1000 * p.s1 + 2 / 1000 * (p.w1 + p.w2) - 6 / 1000 * p.w3
    + mm / 2 * (i * dd p 0 + j * dd p 1)
/-- `J = a + b - e` with `a = Z_{pq}(0)`, `b = Z_{pq}(h)`, `e = e_{pq}` -/
def Jpq (p : SqP F) (i j : ℕ) : F := Z p false i j + Z p true i j - epq p i j
end Defs

/-- "the upper bound for `G` of Section 9.4" -/
theorem G_le : Ggap ≤ Gup := by
  have a := pi_lt; have b := Astar_gt
  have : Ggap = 2 * Real.pi - 5 * Astar := rfl
  rw [this]; unfold Gup; norm_num at a b ⊢; linarith

/-- the signs of the numbers of a face -/
structure Nn (p : SqP ℝ) : Prop where
  w1 : 0 ≤ p.w1
  w2 : 0 ≤ p.w2
  w3 : 0 ≤ p.w3
  s1 : 0 ≤ p.s1
  s2 : 0 ≤ p.s2
  A1 : 0 ≤ p.A1
  A2 : 0 ≤ p.A2
  g0 : 0 ≤ p.g1 + p.g2
  gh : 0 ≤ p.g1 + p.g2 - p.m1 * hh

theorem Nn.of_good {p : SqP ℝ} (h : Good p) : Nn p := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h9, h5, h6, h8, h7⟩

theorem hh_eq : (hh : ℝ) = 0.26 := by unfold hh; norm_num
theorem Ax_zero (W W' w A S H v : ℝ) : Ax W W' w A S H v 0 = 0 := by simp [Ax, axE]

theorem Rstar_origin (p : SqP ℝ) (u : ℝ) : Rstar p u 0 0 = Base p u := by
  rw [Rstar_split, Ax_zero, Ax_zero]; ring

/-- "At `u=0,h`, form the value at `s=r=0` with both credits replaced by `G`. Use the lower starting
angles ... and the upper bound for `G`. ... this gives `Q_u`": `Q_u` is a lower bound for that value. -/
theorem Qu_le (hS : AxisStart) (p : SqP ℝ) (h : Nn p) (e : Bool) :
    Qu p e ≤ Rstar p (uu e) 0 0 := by
  rw [Rstar_origin]
  obtain ⟨h1, h2, h3, h4, -, -, -, h8, h9⟩ := h
  cases e
  · have k1 := mul_le_mul_of_nonneg_left hS.b1_0 h1
    have k2 := mul_le_mul_of_nonneg_left hS.b2_0 h2
    have k3 := mul_le_mul_of_nonneg_left hS.b3_0 h3
    have k4 := mul_le_mul_of_nonneg_right G_le h8
    simp only [Qu, Base, uu, b1, b3, W, kk, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have k1 := mul_le_mul_of_nonneg_left hS.b1_h (show 0 ≤ p.w1 + p.s1 * 0.26 by positivity)
    have k2 := mul_le_mul_of_nonneg_left hS.b2_h h2
    have k3 := mul_le_mul_of_nonneg_left hS.b3_h h3
    have k4 := mul_le_mul_of_nonneg_right G_le h9
    simp only [Qu, Base, uu, b1, b3, W, kk, Matrix.cons_val_zero, Matrix.cons_val_one, hh_eq] at k4 ⊢
    linarith

/-! ### The increment on an axis -/

/-- the functions `f₁, …, f₄` of Section 13, as functions of `s` -/
noncomputable def ff (u s : ℝ) : Fin 4 → ℝ :=
  ![(axA1 u s - axA1 u 0) / s, (axA2 u s - axA2 u 0) / s, (axA3 u s - axA3 u 0) / s,
    s * (s - (1 - u) / 2) / Real.sqrt (2 * ((1 - u) / 2) * (16 / 27) * (16 / 27 + s))]

/-- the point at distance `s` on the axis `i` -/
def onAxis (i : Fin 2) (s : ℝ) : ℝ × ℝ := if i = 0 then (s, 0) else (0, s)
/-- the increment of `R_*` from the origin to that point -/
noncomputable def inc (p : SqP ℝ) (u : ℝ) (i : Fin 2) (s : ℝ) : ℝ :=
  Rstar p u (onAxis i s).1 (onAxis i s).2 - Rstar p u 0 0

theorem inc_eq_Ax (p : SqP ℝ) (u : ℝ) (i : Fin 2) (s : ℝ) :
    inc p u i s = Ax (W p u i) (W p u (1 - i)) p.w3 (Ai p i) (Si p u i) (Hi p i) u s := by
  unfold inc
  rw [Rstar_split, Rstar_origin]
  fin_cases i
  · simp [onAxis, Ax_zero, W, Ai, Si, Hi]
  · simp [onAxis, Ax_zero, W, Ai, Si, Hi]

/-- "The increment there, with `x = x_i`, is
`mx [S_i + mxH_i + (W_i,W_j,w₃,A_i)·(f₁,f₂,f₃,f₄)]`." -/
theorem increment (p : SqP ℝ) (u : ℝ) (i : Fin 2) (x : ℝ) :
    inc p u i (mm * x) = mm * x * (Si p u i + mm * x * Hi p i
      + ![W p u i, W p u (1 - i), p.w3, Ai p i] ⬝ᵥ ff u (mm * x)) := by
  rw [inc_eq_Ax]
  rcases eq_or_ne (mm * x) 0 with h | h
  · rw [h, Ax_zero, zero_mul]
  · generalize mm * x = s at h ⊢
    simp only [Ax, axE, ff, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    ring

/-- the cubic `x(1-x)((1-x)l + xv)` -/
noncomputable def cub (l v x : ℝ) : ℝ := x * (1 - x) * ((1 - x) * l + x * v)
/-- its tangent at `.6` -/
noncomputable def tang (l v x : ℝ) : ℝ := cub l v 0.6 + deriv (cub l v) 0.6 * (x - 0.6)

theorem cub_deriv (l v : ℝ) : deriv (cub l v) 0.6 = -0.32 * l + 0.12 * v := by
  have : HasDerivAt (cub l v) (-0.32 * l + 0.12 * v) 0.6 := by
    have h1 : HasDerivAt (fun x : ℝ => l * x - 2 * l * x ^ 2 + l * x ^ 3 + v * x ^ 2 - v * x ^ 3)
        (l * 1 - 2 * l * (2 * 0.6 ^ 1 * 1) + l * (3 * 0.6 ^ 2 * 1) + v * (2 * 0.6 ^ 1 * 1)
          - v * (3 * 0.6 ^ 2 * 1)) 0.6 := by
      have h := hasDerivAt_id' (0.6 : ℝ)
      exact ((((h.const_mul l).sub ((h.pow 2).const_mul (2 * l))).add ((h.pow 3).const_mul l)).add
        ((h.pow 2).const_mul v)).sub ((h.pow 3).const_mul v)
    convert h1 using 1
    · funext x; unfold cub; ring
    · norm_num; ring
  exact this.deriv

/-- "the tangent to `x(1-x)((1-x)l+xv)` at `.6` exceeds this cubic by
`(x-.6)²((.8l+.2v)(1-x)+(1.2v-.2l)x) ≥ 0`" -/
theorem tangent_exceeds (l v x : ℝ) :
    tang l v x - cub l v x
      = (x - 0.6) ^ 2 * ((0.8 * l + 0.2 * v) * (1 - x) + (1.2 * v - 0.2 * l) * x) := by
  unfold tang; rw [cub_deriv]; unfold cub; ring
theorem tangent_nonneg (l v x : ℝ) (l0 : 0 ≤ l) (hv : l / 6 ≤ v) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 ≤ (x - 0.6) ^ 2 * ((0.8 * l + 0.2 * v) * (1 - x) + (1.2 * v - 0.2 * l) * x) := by
  have a : 0 ≤ (0.8 * l + 0.2 * v) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ (1.2 * v - 0.2 * l) * x := mul_nonneg (by linarith) x0
  positivity
/-- "The deductions cover the tangent at both ends." -/
theorem deductions_cover (U V l v : ℝ) (hl : l = OuterSq.pos U) (hv : v = max V (l / 6)) :
    tang l v 0 = 0.36 * (0.8 * l + 0.2 * v) ∧
    tang l v 1 ≤ 0.16 * OuterSq.pos (1.2 * V - 0.2 * U) := by
  have hU : U ≤ l := hl ▸ le_max_left _ _
  have d0 : 0 ≤ OuterSq.pos (1.2 * V - 0.2 * U) := le_max_right _ _
  have d1 : 1.2 * V - 0.2 * U ≤ OuterSq.pos (1.2 * V - 0.2 * U) := le_max_left _ _
  unfold tang; rw [cub_deriv]; unfold cub
  refine ⟨by ring, ?_⟩
  rcases max_cases V (l / 6) with h | h <;> rw [← hv] at h <;> linarith [h.1]

/-- "Their binomial mean bounds the increment below" -/
theorem X_mean_le (hT : AxisTable) (p : SqP ℝ) (h : Nn p) (e : Bool) (i : Fin 2) (x : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ q ∈ Finset.range 3, bin x q * X p e i q ≤ inc p (uu e) i (mm * x) := by
  have hsum : ∑ q ∈ Finset.range 3, bin x q * X p e i q =
      2 * x * (1 - x) * Xone (Si p (uu e) i) (wt p e i 0) (wt p e i 2) (wt p e i 3)
        + x ^ 2 * Xtwo (Si p (uu e) i) (Hi p i) (wt p e i 1) (wt p e i 2) (wt p e i 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bin, X, Xone, Xtwo, vv, ll]; ring
  have hu : (0:ℝ) ≤ uu e := by cases e <;> norm_num [uu, hh]
  have hW : ∀ i, 0 ≤ W p (uu e) i := by
    have := h.w1; have := h.w2; have := h.s1
    intro i; fin_cases i <;> simp only [W, Fin.zero_eta, Fin.mk_one, Matrix.cons_val] <;> positivity
  have hA : 0 ≤ Ai p i := by
    have := h.A1; have := h.A2
    fin_cases i <;> simpa [Ai]
  rw [hsum, inc_eq_Ax]
  cases e
  · refine le_trans (le_of_eq ?_) (ax_0 hT _ _ p.w3 _ _ _ x x0 x1 (hW i) (hW (1 - i)) h.w3 hA)
    congr 2 <;> congr 1 <;> simp only [wt, row, Matrix.cons_val] <;> ring
  · rw [show (uu true : ℝ) = 0.26 from hh_eq] at hW ⊢
    refine le_trans (le_of_eq ?_) (ax_h hT _ _ p.w3 _ _ _ x x0 x1 (hW i) (hW (1 - i)) h.w3 hA)
    congr 2 <;> congr 1 <;> simp only [wt, row, Matrix.cons_val, show (uu true : ℝ) = 0.26 from hh_eq]
      <;> ring

/-! ### The mixed term -/

/-- "`B` is separately affine in the gaps" -/
theorem B_affine (p : SqP ℝ) (e : Bool) : ∃ a b c d : ℝ, ∀ s r,
    BB p e s r = a + b * s + c * r + d * (s * r) := Bsq_affine p _ _ _

/-- "for a count `p` of mean `2x`, the means of `p/2` and `p(p-1)/2` are `x` and `x²`" -/
theorem count_means (x : ℝ) :
    ∑ q ∈ Finset.range 3, bin x q * (q : ℝ) = 2 * x ∧
    ∑ q ∈ Finset.range 3, bin x q * ((q : ℝ) / 2) = x ∧
    ∑ q ∈ Finset.range 3, bin x q * ((q : ℝ) * (q - 1) / 2) = x ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, bin] <;>
    push_cast <;> ring

/-- the mean of the entries `M_{pq}` is `s r B(s,r,u)` at `s = m x₁`, `r = m x₂` -/
theorem M_mean (p : SqP ℝ) (e : Bool) (x y : ℝ) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p e i j =
      mm * x * (mm * y) * BB p e (mm * x) (mm * y) := by
  obtain ⟨a, b, c, d, h⟩ := B_affine p e
  simp only [Mm, h, Finset.sum_range_succ, Finset.sum_range_zero, bin]
  norm_num; ring

/-- the mixed increment of `R_*`, `s r [R_*]` -/
noncomputable def mixInc (p : SqP ℝ) (u s r : ℝ) : ℝ :=
  Rstar p u s r - Rstar p u s 0 - Rstar p u 0 r + Rstar p u 0 0

/-- "Add the mixed term from Section 12" / "Section 12 already bounds the mixed increment": the chord
in `u` of the means of `M_{pq}` is a lower bound. -/
theorem mixed_bound (hM : MixedSquare.MixedSquareBound) (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    (1 - l) * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p false i j)
      + l * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p true i j)
      ≤ mixInc p (hh * l) (mm * x) (mm * y) := by
  have m0 : (0:ℝ) ≤ mm := mm_nonneg
  have sx : mm * x ≤ (mm : ℝ) := mul_le_of_le_one_right m0 x1
  have sy : mm * y ≤ (mm : ℝ) := mul_le_of_le_one_right m0 y1
  have m := hM p.w1 p.w2 p.w3 p.s1 p.s2 p.A1 p.A2 (mm * x) (mm * y) l h.A1 h.A2
    (by linarith [h.s1, h.s2]) (mul_nonneg m0 x0) (mm_eq ▸ sx) (mul_nonneg m0 y0) (mm_eq ▸ sy) l0 l1
  rw [Bsq_eq, Bsq_eq] at m
  rw [M_mean, M_mean]
  have e : mixInc p (hh * l) (mm * x) (mm * y) =
      MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 (0.26 * l) (mm * x) (mm * y)
      - MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 (0.26 * l) (mm * x) 0
      - MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 (0.26 * l) 0 (mm * y)
      + MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 (0.26 * l) 0 0 := by
    rw [← hh_eq]; unfold mixInc Rstar; ring
  rw [e]
  refine le_trans (le_of_eq ?_) m
  simp only [BB, JI, uu, hh_eq]
  rw [show (1.30:ℝ) = 130 / 100 by norm_num, show (0.65:ℝ) = 65 / 100 by norm_num,
    show (1.66:ℝ) = 166 / 100 by norm_num, show (0.86:ℝ) = 86 / 100 by norm_num]
  ring

/-! ### A single cost for the lift -/

/-- the normalized chord error `𝓙(P)` of Section 14 -/
noncomputable def chordJ (P : ℝ → ℝ) (l : ℝ) : ℝ :=
  ((1 - l) * P 0 + l * P hh - P (hh * l)) / (l * (1 - l))

theorem epq_mean (p : SqP ℝ) (x y : ℝ) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * epq p i j =
      hh ^ 2 * (-p.N / 2) + 14 / 1000 * p.s1 + 2 / 1000 * (p.w1 + p.w2) - 6 / 1000 * p.w3
        + mm * x * dd p 0 + mm * y * dd p 1 := by
  simp only [epq, Finset.sum_range_succ, Finset.sum_range_zero, bin]
  push_cast; ring

/-- the chord errors before division by `λ(1-λ)`, valid for all `λ ∈ [0,1]` -/
theorem cost_bounds' (hL : LiftTable) (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ((1 - l) * Rstar p 0 0 0 + l * Rstar p hh 0 0 - Rstar p (hh * l) 0 0)
      + ((1 - l) * inc p 0 0 (mm * x) + l * inc p hh 0 (mm * x) - inc p (hh * l) 0 (mm * x))
      + ((1 - l) * inc p 0 1 (mm * y) + l * inc p hh 1 (mm * y) - inc p (hh * l) 1 (mm * y))
      ≤ l * (1 - l) *
        ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * epq p i j := by
  have m0 : (0:ℝ) ≤ mm := mm_nonneg
  have sx : mm * x ≤ (mm : ℝ) := mul_le_of_le_one_right m0 x1
  have sy : mm * y ≤ (mm : ℝ) := mul_le_of_le_one_right m0 y1
  have b := base_chord hL p l l0 l1 h.w1 h.w2 h.w3 h.s1
  have c1 := ax_chord1 hL p.w1 p.w2 p.w3 p.s1 p.A1 (p.D1 + p.E1) p.H1 _ l l0 l1 h.w1 h.w2 h.w3 h.s1
    h.A1 (mul_nonneg m0 x0) sx
  have c2 := ax_chord2 hL p.w1 p.w2 p.w3 p.s1 p.A2 (p.D2 + p.E2) p.L2 p.H2 _ l l0 l1 h.w1 h.w2 h.w3
    h.s1 h.A2 (mul_nonneg m0 y0) sy
  rw [epq_mean]
  simp only [Rstar_origin, inc_eq_Ax, W, Ai, Si, Hi, dd, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, sub_self, hh_eq] at b ⊢
  linarith

/-- "Indeed its mean bounds the normalized chord error at the origin plus those on the two axes." -/
theorem cost_bounds (hL : LiftTable) (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 < l) (l1 : l < 1) :
    chordJ (fun u => Rstar p u 0 0) l + chordJ (fun u => inc p u 0 (mm * x)) l
      + chordJ (fun u => inc p u 1 (mm * y)) l
      ≤ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * epq p i j := by
  have hl : 0 < l * (1 - l) := mul_pos l0 (by linarith)
  unfold chordJ
  rw [← add_div, ← add_div, div_le_iff₀ hl, mul_comm _ (l * (1 - l))]
  exact cost_bounds' hL p h x y l x0 x1 y0 y1 l0.le l1.le

theorem Z_mean (p : SqP ℝ) (e : Bool) (x y : ℝ) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Z p e i j =
      Qu p e + ∑ i ∈ Finset.range 3, bin x i * X p e 0 i + ∑ j ∈ Finset.range 3, bin y j * X p e 1 j
        + ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p e i j := by
  simp only [Z, Finset.sum_range_succ, Finset.sum_range_zero, bin]; ring

/-- "Thus the score dominates the mean of `(1-λ)a + λb - λ(1-λ)e` with `a = Z_{pq}(0)`,
`b = Z_{pq}(h)` and `e = e_{pq}`", for `R_*`. -/
theorem Rstar_dominates (hT : AxisTable) (hS : AxisStart) (hL : LiftTable)
    (hM : MixedSquare.MixedSquareBound) (p : SqP ℝ) (h : Nn p) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j *
      ((1 - l) * Z p false i j + l * Z p true i j - l * (1 - l) * epq p i j) ≤
      Rstar p (hh * l) (mm * x) (mm * y) := by
  have sp : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j *
      ((1 - l) * Z p false i j + l * Z p true i j - l * (1 - l) * epq p i j) =
      (1 - l) * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Z p false i j)
      + l * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Z p true i j)
      - l * (1 - l) * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * epq p i j) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have key : ∀ e, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Z p e i j ≤
      Rstar p (uu e) 0 0 + inc p (uu e) 0 (mm * x) + inc p (uu e) 1 (mm * y)
        + ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j * Mm p e i j := by
    intro e; rw [Z_mean]
    linarith [Qu_le hS p h e, X_mean_le hT p h e 0 x x0 x1, X_mean_le hT p h e 1 y y0 y1]
  have k0 := mul_le_mul_of_nonneg_left (key false) (show 0 ≤ 1 - l by linarith)
  have k1 := mul_le_mul_of_nonneg_left (key true) l0
  have c := cost_bounds' hL p h x y l x0 x1 y0 y1 l0 l1
  have m := mixed_bound hM p h x y l x0 x1 y0 y1 l0 l1
  have tot : Rstar p (hh * l) (mm * x) (mm * y) = Rstar p (hh * l) 0 0 + inc p (hh * l) 0 (mm * x)
      + inc p (hh * l) 1 (mm * y) + mixInc p (hh * l) (mm * x) (mm * y) := by
    simp only [inc, onAxis, mixInc]; norm_num; ring
  rw [sp, tot]
  simp only [uu] at k0 k1
  linarith

/-! ### The numbers of the 33 orders -/

/-- the same statement for the score (9.3) of each of the 33 ordered faces -/
theorem score_dominates (hT : AxisTable) (hS : AxisStart) (hL : LiftTable)
    (hM : MixedSquare.MixedSquareBound) (a b c : Lab) (hf : IsFace a b c) (x y l : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i * bin y j *
      ((1 - l) * Z (nums a b c).toReal false i j + l * Z (nums a b c).toReal true i j
        - l * (1 - l) * epq (nums a b c).toReal i j) ≤
      score (face a b c) (sqDots (mm * x + kk) (mm * y + kk) (hh * l)) (sqLift (hh * l)) := by
  have m0 : (0:ℝ) ≤ mm := mm_nonneg
  have h := Nn.of_good (good_par a b c hf).toReal
  have hu : (hh:ℝ) * l ≤ 0.26 := by rw [hh_eq]; linarith
  have hu0 : (0:ℝ) ≤ hh * l := by rw [hh_eq]; positivity
  refine (Rstar_dominates hT hS hL hM _ h x y l x0 x1 y0 y1 l0 l1).trans ?_
  exact score_ge (face a b c) _ (match_par a b c hf) _ _ _ (mul_nonneg m0 x0)
    (mul_le_of_le_one_right m0 x1) (mul_nonneg m0 y0) (mul_le_of_le_one_right m0 y1) hu0 hu
    (by have := ggapBounds.1; norm_num at this; linarith)

/-- "The endpoint bounds are positive throughout", at all `33·9` positions -/
theorem endpoint_pos : ∀ x y z : Lab, IsFace x y z → ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
    0 < Z (nums x y z) false i j ∧ 0 < Z (nums x y z) true i j := by decide +kernel
/-- there are 33 orders -/
theorem orders_33 :
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter (fun t => IsFace t.1 t.2.1 t.2.2)).card = 33 :=
  card_orders.1
/-- "Among the `33·9` positions the only negative `J` occur in order `CBA` at `01, 22`"; also "only two
count pairs in one order need the last term". -/
theorem J_negative_iff : ∀ x y z : Lab, IsFace x y z →
    ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3, (Jpq (nums x y z) i j < 0 ↔
      (x, y, z) = (.C, .B, .A) ∧ ((i, j) = (0, 1) ∨ (i, j) = (2, 2))) := by decide +kernel
/-- "For the other positions even `J` alone is positive." -/
theorem J_positive : ∀ x y z : Lab, IsFace x y z → ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
    ¬ ((x, y, z) = (.C, .B, .A) ∧ ((i, j) = (0, 1) ∨ (i, j) = (2, 2))) →
    0 < Jpq (nums x y z) i j := by decide +kernel

/-- `⌊10⁵ q⌋ = m` -/
def Down (q : ℚ) (m : ℤ) : Prop := (m : ℚ) ≤ q * 100000 ∧ q * 100000 < m + 1
instance (q : ℚ) (m : ℤ) : Decidable (Down q m) := by unfold Down; infer_instance
theorem down_iff (q : ℚ) (m : ℤ) : Down q m ↔ ⌊q * 100000⌋ = m := Int.floor_eq_iff.symm

/-- "In units of `10⁻⁵`, rounding down, the triples `(a,b,J)` there are `(1060,390,-295)`,
`(5909,1496,-2806)`." -/
theorem CBA_triples :
    (Down (Z (nums .C .B .A) false 0 1) 1060 ∧ Down (Z (nums .C .B .A) true 0 1) 390 ∧
      Down (Jpq (nums .C .B .A) 0 1) (-295)) ∧
    (Down (Z (nums .C .B .A) false 2 2) 5909 ∧ Down (Z (nums .C .B .A) true 2 2) 1496 ∧
      Down (Jpq (nums .C .B .A) 2 2) (-2806)) := by decide +kernel
/-- "Both pass the test `J + 2 min(a,b) ≥ 0`" -/
theorem CBA_pass : ∀ t ∈ [((0:ℕ), (1:ℕ)), (2, 2)], 0 ≤ Jpq (nums .C .B .A) t.1 t.2
    + 2 * min (Z (nums .C .B .A) false t.1 t.2) (Z (nums .C .B .A) true t.1 t.2) := by
  decide +kernel
/-- the same from the rounded integers alone -/
theorem CBA_pass_rounded : 0 ≤ -295 + 2 * min (1060:ℤ) 390 ∧ 0 ≤ -2806 + 2 * min (5909:ℤ) 1496 := by
  decide

/-! ### The four interior positions together -/
section Grouped
variable {F : Type*} [Field F] [LinearOrder F]
/-- `Q_u + min_{p>0} X_{1p} + min_{q>0} X_{2q} + min_{pq>0} M_{pq}` -/
def Zg (p : SqP F) (e : Bool) : F :=
  Qu p e + min (X p e 0 1) (X p e 0 2) + min (X p e 1 1) (X p e 1 2)
    + min (min (Mm p e 1 1) (Mm p e 1 2)) (min (Mm p e 2 1) (Mm p e 2 2))
/-- the maximum of `e_{pq}` over the same four positions -/
def eg (p : SqP F) : F := max (max (epq p 1 1) (epq p 1 2)) (max (epq p 2 1) (epq p 2 2))
def Jg (p : SqP F) : F := Zg p false + Zg p true - eg p
end Grouped

/-- "At each endpoint use `Z_{pq}(u) ≥ Q_u + min X_{1p} + min X_{2q} + min M_{pq}` and take the maximum
of `e_{pq}` over the same four positions" -/
theorem grouped_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : SqP F)
    (e : Bool) {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    Zg p e ≤ Z p e i j ∧ epq p i j ≤ eg p := by
  unfold Zg eg Z
  refine ⟨?_, ?_⟩
  · refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_ <;>
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
/-- "`e_{pq}` ..., affine in the counts" -/
theorem epq_affine {F : Type*} [Field F] [LinearOrder F] (p : SqP F) :
    ∃ a b c : F, ∀ i j : ℕ, epq p i j = a + b * i + c * j :=
  ⟨hh ^ 2 * (-p.N / 2) + 14 / 1000 * p.s1 + 2 / 1000 * (p.w1 + p.w2) - 6 / 1000 * p.w3,
    mm / 2 * dd p 0, mm / 2 * dd p 1, fun i j => by unfold epq; ring⟩

/-- "This gives positive bounds on `a,b,J` in 27 orders." -/
theorem grouped_pos : (∀ x y z : Lab, IsFace x y z → ¬ Single x y z →
    0 < Zg (nums x y z) false ∧ 0 < Zg (nums x y z) true ∧ 0 < Jg (nums x y z)) ∧
    ((Finset.univ : Finset (Lab × Lab × Lab)).filter
      (fun t => IsFace t.1 t.2.1 t.2.2 ∧ ¬ Single t.1 t.2.1 t.2.2)).card = 27 :=
  ⟨by decide +kernel, card_orders.2⟩
/-- "Only for `BCA, BEA, BDB` and their interchanges of the first two letters are the four interior
entries used separately": in these six orders the shared bounds are not all positive. -/
theorem grouped_fails : ∀ x y z : Lab, IsFace x y z →
    (¬ (0 < Zg (nums x y z) false ∧ 0 < Zg (nums x y z) true ∧ 0 < Jg (nums x y z)) ↔
      (x, y, z) ∈ [(Lab.B, Lab.C, Lab.A), (.C, .B, .A), (.B, .E, .A), (.E, .B, .A), (.B, .D, .B),
        (.D, .B, .B)]) := by decide +kernel

/-! ### "The minima appear in Section 9.7" -/
/-- the triples `(a,b,J)` compared with zero, grouped as above -/
def trip (x y z : Lab) : List (ℚ × ℚ × ℚ) :=
  let p := nums x y z
  let one := fun q : ℕ × ℕ => (Z p false q.1 q.2, Z p true q.1 q.2, Jpq p q.1 q.2)
  bdry.map one ++ if Single x y z then intr.map one else [(Zg p false, Zg p true, Jg p)]
def letters : List Lab := [.A, .B, .C, .D, .E, .X]
def tripFace (x y z : Lab) : List (ℚ × ℚ × ℚ) :=
  letters.flatMap fun a => letters.flatMap fun b => letters.flatMap fun c =>
    if ({a, b, c} : Multiset Lab) = {x, y, z} then trip a b c else []
/-- `m` is the least entry, rounded down in units of `10⁻⁵` -/
def Least (l : List ℚ) (m : ℤ) : Prop := (∀ q ∈ l, (m : ℚ) ≤ q * 100000) ∧ ∃ q ∈ l, Down q m
instance (l : List ℚ) (m : ℤ) : Decidable (Least l m) := by unfold Least; infer_instance
/-- a row; the two negative `J` are omitted from the last column -/
def TRow (x y z : Lab) (a b J : ℤ) : Prop :=
  Least ((tripFace x y z).map (·.1)) a ∧ Least ((tripFace x y z).map (·.2.1)) b ∧
    Least (((tripFace x y z).map (·.2.2)).filter (0 ≤ ·)) J
instance (x y z : Lab) (a b J : ℤ) : Decidable (TRow x y z a b J) := by unfold TRow; infer_instance

/-- the columns `a, b, J` of the table in Section 9.7 -/
theorem minima : TRow .A .C .X 2372 6823 9167 ∧ TRow .A .B .C 954 390 1268 ∧
    TRow .A .B .E 15 1268 94 ∧ TRow .B .B .C 113 9762 10251 ∧ TRow .B .D .E 1182 6157 9056 ∧
    TRow .B .B .D 137 416 2214 ∧ TRow .D .D .E 1005 6515 2375 := by decide +kernel

end OuterSquarePrinted
end KeplerHand
