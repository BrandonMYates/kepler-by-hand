module

public import KeplerHand.Harmonic
public import KeplerHand.Legendre

/-! Chapter 1 (Cover.tex): the statements printed at the start of the chapter and in the proof
of "The harmonic bound", each stated as in the text. The theorem itself is `harmonicBound`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace HarmonicPrinted
open Harmonic

/-! ### The contact function (opening of the chapter) -/

/-- "The hypothesis `|p_i - p_j| ≥ 1` is equivalent to `v_i · v_j ≤ c(1+u_i, 1+u_j)`." -/
theorem sep_iff_le_contact (v w : V3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (x y : ℝ) (hx : 0 < x)
    (hy : 0 < y) : 1 ≤ dist (x • v) (y • w) ↔ inner ℝ v w ≤ contact x y := by
  have e : dist (x • v) (y • w) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * inner ℝ v w := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, hv, hw, real_inner_smul_left,
      real_inner_smul_right]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hd : 0 ≤ dist (x • v) (y • w) := dist_nonneg
  have h2 : 0 < 2 * x * y := by positivity
  rw [contact, le_div_iff₀ h2]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- "`c_x = (1 - (y² - 1)/x²)/(2y)`". -/
theorem contact_hasDerivAt_left {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun x => contact x y) ((1 - (y ^ 2 - 1) / x ^ 2) / (2 * y)) x := by
  have h := (((hasDerivAt_id x).pow 2).add_const (y ^ 2) |>.sub_const 1).div
    (((hasDerivAt_id x).const_mul 2).mul_const y) (by simp [hx, hy])
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- `c` is symmetric, so the other partial derivative has the same form. -/
theorem contact_comm (x y : ℝ) : contact x y = contact y x := by
  unfold contact; ring

theorem contact_hasDerivAt_right {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun y => contact x y) ((1 - (x ^ 2 - 1) / y ^ 2) / (2 * x)) y := by
  simpa only [contact_comm x] using contact_hasDerivAt_left hy hx

/-- "The partial derivatives are positive on the square `1 ≤ x, y ≤ 1.26`, since
`1.26² - 1 < 1`." -/
theorem contact_partials_pos :
    (1.26 : ℝ) ^ 2 - 1 < 1 ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ 1.26 → 1 ≤ y → y ≤ 1.26 →
      0 < deriv (fun x => contact x y) x ∧ 0 < deriv (fun y => contact x y) y := by
  have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → y ≤ 1.26 → 0 < (1 - (y ^ 2 - 1) / x ^ 2) / (2 * y) := by
    intro x y hx hy hy'
    have : (y ^ 2 - 1) / x ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    exact div_pos (by linarith) (by linarith)
  refine ⟨by norm_num, fun x y h1 h2 h3 h4 => ?_⟩
  rw [(contact_hasDerivAt_left (by linarith) (by linarith)).deriv,
    (contact_hasDerivAt_right (by linarith) (by linarith)).deriv]
  exact ⟨key x y h1 h3 h4, key y x h3 h1 h2⟩

/-- "We have the exact expansion `c(1+u,1+v) = .5 + .5(u+v) - (3+u+v)/(2(1+u)(1+v)) uv`." -/
theorem contact_expansion {u v : ℝ} (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) :
    contact (1 + u) (1 + v) =
      0.5 + 0.5 * (u + v) - (3 + u + v) / (2 * (1 + u) * (1 + v)) * (u * v) := by
  unfold contact; field_simp; ring

/-- The coefficient of `uv` before subtraction. -/
noncomputable def uvCoeff (u v : ℝ) : ℝ := (3 + u + v) / (2 * (1 + u) * (1 + v))

theorem uvCoeff_comm (u v : ℝ) : uvCoeff u v = uvCoeff v u := by unfold uvCoeff; ring

theorem uvCoeff_hasDerivAt {u v : ℝ} (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) :
    HasDerivAt (fun u => uvCoeff u v) (-(2 + v) / (2 * (1 + u) ^ 2 * (1 + v))) u := by
  have h := (((hasDerivAt_id u).const_add 3).add_const v).div
    ((((hasDerivAt_id u).const_add 1).const_mul 2).mul_const (1 + v)) (by simp [hu, hv])
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- "The coefficient of `uv` before subtraction decreases in either lift by differentiation":
both partial derivatives are negative and it is strictly decreasing in each lift. -/
theorem uvCoeff_decreasing :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      deriv (fun u => uvCoeff u v) u < 0 ∧ deriv (fun v => uvCoeff u v) v < 0) ∧
    (∀ v : ℝ, 0 ≤ v → StrictAntiOn (fun u => uvCoeff u v) (Set.Ici 0)) ∧
    (∀ u : ℝ, 0 ≤ u → StrictAntiOn (fun v => uvCoeff u v) (Set.Ici 0)) := by
  have d : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → deriv (fun u => uvCoeff u v) u < 0 := by
    intro u v hu hv
    rw [(uvCoeff_hasDerivAt (by linarith) (by linarith)).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have m : ∀ v : ℝ, 0 ≤ v → StrictAntiOn (fun u => uvCoeff u v) (Set.Ici 0) := by
    intro v hv
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun u hu => ?_) (fun u hu => ?_)
    · have hu' : (0 : ℝ) ≤ u := hu
      exact (uvCoeff_hasDerivAt (by linarith) (by linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hu
      exact d u v (le_of_lt hu) hv
  refine ⟨fun u v hu hv => ⟨d u v hu hv, ?_⟩, m, fun u hu => ?_⟩
  · simpa only [uvCoeff_comm u] using d v u hv hu
  · simpa only [uvCoeff_comm u] using m u hu

/-! ### The geometry of a pair -/

/-- "`.26²(3+2·.26)/(2(1.26)²) > .074`". -/
theorem coeff_074 : (0.26 : ℝ) ^ 2 * (3 + 2 * 0.26) / (2 * 1.26 ^ 2) > 0.074 := by norm_num

/-- "`.5+.13(a_i+a_j)-.074a_i a_j ≤ .686`" for weights in `[0,1]`. -/
theorem bound_686 {a b : ℝ} (ha' : a ≤ 1) (hb' : b ≤ 1) :
    0.5 + 0.13 * (a + b) - 0.074 * a * b ≤ 0.686 := by nlinarith

section config
variable {n : ℕ}

/-- `a_i = u_i/.26` -/
noncomputable def wa (p : Fin n → V3) (i : Fin n) : ℝ := lift p i / 0.26
/-- `l_i = 1 - a_i` -/
noncomputable def wl (p : Fin n → V3) (i : Fin n) : ℝ := 1 - wa p i

lemma wa_nonneg {p : Fin n → V3} (hp : IsLocal p) (i : Fin n) : 0 ≤ wa p i :=
  div_nonneg (by have := hp.one_le i; unfold lift; linarith) (by norm_num)
lemma wa_le {p : Fin n → V3} (hp : IsLocal p) (i : Fin n) : wa p i ≤ 1 := by
  have := hp.le i
  unfold wa lift; rw [div_le_one (by norm_num)]; linarith

/-- "The geometry gives `t ≤ .5+.13(a_i+a_j)-.074a_i a_j ≤ .686` for distinct indices." -/
theorem geometry {p : Fin n → V3} (hp : IsLocal p) {i k : Fin n} (hik : i ≠ k) :
    (inner ℝ (dir p i) (dir p k) : ℝ) ≤ 0.5 + 0.13 * (wa p i + wa p k) - 0.074 * wa p i * wa p k ∧
      0.5 + 0.13 * (wa p i + wa p k) - 0.074 * wa p i * wa p k ≤ 0.686 := by
  have hnorm : ∀ i, ‖p i‖ = 1 + 0.26 * wa p i := fun i => by unfold wa lift; ring
  have hpos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  refine ⟨dot_le (wa_nonneg hp i) (wa_le hp i) (wa_nonneg hp k) (wa_le hp k) ?_,
    bound_686 (wa_le hp i) (wa_le hp k)⟩
  have hd := hp.sep i k hik
  have e1 := norm_sub_sq_real (p i) (p k)
  rw [← dist_eq_norm] at e1
  have e2 : inner ℝ (dir p i) (dir p k) = ‖p i‖⁻¹ * (‖p k‖⁻¹ * inner ℝ (p i) (p k)) := by
    rw [dir, dir, real_inner_smul_left, real_inner_smul_right]
  have e3 : ‖p i‖ * ‖p k‖ * inner ℝ (dir p i) (dir p k) = inner ℝ (p i) (p k) := by
    rw [e2]; have := (hpos i).ne'; have := (hpos k).ne'; field_simp
  rw [← hnorm, ← hnorm, e3]
  nlinarith

/-- "Then `K_{ij} ≤ 0`" for distinct indices. -/
theorem K_offdiag {p : Fin n → V3} (hp : IsLocal p) {i k : Fin n} (hik : i ≠ k) :
    K (wl p) (wa p) (dir p) i k ≤ 0 :=
  K_nonpos (wa_nonneg hp i) (wa_le hp i) (wa_nonneg hp k) (wa_le hp k) (geometry hp hik).1

end config

/-! ### The expansion at `t = .5 + y` -/

/-- The coefficients of `(t - .686) Q(t) - H(t)` in ascending powers of `y`, where `t = .5 + y`. -/
noncomputable def cY : ℕ → ℝ
  | 0 => 143883433415916730653/78125000000000000000000
  | 1 => 52479938621269721851/1562500000000000000000
  | 2 => 13772871242873903901/62500000000000000000
  | 3 => 15418206745561727/31250000000000000
  | 4 => 40908427111319/1000000000000000
  | 5 => -239580058697/200000000000
  | 6 => -763262761/500000000
  | 7 => -355841/500000
  | 8 => -111/1000
  | 9 => 0
  | _ => 0

/-- The numbers `cY` are the coefficients. The degree nine coefficient cancels. -/
theorem expY (y : ℝ) : (0.5 + y - 0.686) * Q (0.5 + y) - pH (0.5 + y) =
    ∑ i ∈ Finset.range 10, cY i * y ^ i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cY]; unfold pH Q V; ring

theorem cY_nine : cY 9 = 0 := by simp only [cY]

/-- A polynomial function has only one list of coefficients. -/
theorem coeff_unique (d : ℕ → ℝ) (N : ℕ) (h : ∀ t : ℝ, ∑ i ∈ Finset.range N, d i * t ^ i = 0) :
    ∀ i < N, d i = 0 := by
  have hp : (∑ i ∈ Finset.range N, Polynomial.C (d i) * Polynomial.X ^ i) = 0 := by
    refine Polynomial.funext fun t => ?_
    simpa [Polynomial.eval_finsetSum] using h t
  intro i hi
  have := congrArg (fun q : Polynomial ℝ => q.coeff i) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi] using this

/-- "the coefficients of `(t-.686)Q(t)-H(t)` in ascending powers of `y` exceed
`(.0018, .033, .22, .49, .04, -1.2, -1.53, -.72, -.12)`. The degree-nine coefficient cancels."
Stated for any list of coefficients of this polynomial. -/
theorem coeffs_exceed (d : ℕ → ℝ) (h : ∀ y : ℝ,
    (0.5 + y - 0.686) * Q (0.5 + y) - pH (0.5 + y) = ∑ i ∈ Finset.range 10, d i * y ^ i) :
    d 0 > 0.0018 ∧ d 1 > 0.033 ∧ d 2 > 0.22 ∧ d 3 > 0.49 ∧ d 4 > 0.04 ∧ d 5 > -1.2 ∧
      d 6 > -1.53 ∧ d 7 > -0.72 ∧ d 8 > -0.12 ∧ d 9 = 0 := by
  have e := coeff_unique (fun i => d i - cY i) 10 (fun t => by
    simp only [sub_mul, Finset.sum_sub_distrib, ← h t, ← expY t, sub_self])
  have f : ∀ i < 10, d i = cY i := fun i hi => sub_eq_zero.1 (e i hi)
  rw [f 0 (by norm_num), f 1 (by norm_num), f 2 (by norm_num), f 3 (by norm_num),
    f 4 (by norm_num), f 5 (by norm_num), f 6 (by norm_num), f 7 (by norm_num),
    f 8 (by norm_num), f 9 (by norm_num)]
  simp only [cY]
  norm_num

/-- "`.49 y³` covers all the negative terms since `y < .2`". -/
theorem cubic_covers {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 0.2) :
    1.2 * y ^ 5 + 1.53 * y ^ 6 + 0.72 * y ^ 7 + 0.12 * y ^ 8 ≤ 0.49 * y ^ 3 := by
  have h1' : y ≤ 1 / 5 := by linarith
  have p2 : y ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ h0 h1' 2
  have p3 : y ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ h0 h1' 3
  have p4 : y ^ 4 ≤ (1 / 5) ^ 4 := pow_le_pow_left₀ h0 h1' 4
  have p5 : y ^ 5 ≤ (1 / 5) ^ 5 := pow_le_pow_left₀ h0 h1' 5
  have hb : 0 ≤ 0.49 - 1.2 * y ^ 2 - 1.53 * y ^ 3 - 0.72 * y ^ 4 - 0.12 * y ^ 5 := by
    norm_num at p2 p3 p4 p5 ⊢; linarith
  have := mul_nonneg (pow_nonneg h0 3) hb
  nlinarith

/-- "`H(t) ≤ (t-.686)Q(t)`" for `t = .5 + y`, `0 ≤ y ≤ .186`. -/
theorem H_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.186) :
    pH (0.5 + y) ≤ (0.5 + y - 0.686) * Q (0.5 + y) := pH_le (by linarith) (by linarith)

/-! ### Legendre coefficients -/

/-- `A_j`, the Legendre coefficients of `A(t) = (t - .5) Q(t)`. -/
noncomputable def cA : ℕ → ℝ
  | 0 => 120997377210813677503/1230468750000000000000
  | 1 => 609831034543444677389/2255859375000000000000
  | 2 => 11708962067838932359/33837890625000000000
  | 3 => 1997139000182508629/6284179687500000000
  | 4 => 372977801505371/1955078125000000
  | 5 => 474969786923/6398437500000
  | 6 => 276569/1353515625
  | 7 => 81188/113953125
  | 8 => 1472/804375
  | 9 => 128/12155
  | _ => 0

/-- `G_j`, the Legendre coefficients of `G(t) = (t - .63) Q(t)`. -/
noncomputable def cG : ℕ → ℝ
  | 0 => 3126077566482786738289/61523437500000000000000
  | 1 => 120836462888176185149/751953125000000000000
  | 2 => 16237935887079141667/67675781250000000000
  | 3 => 12745540694567893/49095153808593750
  | 4 => 686518534473753/3910156250000000
  | 5 => 486984374183/6398437500000
  | 6 => -504926/1353515625
  | 7 => -81964/37984375
  | 8 => -608/804375
  | 9 => 128/12155
  | _ => 0

/-- `H_j`, the Legendre coefficients of `H(t) = (t - .707) V(t)`. -/
noncomputable def cH : ℕ → ℝ
  | 0 => 19237774158042435371/984375000000000000000
  | 1 => 3942085343294389811/41250000000000000000
  | 2 => 5787539359193607943/34650000000000000000
  | 3 => 37924177881867597/178750000000000000
  | 4 => 4048770663345491/25025000000000000
  | 5 => 390983403/5000000000
  | 6 => 16292663/21656250000
  | 7 => 115517/17531250
  | 8 => 272/804375
  | 9 => 128/12155
  | _ => 0

/-- "`(2j+1)tP_j = (j+1)P_{j+1} + jP_{j-1}`" -/
theorem leg_recurrence (j : ℕ) (hj : 1 ≤ j) (t : ℝ) :
    (2 * (j : ℝ) + 1) * t * legP j t = (j + 1) * legP (j + 1) t + j * legP (j - 1) t := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h : legP (k + 1 + 1) t = ((2 * (k : ℝ) + 3) * t * legP (k + 1) t - ((k : ℝ) + 1) * legP k t)
      / ((k : ℝ) + 2) := rfl
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [h, Nat.add_sub_cancel]; push_cast; field_simp; ring

/-- "with `P_j(1) = 1`" -/
theorem legP_one (j : ℕ) : legP j 1 = 1 := by
  have h : legP j 1 = 1 ∧ legP (j + 1) 1 = 1 := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h : legP (k + 1 + 1) 1 = ((2 * (k : ℝ) + 3) * 1 * legP (k + 1) 1
        - ((k : ℝ) + 1) * legP k 1) / ((k : ℝ) + 2) := rfl
      have hk : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [h, ih.1, ih.2]; field_simp; ring
  exact h.1

theorem sumA (t : ℝ) : pA t = ∑ j ∈ Finset.range 10, cA j * legP j t := by
  rw [expA]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, cA]; ring
theorem sumG (t : ℝ) : pG t = ∑ j ∈ Finset.range 10, cG j * legP j t := by
  rw [expG]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, cG]; ring
theorem sumH (t : ℝ) : pH t = ∑ j ∈ Finset.range 10, cH j * legP j t := by
  rw [expH]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, cH]; ring

/-- The coefficients of the monomials in terms of Legendre coefficients, up to degree nine. -/
noncomputable def toMono (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0 - 1/2 * c 2 + 3/8 * c 4 - 5/16 * c 6 + 35/128 * c 8
  | 1 => c 1 - 3/2 * c 3 + 15/8 * c 5 - 35/16 * c 7 + 315/128 * c 9
  | 2 => 3/2 * c 2 - 15/4 * c 4 + 105/16 * c 6 - 315/32 * c 8
  | 3 => 5/2 * c 3 - 35/4 * c 5 + 315/16 * c 7 - 1155/32 * c 9
  | 4 => 35/8 * c 4 - 315/16 * c 6 + 3465/64 * c 8
  | 5 => 63/8 * c 5 - 693/16 * c 7 + 9009/64 * c 9
  | 6 => 231/16 * c 6 - 3003/32 * c 8
  | 7 => 429/16 * c 7 - 6435/32 * c 9
  | 8 => 6435/128 * c 8
  | 9 => 12155/128 * c 9
  | _ => 0

/-- Legendre coefficients are unique, so `cA`, `cG`, `cH` are *the* Legendre coefficients. -/
theorem legendre_unique (c d : ℕ → ℝ) (h : ∀ t : ℝ,
    ∑ j ∈ Finset.range 10, c j * legP j t = ∑ j ∈ Finset.range 10, d j * legP j t) :
    ∀ j < 10, c j = d j := by
  have e := coeff_unique (toMono fun j => c j - d j) 10 (fun t => by
    have ht := h t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2, l3, l4, l5, l6, l7, l8,
      l9, toMono] at ht ⊢
    linear_combination ht)
  have e9 := e 9 (by norm_num)
  have e8 := e 8 (by norm_num)
  have e7 := e 7 (by norm_num)
  have e6 := e 6 (by norm_num)
  have e5 := e 5 (by norm_num)
  have e4 := e 4 (by norm_num)
  have e3 := e 3 (by norm_num)
  have e2 := e 2 (by norm_num)
  have e1 := e 1 (by norm_num)
  have e0 := e 0 (by norm_num)
  simp only [toMono] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have q9 : c 9 = d 9 := by linarith
  have q8 : c 8 = d 8 := by linarith
  have q7 : c 7 = d 7 := by linarith
  have q6 : c 6 = d 6 := by linarith
  have q5 : c 5 = d 5 := by linarith
  have q4 : c 4 = d 4 := by linarith
  have q3 : c 3 = d 3 := by linarith
  have q2 : c 2 = d 2 := by linarith
  have q1 : c 1 = d 1 := by linarith
  have q0 : c 0 = d 0 := by linarith
  intro j hj
  interval_cases j <;> assumption

/-- Three lists of numbers are the Legendre coefficients of `A`, `G`, `H`. -/
structure IsCoeffs (a g h : ℕ → ℝ) : Prop where
  A : ∀ t, pA t = ∑ j ∈ Finset.range 10, a j * legP j t
  G : ∀ t, pG t = ∑ j ∈ Finset.range 10, g j * legP j t
  H : ∀ t, pH t = ∑ j ∈ Finset.range 10, h j * legP j t

theorem isCoeffs : IsCoeffs cA cG cH := ⟨sumA, sumG, sumH⟩

theorem IsCoeffs.eq {a g h : ℕ → ℝ} (c : IsCoeffs a g h) :
    ∀ j < 10, a j = cA j ∧ g j = cG j ∧ h j = cH j := fun j hj =>
  ⟨legendre_unique _ _ (fun t => by rw [← c.A, ← sumA]) j hj,
   legendre_unique _ _ (fun t => by rw [← c.G, ← sumG]) j hj,
   legendre_unique _ _ (fun t => by rw [← c.H, ← sumH]) j hj⟩

/-- The printed lower bounds `40, 656, 93, 205, 161, 71, 53, 25`. -/
def printedLower : ℕ → ℝ
  | 1 => 40 | 2 => 656 | 3 => 93 | 4 => 205 | 5 => 161 | 6 => 71 | 7 => 53 | 8 => 25 | _ => 0

/-- "For `1 ≤ j ≤ 8`, `A_j > 0`, and the respective lower bounds for `10⁶(H_j - G_j²/A_j)` are
`40, 656, 93, 205, 161, 71, 53, 25`." -/
theorem schur_bounds {a g h : ℕ → ℝ} (c : IsCoeffs a g h) (j : ℕ) (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    0 < a j ∧ printedLower j < 10 ^ 6 * (h j - g j ^ 2 / a j) := by
  obtain ⟨ea, eg, eh⟩ := c.eq j (by omega)
  rw [ea, eg, eh]
  interval_cases j <;> simp only [cA, cG, cH, printedLower] <;> norm_num

/-- "For `j = 9` the three coefficients are equal and positive." -/
theorem ninth {a g h : ℕ → ℝ} (c : IsCoeffs a g h) : a 9 = g 9 ∧ g 9 = h 9 ∧ 0 < a 9 := by
  obtain ⟨ea, eg, eh⟩ := c.eq 9 (by omega)
  rw [ea, eg, eh]
  simp only [cA, cG, cH]; norm_num

/-! ### The displayed inequality -/

/-- The right side of the displayed inequality, with `M = ∑ a_i l_i`. -/
noncomputable def rhs (a g h : ℕ → ℝ) (S n M : ℝ) : ℝ :=
  a 0 * S ^ 2 + 2 * g 0 * S * (n - S) + h 0 * (n - S) ^ 2 - pA 1 * S - pH 1 * (n - S)
    + (pA 1 - 2 * pG 1 + pH 1) * M

/-- "Comparing with the diagonal upper bound gives `0 ≥ A₀S² + 2G₀S(n-S) + …`", for every local
configuration, with `S = ∑ l_i` (which is `n - U/.26`). -/
theorem displayed {a g h : ℕ → ℝ} (c : IsCoeffs a g h) {n : ℕ} {p : Fin n → V3}
    (hp : IsLocal p) :
    rhs a g h (∑ i, wl p i) n (∑ i, wa p i * wl p i) ≤ 0 := by
  obtain ⟨ea, eg, eh⟩ := c.eq 0 (by omega)
  have hv : ∀ i, ‖dir p i‖ = 1 := fun i => by
    have : 0 < ‖p i‖ := by linarith [hp.one_le i]
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']
  have hdiag : ∀ i, K (wl p) (wa p) (dir p) i i = pA 1 * (wl p i - wa p i * wl p i)
      + pG 1 * (2 * (wa p i * wl p i)) + pH 1 * (wa p i - wa p i * wl p i) := fun i => by
    rw [K, real_inner_self_eq_norm_sq, hv]; simp only [wl]; ring_nf
  have hup : ∑ i, ∑ k, K (wl p) (wa p) (dir p) i k ≤ ∑ i, K (wl p) (wa p) (dir p) i i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have := Finset.sum_nonpos (s := Finset.univ.erase i)
      (f := fun k => K (wl p) (wa p) (dir p) i k)
      fun k hk => K_offdiag hp (Finset.ne_of_mem_erase hk).symm
    linarith
  have key := (sum_K_ge legendrePSD (dir p) hv (wl p) (wa p)).trans hup
  simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at key
  have hT : ∑ i, wa p i = n - ∑ i, wl p i := by simp [wl, Finset.sum_sub_distrib]
  rw [hT] at key
  rw [rhs, ea, eg, eh]
  simp only [cA, cG, cH]
  linarith

/-- `S = ∑ l_i = n - E`, `E = U/.26`. -/
theorem S_eq {n : ℕ} (p : Fin n → V3) : ∑ i, wl p i = n - U p / 0.26 := by
  simp [wl, wa, Finset.sum_sub_distrib, U, Finset.sum_div]

/-- "For `s = S-11.991 ≥ 0`, `m = n-15 ≥ 0` the right side exceeds
`.0005+.769s+.583m+.016s²+.062sm+.019m²+.123∑a_i l_i`." -/
theorem rhs_exceeds {a g h : ℕ → ℝ} (c : IsCoeffs a g h) {S n M : ℝ} (hs : 0 ≤ S - 11.991)
    (hm : 0 ≤ n - 15) (hM : 0 ≤ M) :
    0.0005 + 0.769 * (S - 11.991) + 0.583 * (n - 15) + 0.016 * (S - 11.991) ^ 2
      + 0.062 * (S - 11.991) * (n - 15) + 0.019 * (n - 15) ^ 2 + 0.123 * M < rhs a g h S n M := by
  obtain ⟨ea, eg, eh⟩ := c.eq 0 (by omega)
  rw [rhs, ea, eg, eh, A1, G1, H1]
  simp only [cA, cG, cH]
  obtain ⟨s, rfl⟩ : ∃ s, S = 11.991 + s := ⟨S - 11.991, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 15 + m := ⟨n - 15, by ring⟩
  have hs' : 0 ≤ s := by linarith
  have hm' : 0 ≤ m := by linarith
  have h1 := mul_nonneg hs' hs'
  have h2 := mul_nonneg hs' hm'
  have h3 := mul_nonneg hm' hm'
  ring_nf at h1 h2 h3 ⊢
  linarith

end HarmonicPrinted
end KeplerHand
