module

public import Mathlib

/-! # Verified fixed point interval arithmetic, evaluated by the kernel

`E` is a syntax of real expressions, `E.eval` its value and `E.ival` an enclosure computed
with integers over the denominator `S`. `box_check` transfers a kernel computation to reals.
Use the tactic `num_bound` of `KeplerHand.Numerics.Tactic`. -/

@[expose] public section

namespace KeplerHand.Num

/-- `[lo/S, hi/S]` -/
structure I where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- `x ∈ [lo/S, hi/S]` -/
def Mem (S : ℕ) (x : ℝ) (i : I) : Prop := (i.lo : ℝ) ≤ x * S ∧ x * S ≤ (i.hi : ℝ)

/-- ceiling division -/
def cdiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))
def fdiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

lemma fdiv_le {a : ℤ} {b : ℕ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a (by exact_mod_cast hb.ne')

lemma le_cdiv {a : ℤ} {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((cdiv a b : ℤ) : ℝ) := by
  have := fdiv_le (a := -a) hb
  unfold cdiv; unfold fdiv at this
  push_cast at this ⊢
  rw [neg_div] at this; linarith

namespace I

def rat (S : ℕ) (n : ℤ) (d : ℕ) : I := ⟨fdiv (n * S) d, cdiv (n * S) d⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def sub (a b : I) : I := ⟨a.lo - b.hi, a.hi - b.lo⟩
def mul (S : ℕ) (a b : I) : I :=
  match decide (0 ≤ a.lo), decide (0 ≤ b.lo) with
  | true, true => ⟨fdiv (a.lo * b.lo) S, cdiv (a.hi * b.hi) S⟩
  | _, _ =>
    ⟨fdiv (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S,
     cdiv (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S⟩
def inv (S : ℕ) (a : I) : Option I :=
  if 0 < a.lo then some ⟨fdiv (S * S) a.hi.toNat, cdiv (S * S) a.lo.toNat⟩
  else if a.hi < 0 then
    some ⟨-cdiv (S * S) (-a.hi).toNat, -fdiv (S * S) (-a.lo).toNat⟩
  else none
/-- divide by a natural number -/
def divN (a : I) (n : ℕ) : I := ⟨fdiv a.lo n, cdiv a.hi n⟩
def mulN (a : I) (n : ℕ) : I := ⟨a.lo * n, a.hi * n⟩
def imin (a b : I) : I := ⟨min a.lo b.lo, min a.hi b.hi⟩
def imax (a b : I) : I := ⟨max a.lo b.lo, max a.hi b.hi⟩
def iabs (a : I) : I := ⟨max 0 (max a.lo (-a.hi)), max a.hi (-a.lo)⟩

end I

section basic
set_option linter.unusedSectionVars false
variable {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : I}
include hS

lemma mem_rat (n : ℤ) {d : ℕ} (hd : 0 < d) : Mem S ((n : ℝ) / d) (I.rat S n d) := by
  have h1 := fdiv_le (a := n * S) hd
  have h2 := le_cdiv (a := n * S) hd
  push_cast at h1 h2
  constructor <;> simp only [I.rat] <;> rw [div_mul_eq_mul_div] <;> assumption

omit hS in
lemma mem_add (hx : Mem S x a) (hy : Mem S y b) : Mem S (x + y) (a.add b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [I.add] <;> push_cast <;> linarith
omit hS in
lemma mem_neg (hx : Mem S x a) : Mem S (-x) a.neg := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> simp only [I.neg] <;> push_cast <;> linarith
omit hS in
lemma mem_sub (hx : Mem S x a) (hy : Mem S y b) : Mem S (x - y) (a.sub b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [I.sub] <;> push_cast <;> linarith

omit hS in
lemma mul_corner {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hy : ∀ z : ℝ, min (z * c) (z * d) ≤ z * y ∧ z * y ≤ max (z * c) (z * d) := by
    intro z
    rcases le_total 0 z with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 hz),
        (mul_le_mul_of_nonneg_left h4 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 hz),
        (mul_le_mul_of_nonpos_left h3 hz).trans (le_max_left _ _)⟩
  have hx : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hz),
        (mul_le_mul_of_nonneg_right h2 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hz),
        (mul_le_mul_of_nonpos_right h1 hz).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (hy a).1 (hy b).1).trans hx.1, hx.2.trans (max_le_max (hy a).2 (hy b).2)⟩

lemma mem_mul (hx : Mem S x a) (hy : Mem S y b) : Mem S (x * y) (a.mul S b) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have e : x * y * S = (x * S) * (y * S) / S := by field_simp
  have key := mul_corner hx.1 hx.2 hy.1 hy.2
  unfold I.mul
  split
  · rename_i h1 h2
    have h1 : (0 : ℝ) ≤ a.lo := by exact_mod_cast of_decide_eq_true h1
    have h2 : (0 : ℝ) ≤ b.lo := by exact_mod_cast of_decide_eq_true h2
    constructor <;> rw [e]
    · refine (fdiv_le hS).trans ?_
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul hx.1 hy.1 h2 (h1.trans hx.1)) hS'.le
    · refine le_trans ?_ (le_cdiv hS)
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul hx.2 hy.2 (h2.trans hy.1)
        (h1.trans (hx.1.trans hx.2))) hS'.le
  · constructor <;> rw [e]
    · refine (fdiv_le hS).trans ?_
      push_cast
      gcongr
      exact key.1
    · refine le_trans ?_ (le_cdiv hS)
      push_cast
      gcongr
      exact key.2

lemma mem_inv {c : I} (hx : Mem S x a) (h : a.inv S = some c) : Mem S x⁻¹ c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨h1, h2⟩ := hx
  unfold I.inv at h
  split_ifs at h with p q
  · obtain rfl := Option.some.inj h
    have p' : (0 : ℝ) < a.lo := by exact_mod_cast p
    have r' := p'.trans_le (h1.trans h2)
    have r : 0 < a.hi := by exact_mod_cast r'
    have t1 : ((a.lo.toNat : ℕ) : ℝ) = a.lo := by exact_mod_cast Int.toNat_of_nonneg p.le
    have t2 : ((a.hi.toNat : ℕ) : ℝ) = a.hi := by exact_mod_cast Int.toNat_of_nonneg r.le
    have xS := p'.trans_le h1
    have x0 : 0 < x := pos_of_mul_pos_left xS hS'.le
    have e : x⁻¹ * S = (S * S) / (x * S) := by field_simp
    constructor <;> rw [e]
    · refine (fdiv_le (by omega)).trans ?_
      rw [t2]; push_cast; gcongr
    · refine le_trans ?_ (le_cdiv (by omega))
      rw [t1]; push_cast; gcongr
  · obtain rfl := Option.some.inj h
    have q' : (a.hi : ℝ) < 0 := by exact_mod_cast q
    have r' := (h1.trans h2).trans_lt q'
    have r : a.lo < 0 := by exact_mod_cast r'
    have t1 : (((-a.lo).toNat : ℕ) : ℝ) = -a.lo := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -a.lo)
    have t2 : (((-a.hi).toNat : ℕ) : ℝ) = -a.hi := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -a.hi)
    have xS := h2.trans_lt q'
    have x0 : 0 < -x := by
      by_contra hc
      have := mul_nonneg (by linarith : 0 ≤ x) hS'.le
      linarith
    have xS' : 0 < -x * S := by linarith
    have e : x⁻¹ * S = -((S * S) / (-x * S)) := by
      have : x ≠ 0 := by rintro rfl; simp at x0
      field_simp
    constructor <;> rw [e] <;> push_cast <;> apply neg_le_neg
    · refine le_trans ?_ (le_cdiv (by omega))
      rw [t2]; push_cast
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    · refine (fdiv_le (by omega)).trans ?_
      rw [t1]; push_cast
      exact div_le_div_of_nonneg_left (by positivity) xS' (by linarith)

omit hS in
lemma mem_divN {n : ℕ} (hn : 0 < n) (hx : Mem S x a) : Mem S (x / n) (a.divN n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : x / n * S = (x * S) / n := by ring
  constructor <;> rw [e]
  · refine (fdiv_le hn).trans ?_
    gcongr; exact hx.1
  · refine le_trans ?_ (le_cdiv hn)
    gcongr; exact hx.2
omit hS in
lemma mem_mulN (n : ℕ) (hx : Mem S x a) : Mem S (x * n) (a.mulN n) := by
  have e : x * n * S = (x * S) * n := by ring
  constructor <;> rw [e] <;> simp only [I.mulN] <;> push_cast <;> gcongr
  exacts [hx.1, hx.2]

lemma mem_min (hx : Mem S x a) (hy : Mem S y b) : Mem S (min x y) (a.imin b) := by
  constructor <;> simp only [I.imin] <;> push_cast <;>
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg S)]
  exacts [min_le_min hx.1 hy.1, min_le_min hx.2 hy.2]
lemma mem_max (hx : Mem S x a) (hy : Mem S y b) : Mem S (max x y) (a.imax b) := by
  constructor <;> simp only [I.imax] <;> push_cast <;>
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg S)]
  exacts [max_le_max hx.1 hy.1, max_le_max hx.2 hy.2]
lemma mem_abs (hx : Mem S x a) : Mem S |x| a.iabs := by
  have e : |x| * S = |x * S| := by rw [abs_mul, Nat.abs_cast]
  obtain ⟨h1, h2⟩ := hx
  constructor <;> rw [e] <;> simp only [I.iabs] <;> push_cast
  · exact max_le (abs_nonneg _) (max_le (h1.trans (le_abs_self _))
      ((neg_le_neg h2).trans (neg_le_abs _)))
  · exact abs_le'.2 ⟨h2.trans (le_max_left _ _), (neg_le_neg h1).trans (le_max_right _ _)⟩

end basic

/-! ### powers and roots -/

def I.pow (S : ℕ) (a : I) : ℕ → I
  | 0 => ⟨S, S⟩
  | 1 => a
  | n + 2 => (I.pow S a (n + 1)).mul S a
/-- even powers are nonnegative -/
def I.pow' (S : ℕ) (a : I) (n : ℕ) : I :=
  if n % 2 = 0 then I.pow S a.iabs n else I.pow S a n

lemma mem_pow {S : ℕ} (hS : 0 < S) {x : ℝ} {a : I} (hx : Mem S x a) :
    ∀ n, Mem S (x ^ n) (a.pow S n)
  | 0 => by constructor <;> simp [I.pow]
  | 1 => by simpa [I.pow] using hx
  | n + 2 => by rw [pow_succ]; exact mem_mul hS (mem_pow hS hx (n + 1)) hx

lemma mem_pow' {S : ℕ} (hS : 0 < S) {x : ℝ} {a : I} (hx : Mem S x a) (n : ℕ) :
    Mem S (x ^ n) (a.pow' S n) := by
  unfold I.pow'
  split_ifs with h
  · rw [← (Nat.even_iff.2 h).pow_abs]; exact mem_pow hS (mem_abs hS hx) n
  · exact mem_pow hS hx n

def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r =>
    let s := (r + n / r) / 2
    if s < r then newton n k s else r
def nsqrt (n : ℕ) : ℕ := newton n 200 (2 ^ (n.log2 / 2 + 1))
def sqrtLo (n : ℕ) : ℕ := if nsqrt n * nsqrt n ≤ n then nsqrt n else 0
def sqrtHi (n : ℕ) : ℕ :=
  if n ≤ nsqrt n * nsqrt n then nsqrt n
  else if n ≤ (nsqrt n + 1) * (nsqrt n + 1) then nsqrt n + 1 else n + 1

lemma sqrtLo_sq (n : ℕ) : sqrtLo n * sqrtLo n ≤ n := by unfold sqrtLo; split_ifs <;> simp_all
lemma le_sqrtHi_sq (n : ℕ) : n ≤ sqrtHi n * sqrtHi n := by
  unfold sqrtHi; split_ifs <;> first | assumption | nlinarith

def I.sqrt (S : ℕ) (a : I) : I := ⟨sqrtLo (a.lo.toNat * S), sqrtHi (a.hi.toNat * S)⟩

lemma mem_sqrt {S : ℕ} {x : ℝ} {a : I} (hx : Mem S x a) :
    Mem S (Real.sqrt x) (a.sqrt S) := by
  have e : Real.sqrt x * S = Real.sqrt (x * S * S) := by
    rw [mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_mul_self (by positivity)]
  constructor <;> rw [e] <;> simp only [I.sqrt] <;> push_cast
  · have h := sqrtLo_sq (a.lo.toNat * S)
    have h' : ((sqrtLo (a.lo.toNat * S) : ℕ) : ℝ) ^ 2 ≤ (a.lo.toNat : ℝ) * S := by
      rw [sq]; exact_mod_cast h
    rcases le_total a.lo 0 with h0 | h0
    · have : a.lo.toNat = 0 := by omega
      rw [this] at h' ⊢
      have h2 : ((sqrtLo (0 * S) : ℕ) : ℝ) = 0 := by
        have : ((sqrtLo (0 * S) : ℕ) : ℝ) ^ 2 ≤ 0 := by simpa using h'
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
      rw [h2]; positivity
    · have t : ((a.lo.toNat : ℕ) : ℝ) = a.lo := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [t] at h'
      apply Real.le_sqrt_of_sq_le
      exact h'.trans (by gcongr; exact hx.1)
  · have h := le_sqrtHi_sq (a.hi.toNat * S)
    rw [Real.sqrt_le_left (by positivity)]
    have h' : (a.hi.toNat : ℝ) * S ≤ ((sqrtHi (a.hi.toNat * S) : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast h
    refine le_trans ?_ h'
    gcongr
    exact hx.2.trans (by exact_mod_cast Int.self_le_toNat a.hi)

/-- the largest `r` below `2^b` with `r^k ≤ n`, bit by bit -/
def nroot (k n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | b + 1, r => if (r + 2 ^ b) ^ k ≤ n then nroot k n b (r + 2 ^ b) else nroot k n b r
def rootRaw (k n : ℕ) : ℕ := nroot k n (n.log2 / k + 1) 0
def rootLo (k n : ℕ) : ℕ := if rootRaw k n ^ k ≤ n then rootRaw k n else 0
def rootHi (k n : ℕ) : ℕ := if n ≤ (rootRaw k n + 1) ^ k then rootRaw k n + 1 else n + 1

lemma rootLo_pow {k : ℕ} (hk : 0 < k) (n : ℕ) : rootLo k n ^ k ≤ n := by
  unfold rootLo; split_ifs <;> simp_all [hk.ne']
lemma le_rootHi_pow {k : ℕ} (hk : 0 < k) (n : ℕ) : n ≤ rootHi k n ^ k := by
  unfold rootHi; split_ifs
  · assumption
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hk.ne' _)

/-- enclosure of `x ^ (1/k)` for `x ≥ 0` -/
def I.root (S k : ℕ) (a : I) : Option I :=
  if 0 < k ∧ 0 ≤ a.lo then
    some ⟨rootLo k (a.lo.toNat * S ^ (k - 1)), rootHi k (a.hi.toNat * S ^ (k - 1))⟩
  else none

lemma mem_root {S k : ℕ} (hS : 0 < S) {x : ℝ} {a c : I} (hx : Mem S x a)
    (h : a.root S k = some c) : Mem S (x ^ ((k : ℝ)⁻¹)) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold I.root at h
  split_ifs at h with p
  obtain ⟨hk, p⟩ := p
  obtain rfl := Option.some.inj h
  have p' : (0 : ℝ) ≤ a.lo := by exact_mod_cast p
  have x0 : 0 ≤ x := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hS'
    linarith [hx.1]
  have t1 : ((a.lo.toNat : ℕ) : ℝ) = a.lo := by exact_mod_cast Int.toNat_of_nonneg p
  have t2 : ((a.hi.toNat : ℕ) : ℝ) = a.hi := by
    have : (0 : ℝ) ≤ a.hi := p'.trans (hx.1.trans hx.2)
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast this)
  have e : (x ^ ((k : ℝ)⁻¹) * S) ^ k = x * S * S ^ (k - 1) := by
    rw [mul_pow, Real.rpow_inv_natCast_pow x0 hk.ne', mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hk]
  have nn : 0 ≤ x ^ ((k : ℝ)⁻¹) * S := by positivity
  constructor <;> push_cast
  · refine le_of_pow_le_pow_left₀ hk.ne' nn ?_
    rw [e]
    have := rootLo_pow hk (a.lo.toNat * S ^ (k - 1))
    calc _ ≤ ((a.lo.toNat * S ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := by push_cast; rw [t1]; gcongr; exact hx.1
  · refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
    rw [e]
    have := le_rootHi_pow hk (a.hi.toNat * S ^ (k - 1))
    calc _ ≤ ((a.hi.toNat * S ^ (k - 1) : ℕ) : ℝ) := by push_cast; rw [t2]; gcongr; exact hx.2
      _ ≤ _ := by exact_mod_cast this

/-! ### arctan -/

/-- `Σ_{j<n} (-y)^j/(2(k+j)+1)` -/
noncomputable def atP (y : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => 1 / ((2 * k + 1 : ℕ) : ℝ) - y * atP y (k + 1) n

lemma atP_eq (y : ℝ) (n k : ℕ) :
    atP y k n = ∑ j ∈ Finset.range n, (-y) ^ j / ((2 * (k + j) + 1 : ℕ) : ℝ) := by
  induction n generalizing k with
  | zero => simp [atP]
  | succ n ih =>
    rw [atP, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, add_zero]
    rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by ring]; ring

lemma arctan_series (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.arctan x - x * atP (x ^ 2) 0 n| ≤ x ^ (2 * n) * x / ((2 * n + 1 : ℕ) : ℝ) := by
  set f : ℝ → ℝ := fun x => Real.arctan x -
    ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) with hf
  have hfx : Real.arctan x - x * atP (x ^ 2) 0 n = f x := by
    rw [hf, atP_eq]; dsimp only
    rw [Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, ← pow_mul, zero_add]; ring
  have hd : ∀ t : ℝ, HasDerivAt f ((-1) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range n,
        (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range n, (-t ^ 2) ^ j) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have := ((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const
        ((2 * j + 1 : ℕ) : ℝ)
      convert this using 1
      have : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [neg_pow, ← pow_mul]
      field_simp
      simp
    convert (Real.hasDerivAt_arctan t).sub h1 using 1
    have h2 : (1 + t ^ 2) ≠ 0 := by positivity
    have := geom_sum_mul (-t ^ 2) n
    have e : (-t ^ 2) ^ n = (-1) ^ n * t ^ (2 * n) := by rw [neg_pow, ← pow_mul]
    rw [e] at this
    field_simp
    linarith
  have hg : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * n) * x / ((2 * n + 1 : ℕ) : ℝ))
      (t ^ (2 * n)) t := by
    intro t
    have := (hasDerivAt_pow (2 * n + 1) t).div_const ((2 * n + 1 : ℕ) : ℝ)
    have h0 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e1 : (fun x : ℝ => x ^ (2 * n) * x / ((2 * n + 1 : ℕ) : ℝ)) =
        fun x => x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by funext x; rw [pow_succ]
    rw [e1]
    have e2 : ((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n + 1 - 1) / ((2 * n + 1 : ℕ) : ℝ) =
        t ^ (2 * n) := by rw [mul_div_cancel_left₀ _ h0]; rfl
    rw [e2] at this
    exact this
  have hb : ∀ t : ℝ, |(-1) ^ n * t ^ (2 * n) / (1 + t ^ 2)| ≤ t ^ (2 * n) := by
    intro t
    have : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg this,
      abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    exact div_le_self this (by nlinarith [sq_nonneg t])
  have f0 : f 0 = 0 := by simp [hf]
  rw [hfx, abs_le]
  constructor
  · have m : Monotone fun x => f x + x ^ (2 * n) * x / ((2 * n + 1 : ℕ) : ℝ) :=
      monotone_of_hasDerivAt_nonneg (fun t => (hd t).add (hg t))
        fun t => by have := (abs_le.1 (hb t)).1; simp only [Pi.zero_apply]; linarith
    have := m hx
    simp only [f0] at this
    norm_num at this ⊢
    linarith
  · have m : Monotone fun x => x ^ (2 * n) * x / ((2 * n + 1 : ℕ) : ℝ) - f x :=
      monotone_of_hasDerivAt_nonneg (fun t => (hg t).sub (hd t))
        fun t => by have := (abs_le.1 (hb t)).2; simp only [Pi.zero_apply]; linarith
    have := m hx
    simp only [f0] at this
    norm_num at this ⊢
    linarith

lemma arctan_half (x : ℝ) :
    Real.arctan x = Real.arctan (x * (1 + Real.sqrt (1 + x ^ 2))⁻¹) * 2 := by
  set s := Real.sqrt (1 + x ^ 2) with hs
  have s2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hlt : (x * (1 + s)⁻¹) * (x * (1 + s)⁻¹) < 1 := by
    have : (x * (1 + s)⁻¹) * (x * (1 + s)⁻¹) = x ^ 2 / (1 + s) ^ 2 := by field_simp
    rw [this, div_lt_one (by positivity)]
    nlinarith
  rw [mul_two, Real.arctan_add hlt]
  congr 1
  have h1 : 1 - (x * (1 + s)⁻¹) * (x * (1 + s)⁻¹) ≠ 0 := by linarith
  rw [eq_div_iff h1]
  have h2 : (1 + s) ≠ 0 := by positivity
  field_simp
  have : x ^ 2 = s ^ 2 - 1 := by linarith
  rw [this]; ring

def I.atP (S : ℕ) (y : I) : ℕ → ℕ → I
  | _, 0 => ⟨0, 0⟩
  | k, n + 1 => (I.rat S 1 (2 * k + 1)).sub (y.mul S (I.atP S y (k + 1) n))

lemma mem_atP {S : ℕ} (hS : 0 < S) {y : ℝ} {a : I} (hy : Mem S y a) (n k : ℕ) :
    Mem S (Num.atP y k n) (a.atP S k n) := by
  induction n generalizing k with
  | zero => simp [Num.atP, I.atP, Mem]
  | succ n ih =>
    refine mem_sub ?_ (mem_mul hS hy (ih _))
    have := mem_rat hS 1 (d := 2 * k + 1) (by omega)
    simpa using this

/-- widen by the upper end of `e` -/
def I.widen (a e : I) : I := ⟨a.lo - e.hi, a.hi + e.hi⟩
lemma mem_widen {S : ℕ} {x y e : ℝ} {a b : I} (hx : Mem S x a) (he : Mem S e b)
    (h : |y - x| ≤ e) : Mem S y (a.widen b) := by
  have h0 := abs_le.1 h
  have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have h1 := mul_le_mul_of_nonneg_right h0.1 this
  have h2 := mul_le_mul_of_nonneg_right h0.2 this
  constructor <;> simp only [I.widen] <;> push_cast
  · linarith [hx.1, he.2]
  · linarith [hx.2, he.2]

/-- number of terms used -/
def terms (S : ℕ) : ℕ := S.log2 / 6 + 1

/-- arctan of a nonnegative number, `k` halvings -/
def I.atanPos (S : ℕ) (a : I) : ℕ → Option I
  | 0 =>
    let y := a.mul S a
    let n := terms S
    some ((a.mul S (y.atP S 0 n)).widen (((y.pow S n).mul S a).divN (2 * n + 1)))
  | k + 1 =>
    let y := a.mul S a
    match ((⟨S, S⟩ : I).add (((⟨S, S⟩ : I).add y).sqrt S)).inv S with
    | none => none
    | some r => ((a.mul S r).atanPos S k).map (·.mulN 2)

lemma mem_one (S : ℕ) : Mem S 1 ⟨S, S⟩ := by simp [Mem]

lemma mem_atanPos {S : ℕ} (hS : 0 < S) (k : ℕ) {x : ℝ} {a c : I} (x0 : 0 ≤ x)
    (hx : Mem S x a) (h : a.atanPos S k = some c) : Mem S (Real.arctan x) c := by
  induction k generalizing x a c with
  | zero =>
    obtain rfl := Option.some.inj h
    have hy := mem_mul hS hx hx
    rw [← sq] at hy
    refine mem_widen (mem_mul hS hx (mem_atP hS hy _ _))
      (mem_divN (by omega) (mem_mul hS (mem_pow hS hy _) hx)) ?_
    rw [← pow_mul]
    exact arctan_series _ x0
  | succ k ih =>
    unfold I.atanPos at h
    have hy := mem_mul hS hx hx
    rw [← sq] at hy
    dsimp only at h
    split at h
    · cases h
    · rename_i r hr
      have hr := mem_inv hS (mem_add (mem_one S) (mem_sqrt (mem_add (mem_one S) hy))) hr
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [arctan_half]
      exact_mod_cast mem_mulN 2 (ih (by positivity) (mem_mul hS hx hr) hd)

/-- arctan at `n/S` -/
def atanPt (S : ℕ) (n : ℤ) : Option I :=
  if 0 ≤ n then (⟨n, n⟩ : I).atanPos S 4 else ((⟨-n, -n⟩ : I).atanPos S 4).map I.neg
lemma mem_atanPt {S : ℕ} (hS : 0 < S) {n : ℤ} {c : I} (h : atanPt S n = some c) :
    Mem S (Real.arctan ((n : ℝ) / S)) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold atanPt at h
  split_ifs at h with p
  · refine mem_atanPos hS 4 (by positivity) ?_ h
    constructor <;> simp [hS'.ne']
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    have hn : (0 : ℝ) ≤ -n := by
      have : (n : ℝ) < 0 := by exact_mod_cast not_le.1 p
      linarith
    have := mem_atanPos hS 4 (x := (-n : ℝ) / S) (by positivity) ?_ hd
    · have := mem_neg this
      rwa [neg_div, Real.arctan_neg, neg_neg] at this
    · constructor <;> simp [hS'.ne']

/-- enclosure for a monotone function from enclosures at the two ends -/
def ends (f : ℤ → Option I) (a : I) : Option I :=
  match f a.lo, f a.hi with
  | some p, some q => some ⟨p.lo, q.hi⟩
  | _, _ => none
lemma mem_ends {S : ℕ} (hS : 0 < S) {f : ℤ → Option I} {g : ℝ → ℝ} (hg : Monotone g)
    (hf : ∀ n c, f n = some c → Mem S (g ((n : ℝ) / S)) c)
    {x : ℝ} {a c : I} (hx : Mem S x a) (h : ends f a = some c) : Mem S (g x) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold ends at h
  split at h
  · rename_i p q hp hq
    obtain rfl := Option.some.inj h
    have h1 := (hf _ _ hp).1
    have h2 := (hf _ _ hq).2
    constructor
    · refine h1.trans ?_
      gcongr
      exact hg ((div_le_iff₀ hS').2 hx.1)
    · refine le_trans ?_ h2
      gcongr
      exact hg ((le_div_iff₀ hS').2 hx.2)
  · cases h

def I.atan (S : ℕ) (a : I) : Option I := ends (atanPt S) a
lemma mem_atan {S : ℕ} (hS : 0 < S) {x : ℝ} {a c : I} (hx : Mem S x a)
    (h : a.atan S = some c) : Mem S (Real.arctan x) c :=
  mem_ends hS Real.arctan_strictMono.monotone (fun _ _ h => mem_atanPt hS h) hx h

/-! ### π, arccos -/

def I.pi (S : ℕ) : I :=
  ⟨fdiv (314159265358979323846 * S) (10 ^ 20), cdiv (314159265358979323847 * S) (10 ^ 20)⟩
lemma mem_pi (S : ℕ) : Mem S Real.pi (I.pi S) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have h0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  constructor
  · refine (fdiv_le (by norm_num)).trans ?_
    push_cast
    have := mul_le_mul_of_nonneg_right h1.le h0
    refine le_trans (le_of_eq ?_) this
    norm_num; ring
  · refine le_trans ?_ (le_cdiv (by norm_num))
    push_cast
    have := mul_le_mul_of_nonneg_right h2.le h0
    refine this.trans (le_of_eq ?_)
    norm_num; ring

lemma arccos_eq_arctan_half {x : ℝ} (h1 : -1 < x) (h2 : x ≤ 1) :
    Real.arccos x = Real.arctan (Real.sqrt ((1 - x) * (1 + x)⁻¹)) * 2 := by
  set θ := Real.arccos x with hθ
  have c : Real.cos θ = x := Real.cos_arccos h1.le h2
  have t0 : 0 ≤ θ := Real.arccos_nonneg x
  have t1 : θ < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi x) fun h => ?_
    rw [h, Real.cos_pi] at c; linarith
  have cp : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have tn : 0 ≤ Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) cp.le
  have c2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have : Real.sqrt ((1 - x) * (1 + x)⁻¹) = Real.tan (θ / 2) := by
    rw [← Real.sqrt_sq tn]
    congr 1
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq, ← c, c2]
    have := cp.ne'
    have h3 : 1 + (2 * Real.cos (θ / 2) ^ 2 - 1) ≠ 0 := by
      have : 0 < Real.cos (θ / 2) ^ 2 := by positivity
      linarith
    field_simp
    ring
  rw [this, Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- arccos at `n/S` -/
def acosPt (S : ℕ) (n : ℤ) : Option I :=
  if S ≤ n then some ⟨0, 0⟩
  else if n ≤ -S then some (I.pi S)
  else
    match (⟨S + n, S + n⟩ : I).inv S with
    | none => none
    | some r => (((⟨S - n, S - n⟩ : I).mul S r).sqrt S).atanPos S 4 |>.map (·.mulN 2)
lemma mem_acosPt {S : ℕ} (hS : 0 < S) {n : ℤ} {c : I} (h : acosPt S n = some c) :
    Mem S (Real.arccos ((n : ℝ) / S)) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold acosPt at h
  split_ifs at h with p q
  · obtain rfl := Option.some.inj h
    have : (1 : ℝ) ≤ n / S := (one_le_div hS').2 (by exact_mod_cast p)
    rw [Real.arccos_eq_zero.2 this]; simp [Mem]
  · obtain rfl := Option.some.inj h
    have : (n : ℝ) / S ≤ -1 := (div_le_iff₀ hS').2 (by
      have : (n : ℝ) ≤ -S := by exact_mod_cast q
      linarith)
    rw [Real.arccos_eq_pi.2 this]; exact mem_pi S
  · split at h
    · cases h
    · rename_i r hr
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      have p' : (n : ℝ) < S := by exact_mod_cast not_le.1 p
      have q' : -(S : ℝ) < n := by exact_mod_cast not_le.1 q
      rw [arccos_eq_arctan_half (by rw [lt_div_iff₀ hS']; linarith)
        ((div_le_one hS').2 p'.le)]
      have m1 : Mem S (1 + (n : ℝ) / S) ⟨S + n, S + n⟩ := by
        have : (1 + (n : ℝ) / S) * S = S + n := by field_simp
        constructor <;> rw [this] <;> push_cast <;> rfl
      have m2 : Mem S (1 - (n : ℝ) / S) ⟨S - n, S - n⟩ := by
        have : (1 - (n : ℝ) / S) * S = S - n := by field_simp
        constructor <;> rw [this] <;> push_cast <;> rfl
      exact_mod_cast mem_mulN 2 (mem_atanPos hS 4 (Real.sqrt_nonneg _)
        (mem_sqrt (mem_mul hS m2 (mem_inv hS m1 hr))) hd)

def I.acos (S : ℕ) (a : I) : Option I :=
  (ends (fun n => (acosPt S n).map I.neg) a).map I.neg
lemma mem_acos {S : ℕ} (hS : 0 < S) {x : ℝ} {a c : I} (hx : Mem S x a)
    (h : a.acos S = some c) : Mem S (Real.arccos x) c := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  have := mem_ends hS (g := fun x => -Real.arccos x) (Real.antitone_arccos.neg) (fun n c h => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    exact mem_neg (mem_acosPt hS hd)) hx hd
  simpa using mem_neg this

end KeplerHand.Num
