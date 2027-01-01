module

public import KeplerHand.Numerics.Interval

/-! Verified enclosures of cosine and sine. -/

@[expose] public section

namespace KeplerHand.Num

/-- Horner form of the Taylor polynomial of cosine, `y = x²` -/
noncomputable def cosP (y : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => 1 - y * cosP y (k + 1) n / (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ)

lemma cosP_eq (y : ℝ) (n k : ℕ) :
    cosP y k n = ∑ j ∈ Finset.range n, (-y) ^ j * (2 * k).factorial / (2 * (k + j)).factorial := by
  induction n generalizing k with
  | zero => simp [cosP]
  | succ n ih =>
    rw [cosP, ih, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_div]
    have h0 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    simp only [pow_zero, add_zero, one_mul, div_self h0]
    rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by ring, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    have h1 : ((2 * (k + (j + 1))).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma cos_series {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosP (x ^ 2) 0 n| ≤ 2 * (x ^ 2) ^ n / (2 * n).factorial := by
  have h := Complex.exp_bound (x := x * Complex.I) (by simpa using hx) (n := 2 * n) (by omega)
  have e : ∀ n : ℕ, (∑ m ∈ Finset.range (2 * n), (x * Complex.I) ^ m / (m.factorial : ℂ)).re
      = ∑ j ∈ Finset.range n, (-x ^ 2) ^ j / (2 * j).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Complex.add_re, Complex.add_re, ih]
      have e1 : (x * Complex.I) ^ (2 * n) = (((-x ^ 2) ^ n : ℝ) : ℂ) := by
        rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring
      have e2 : ((x * Complex.I) ^ (2 * n) / ((2 * n).factorial : ℂ)).re =
          (-x ^ 2) ^ n / (2 * n).factorial := by
        rw [e1, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      have e3 : ((x * Complex.I) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)).re = 0 := by
        rw [pow_succ, e1]
        have : (((-x ^ 2) ^ n : ℝ) : ℂ) * (x * Complex.I) / ((2 * n + 1).factorial : ℂ) =
            (((-x ^ 2) ^ n * x / (2 * n + 1).factorial : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.re_ofReal_mul]; simp
      rw [e2, e3, add_zero]
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, e] at h2
  have e4 : cosP (x ^ 2) 0 n = ∑ j ∈ Finset.range n, (-x ^ 2) ^ j / (2 * j).factorial := by
    rw [cosP_eq]; simp
  rw [e4]
  refine h2.trans ?_
  have hnn : ‖(x : ℂ) * Complex.I‖ ^ (2 * n) = (x ^ 2) ^ n := by
    simp [pow_mul]
  rw [hnn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (((2 * n).succ : ℕ) : ℝ) * (((2 * n).factorial : ℝ) * ((2 * n : ℕ) : ℝ))⁻¹ ≤
      2 / (2 * n).factorial := by
    have hf : (0 : ℝ) < (2 * n).factorial := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hf]
    push_cast
    nlinarith
  calc _ ≤ (x ^ 2) ^ n * (2 / (2 * n).factorial) := by gcongr
    _ = _ := by ring

def I.cosP (S : ℕ) (y : I) : ℕ → ℕ → I
  | _, 0 => ⟨0, 0⟩
  | k, n + 1 => (⟨S, S⟩ : I).sub ((y.mul S (I.cosP S y (k + 1) n)).divN ((2 * k + 1) * (2 * k + 2)))

lemma mem_cosP {S : ℕ} (hS : 0 < S) {y : ℝ} {a : I} (hy : Mem S y a) (n k : ℕ) :
    Mem S (Num.cosP y k n) (a.cosP S k n) := by
  induction n generalizing k with
  | zero => simp [Num.cosP, I.cosP, Mem]
  | succ n ih => exact mem_sub (mem_one S) (mem_divN (by positivity) (mem_mul hS hy (ih _)))

/-- cosine through `k` halvings -/
def I.cosH (S : ℕ) (a : I) : ℕ → Option I
  | 0 =>
    if a.iabs.hi ≤ S then
      let y := a.iabs.mul S a.iabs
      let n := S.log2 / 8 + 2
      some ((y.cosP S 0 n).widen (((y.pow S n).mulN 2).divN (2 * n).factorial))
    else none
  | k + 1 =>
    ((a.divN 2).cosH S k).map fun c => ((c.iabs.mul S c.iabs).mulN 2).sub ⟨S, S⟩

lemma mem_cosH {S : ℕ} (hS : 0 < S) (k : ℕ) {x : ℝ} {a c : I}
    (hx : Mem S x a) (h : a.cosH S k = some c) : Mem S (Real.cos x) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  induction k generalizing x a c with
  | zero =>
    unfold I.cosH at h
    split_ifs at h with p
    obtain rfl := Option.some.inj h
    have ha := mem_abs hS hx
    have hy := mem_mul hS ha ha
    rw [← sq, sq_abs] at hy
    have h1 : |x| ≤ 1 := by
      have := ha.2.trans (by exact_mod_cast p : (a.iabs.hi : ℝ) ≤ S)
      exact le_of_mul_le_mul_right (by simpa using this) hS'
    refine mem_widen (mem_cosP hS hy _ _)
      (mem_divN (by positivity) (mem_mulN 2 (mem_pow hS hy _))) ?_
    have := cos_series (n := S.log2 / 8 + 2) (by omega) h1
    rw [mul_comm (2 : ℝ)] at this
    exact_mod_cast this
  | succ k ih =>
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    have hc := mem_abs hS (ih (mem_divN (n := 2) (by norm_num) hx) hd)
    have := mem_sub (mem_mulN 2 (mem_mul hS hc hc)) (mem_one S)
    rw [← sq, sq_abs] at this
    have e : Real.cos x = Real.cos (x / (2 : ℕ)) ^ 2 * (2 : ℕ) - 1 := by
      conv_lhs => rw [show x = 2 * (x / (2 : ℕ)) by push_cast; ring, Real.cos_two_mul]
      push_cast; ring
    rw [e]; exact this

/-- cosine: value at the midpoint, widened by the radius, clipped to `[-1,1]` -/
def I.cos (S : ℕ) (a : I) : Option I :=
  let m := (a.lo + a.hi) / 2
  ((⟨m, m⟩ : I).cosH S 6).map fun c =>
    let r := a.hi - a.lo + 1
    ⟨max (-S) (c.lo - r), min S (c.hi + r)⟩

lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have := Real.lipschitzWith_cos.dist_le_mul x y
  simpa [Real.dist_eq] using this

lemma mem_cos {S : ℕ} (hS : 0 < S) {x : ℝ} {a c : I} (hx : Mem S x a)
    (h : a.cos S = some c) : Mem S (Real.cos x) c := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  set m : ℤ := (a.lo + a.hi) / 2 with hm
  have hd := mem_cosH hS 6 (x := (m : ℝ) / S) (by constructor <;> simp [hS'.ne']) hd
  have le : a.lo ≤ a.hi := by exact_mod_cast hx.1.trans hx.2
  have m1 : a.lo ≤ m := by omega
  have m2 : m ≤ a.hi := by omega
  have m1' : (a.lo : ℝ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℝ) ≤ a.hi := by exact_mod_cast m2
  have key : |x * S - m| ≤ a.hi - a.lo + 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have k2 := abs_cos_sub_le x (m / S)
  have k3 : |Real.cos x - Real.cos (m / S)| * S ≤ |x * S - m| := by
    calc _ ≤ |x - m / S| * S := by gcongr
      _ = |(x - m / S) * S| := by rw [abs_mul, Nat.abs_cast]
      _ = _ := by congr 1; field_simp
  have k4 := k3.trans key
  have k5 : |(Real.cos x - Real.cos (m / S)) * S| ≤ a.hi - a.lo + 1 := by
    rw [abs_mul, Nat.abs_cast]; exact k4
  rw [abs_le] at k5
  clear k4
  have k4 := k5
  have b1 := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos x) hS'.le
  have b2 := mul_le_mul_of_nonneg_right (Real.cos_le_one x) hS'.le
  constructor <;> push_cast
  · exact max_le (by linarith) (by linarith [hd.1, k4.1])
  · exact le_min (by linarith) (by linarith [hd.2, k4.2])

def I.sin (S : ℕ) (a : I) : Option I := (((I.pi S).divN 2).sub a).cos S
lemma mem_sin {S : ℕ} (hS : 0 < S) {x : ℝ} {a c : I} (hx : Mem S x a)
    (h : a.sin S = some c) : Mem S (Real.sin x) c := by
  rw [← Real.cos_pi_div_two_sub]
  exact mem_cos hS (mem_sub (by exact_mod_cast mem_divN (n := 2) (by norm_num) (mem_pi S)) hx) h

end KeplerHand.Num
