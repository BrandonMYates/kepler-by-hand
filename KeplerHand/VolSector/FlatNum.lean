module

public import KeplerHand.VolSector.FlatStatements
public import KeplerHand.Numerics.Interval

@[expose] public section

/- Paper (Ch 23): `k₁_bd`, `k₂_bd` = the printed enclosures of `k₁, k₂` in Section 1; `ccE`, `ttE`, `GE` = `c(i)` and (G0) as expressions. -/

/-! Enclosures of `G₀`, `tt` and the constants at given points, by interval arithmetic
checked in the kernel. -/
namespace KeplerHand.Vol
open KeplerHand.Num

inductive Ex where
  | rat (n : ℤ) (d : ℕ) | pi | sqrt (a : Ex) | atan (a : Ex) | acos (a : Ex)
  | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex) | div (a b : Ex) | max (a b : Ex)

namespace Ex
noncomputable def den : Ex → ℝ
  | rat n d => (n : ℝ) / d
  | pi => Real.pi
  | sqrt a => Real.sqrt a.den
  | atan a => Real.arctan a.den
  | acos a => Real.arccos a.den
  | add a b => a.den + b.den
  | sub a b => a.den - b.den
  | mul a b => a.den * b.den
  | div a b => a.den * (b.den)⁻¹
  | max a b => Max.max a.den b.den

def S : ℕ := 10 ^ 16
def ev : Ex → Option I
  | rat n d => if 0 < d then some (I.rat S n d) else none
  | pi => some (I.pi S)
  | sqrt a => a.ev.map (I.sqrt S)
  | atan a => a.ev.bind (I.atan S)
  | acos a => a.ev.bind (I.acos S)
  | add a b => a.ev.bind fun x => b.ev.map fun y => x.add y
  | sub a b => a.ev.bind fun x => b.ev.map fun y => x.sub y
  | mul a b => a.ev.bind fun x => b.ev.map fun y => x.mul S y
  | div a b => a.ev.bind fun x => b.ev.bind fun y => (y.inv S).map fun z => x.mul S z
  | max a b => a.ev.bind fun x => b.ev.map fun y => x.imax y

theorem S_pos : 0 < S := by unfold S; positivity

theorem ev_mem : ∀ (e : Ex) {i : I}, e.ev = some i → Mem S e.den i
  | rat n d, i, h => by
      unfold ev at h; split_ifs at h with hd
      obtain rfl := Option.some.inj h
      have : 0 < S := S_pos
      exact mem_rat S_pos n hd
  | pi, i, h => by obtain rfl := Option.some.inj h; exact mem_pi S
  | sqrt a, i, h => by
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_sqrt (ev_mem a hx)
  | atan a, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      exact mem_atan S_pos (ev_mem a hx) h
  | acos a, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      exact mem_acos S_pos (ev_mem a hx) h
  | add a b, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_add (ev_mem a hx) (ev_mem b hy)
  | sub a b, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_sub (ev_mem a hx) (ev_mem b hy)
  | mul a b, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_mul S_pos (ev_mem a hx) (ev_mem b hy)
  | div a b, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_mul S_pos (ev_mem a hx) (mem_inv S_pos (ev_mem b hy) hz)
  | max a b, i, h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact mem_max S_pos (ev_mem a hx) (ev_mem b hy)

/-- `0 < e` -/
def chk (e : Ex) : Bool := match e.ev with
  | some i => decide (0 < i.lo)
  | none => false
theorem pos {e : Ex} (h : e.chk = true) : 0 < e.den := by
  unfold chk at h; split at h
  · rename_i i hi
    have h1 : (0 : ℝ) < i.lo := by exact_mod_cast of_decide_eq_true h
    have := (ev_mem e hi).1
    have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
    exact pos_of_mul_pos_left (h1.trans_le this) hS.le
  · cases h

/-! constants -/
def q (n : ℤ) (d : ℕ) : Ex := rat n d
def sig : Ex := sub (mul (q 3 1) (acos (div (q 1 1) (q 3 1)))) pi
def tau : Ex := sub (mul (q 4 1) pi) (mul (q 20 1) sig)
def k1 : Ex := div (mul (mul (q 8 1) (sqrt (q 2 1))) sig) (mul pi tau)
def k2 : Ex := div (mul (mul (q 4 1) (sqrt (q 2 1))) (sub (mul (q 6 1) sig) pi)) (mul (mul (q 3 1) pi) tau)
end Ex
open Ex

theorem k1_den : Ex.k1.den = k₁ := by
  simp [Ex.k1, den, sig, tau, q, k₁, div_eq_mul_inv]
theorem k2_den : Ex.k2.den = k₂ := by
  simp [Ex.k2, den, sig, tau, q, k₂, div_eq_mul_inv]

theorem k₁_bd : 1.28862138 < k₁ ∧ k₁ < 1.28862139 := by
  have a := Ex.pos (e := sub Ex.k1 (q 128862138 100000000)) (by decide +kernel)
  have b := Ex.pos (e := sub (q 128862139 100000000) Ex.k1) (by decide +kernel)
  simp only [den, q, k1_den] at a b
  constructor <;> norm_num at a b ⊢ <;> linarith
theorem k₂_bd : 0.06471751 < k₂ ∧ k₂ < 0.06471752 := by
  have a := Ex.pos (e := sub Ex.k2 (q 6471751 100000000)) (by decide +kernel)
  have b := Ex.pos (e := sub (q 6471752 100000000) Ex.k2) (by decide +kernel)
  simp only [den, q, k2_den] at a b
  constructor <;> norm_num at a b ⊢ <;> linarith

namespace Ex
/-- `k₁, k₂` as enclosed rationals plus their exact form would repeat much work, so `ccE` uses the
exact expressions; one evaluation is cheap. -/
def ccE (i : Ex) : Ex := sub k1 (mul (div k2 (q 13 25)) (max (sub (q 63 25) i) (q 0 1)))
def hhE (x z : Ex) : Ex := sqrt (sub (sub (q 16 1) (mul x x)) (mul z z))
def ttE (x z : Ex) : Ex := mul (q 2 1) (atan (div z (hhE x z)))
def GE (x z : Ex) : Ex :=
  sub (sub (sub (add (div (mul (mul x z) (hhE x z)) (q 12 1)) (mul (mul (q 2 1) pi) k1))
    (mul (ccE x) (ttE x z))) (mul (ccE z) (ttE z x)))
    (mul (mul (q 4 1) (ccE (q 2 1))) (atan (div (mul (q 4 1) (hhE x z)) (mul x z))))
theorem ccE_den (i : Ex) : (ccE i).den = cc i.den := by
  simp only [ccE, den, k1_den, k2_den, q, cc, mm]; norm_num [div_eq_mul_inv]
theorem hhE_den (x z : Ex) : (hhE x z).den = hh x.den z.den := by
  simp only [hhE, den, q, hh]; congr 1; push_cast; ring
theorem ttE_den (x z : Ex) : (ttE x z).den = tt x.den z.den := by
  simp only [ttE, den, hhE_den, q, tt]; norm_num [div_eq_mul_inv]
theorem GE_den (x z : Ex) : (GE x z).den = G₀ x.den z.den := by
  simp only [GE, den, hhE_den, ccE_den, ttE_den, k1_den, q, G₀]; norm_num [div_eq_mul_inv]
end Ex
end KeplerHand.Vol
