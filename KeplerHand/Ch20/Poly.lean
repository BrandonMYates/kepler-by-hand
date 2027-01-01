module

public import KeplerHand.Defs

/-! Chapter 20 (`Fourth.tex`), the arithmetic.  Polynomials in `f` with rational coefficients are
coefficient lists, lowest degree first; `ev` evaluates them.  `stepN` is the recurrence displayed in
the subsection "The angles": it replaces the numerator when a term `P/(D^(h+1/2) S^i p^k)` is
differentiated.  All later facts about particular polynomials are checked by exact rational arithmetic
in the kernel (`decide +kernel`, no compiler). -/

@[expose] public section

namespace KeplerHand.Ch20
open Finset

def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x
def padd : List ℚ → List ℚ → List ℚ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd l m
def psc (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)
def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => padd (psc a m) (0 :: pmul l m)
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: l => padd l (0 :: pder l)
def ppow (l : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => pmul (ppow l n) l

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (a : ℚ) (l) (x : ℝ) : ev (a :: l) x = a + x * ev l x := rfl
@[simp] theorem ev_padd (l m : List ℚ) (x : ℝ) : ev (padd l m) x = ev l x + ev m x := by
  induction l generalizing m with
  | nil => simp [padd]
  | cons a l ih => cases m with
    | nil => simp [padd]
    | cons b m => simp [padd, ih]; ring
@[simp] theorem ev_psc (c : ℚ) (l : List ℚ) (x : ℝ) : ev (psc c l) x = c * ev l x := by
  induction l with
  | nil => simp [psc]
  | cons a l ih => simp only [psc, List.map_cons, ev_cons] at *; rw [ih]; push_cast; ring
@[simp] theorem ev_pmul (l m : List ℚ) (x : ℝ) : ev (pmul l m) x = ev l x * ev m x := by
  induction l with
  | nil => simp [pmul]
  | cons a l ih => simp [pmul, ih]; ring
@[simp] theorem ev_ppow (l : List ℚ) (n : ℕ) (x : ℝ) : ev (ppow l n) x = ev l x ^ n := by
  induction n with
  | zero => simp [ppow]
  | succ n ih => simp [ppow, ih, pow_succ]

theorem hasDerivAt_ev (l : List ℚ) (x : ℝ) : HasDerivAt (ev l) (ev (pder l) x) x := by
  induction l with
  | nil => simpa [pder, ev] using hasDerivAt_const x (0 : ℝ)
  | cons a l ih =>
    have := ((hasDerivAt_id x).mul ih).const_add (a : ℝ)
    refine this.congr_deriv ?_
    simp [pder]

/-- equality of polynomials, allowing trailing zeros -/
def peq (l m : List ℚ) : Bool := (padd l (psc (-1) m)).all (· = 0)
theorem ev_eq_of_peq {l m : List ℚ} (h : peq l m = true) (x : ℝ) : ev l x = ev m x := by
  have key : ∀ l : List ℚ, l.all (· = 0) = true → ev l x = 0 := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.1, ih h.2]
  have := key _ h
  simp only [ev_padd, ev_psc] at this
  push_cast at this
  linarith

/-! ### Bernstein form -/

/-- entry `j` in degree `n`: replace `f^a` by `C(j,a)/C(n,a)` -/
def bcoef (n : ℕ) (l : List ℚ) (j : ℕ) : ℚ :=
  ((List.range l.length).map fun a => (j.choose a : ℚ) / n.choose a * l.getD a 0).sum
def bterm (n : ℕ) (b : ℕ → ℚ) (j : ℕ) : List ℚ :=
  psc (n.choose j * b j) (pmul (ppow [0, 1] j) (ppow [1, -1] (n - j)))
def expd (n : ℕ) (b : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | m + 1 => padd (expd n b m) (bterm n b m)
/-- the polynomial is what its Bernstein entries say -/
def bernOK (n : ℕ) (l : List ℚ) : Bool := peq l (expd n (bcoef n l) (n + 1))

/-- the basis polynomial `C(n,j) f^j (1-f)^(n-j)` -/
noncomputable def bas (n j : ℕ) (f : ℝ) : ℝ := n.choose j * f ^ j * (1 - f) ^ (n - j)
theorem bas_nonneg (n j : ℕ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : 0 ≤ bas n j f := by
  have : 0 ≤ 1 - f := by linarith
  unfold bas; positivity

theorem ev_expd (n : ℕ) (b : ℕ → ℚ) (m : ℕ) (f : ℝ) :
    ev (expd n b m) f = ∑ j ∈ range m, bas n j f * b j := by
  induction m with
  | zero => simp [expd]
  | succ m ih =>
    rw [expd, ev_padd, ih, sum_range_succ]
    congr 1
    simp only [bterm, ev_psc, ev_pmul, ev_ppow, ev_cons, ev_nil, bas]
    push_cast; ring
theorem ev_bern {n : ℕ} {l : List ℚ} (h : bernOK n l = true) (f : ℝ) :
    ev l f = ∑ j ∈ range (n + 1), bas n j f * bcoef n l j := by
  rw [ev_eq_of_peq h, ev_expd]

/-! ### The recurrence -/

/-- the dots at a node: `t = 11/27 - l f`, `X`, `Y` -/
structure Nd where
  l : ℚ
  X : ℚ
  Y : ℚ
namespace Nd
variable (N : Nd)
def tL : List ℚ := [11 / 27, -N.l]
def SL : List ℚ := [38 / 27, -N.l]
def pL : List ℚ := [16 / 27, N.l]
/-- `D = 1 + 2tXY - t² - X² - Y²` -/
def DL : List ℚ :=
  padd [1 - N.X ^ 2 - N.Y ^ 2] (padd (psc (2 * N.X * N.Y) N.tL) (psc (-1) (pmul N.tL N.tL)))
/-- `T = S^[i>0] p^[k>0]` -/
def Tf (i k : ℕ) : List ℚ := pmul (if i = 0 then [1] else N.SL) (if k = 0 then [1] else N.pL)
/-- `iT/S - kT/p` -/
def Lf (i k : ℕ) : List ℚ :=
  padd (if i = 0 then [] else psc i (if k = 0 then [1] else N.pL))
    (if k = 0 then [] else psc (-k) (if i = 0 then [1] else N.SL))
/-- `D T P' + {l D (iT/S - kT/p) - (h+1/2) D' T} P` -/
def stepN (h i k : ℕ) (P : List ℚ) : List ℚ :=
  padd (pmul (pmul N.DL (N.Tf i k)) (pder P))
    (pmul (padd (psc N.l (pmul N.DL (N.Lf i k))) (psc (-(h + 1 / 2)) (pmul (pder N.DL) (N.Tf i k)))) P)
end Nd
def ex (i : ℕ) : ℕ := if i = 0 then 0 else i + 1

/-- `P / (D^(h+1/2) S^i p^k)` -/
noncomputable def R (N : Nd) (h i k : ℕ) (P : List ℚ) (f : ℝ) : ℝ :=
  ev P f / (ev N.DL f ^ h * √(ev N.DL f) * ev N.SL f ^ i * ev N.pL f ^ k)

/-! Derivatives in logarithmic form: `G' = G γ`. -/
theorem pow_logd {F : ℝ → ℝ} {γ x : ℝ} (h : HasDerivAt F (F x * γ) x) (n : ℕ) :
    HasDerivAt (fun y => F y ^ n) (F x ^ n * (n * γ)) x := by
  refine (h.pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; push_cast; ring
theorem mul_logd {F G : ℝ → ℝ} {γ δ x : ℝ} (h : HasDerivAt F (F x * γ) x)
    (k : HasDerivAt G (G x * δ) x) :
    HasDerivAt (fun y => F y * G y) (F x * G x * (γ + δ)) x :=
  (h.mul k).congr_deriv (by ring)
theorem sqrt_logd {F : ℝ → ℝ} {F' x : ℝ} (h : HasDerivAt F F' x) (h0 : 0 < F x) :
    HasDerivAt (fun y => √(F y)) (√(F x) * (F' / (2 * F x))) x := by
  refine (h.sqrt h0.ne').congr_deriv ?_
  have hr := Real.sqrt_pos.2 h0
  have hr2 := Real.sq_sqrt h0.le
  field_simp
  rw [hr2]
theorem div_logd {P G : ℝ → ℝ} {P' γ x : ℝ} (h : HasDerivAt P P' x)
    (k : HasDerivAt G (G x * γ) x) (h0 : G x ≠ 0) :
    HasDerivAt (fun y => P y / G y) ((P' - P x * γ) / G x) x :=
  (h.div k h0).congr_deriv (by field_simp)

theorem R_deriv (N : Nd) (h i k : ℕ) (P : List ℚ) {f : ℝ} (hD : 0 < ev N.DL f)
    (hS : 0 < ev N.SL f) (hp : 0 < ev N.pL f) :
    HasDerivAt (R N h i k P) (R N (h + 1) (ex i) (ex k) (N.stepN h i k P) f) f := by
  have dD := hasDerivAt_ev N.DL f
  have dS : HasDerivAt (ev N.SL) (ev N.SL f * (-N.l / ev N.SL f)) f := by
    rw [mul_div_cancel₀ _ hS.ne']
    simpa [Nd.SL, pder, padd] using hasDerivAt_ev N.SL f
  have dp : HasDerivAt (ev N.pL) (ev N.pL f * (N.l / ev N.pL f)) f := by
    rw [mul_div_cancel₀ _ hp.ne']
    simpa [Nd.pL, pder, padd] using hasDerivAt_ev N.pL f
  have dD' : HasDerivAt (ev N.DL) (ev N.DL f * (ev (pder N.DL) f / ev N.DL f)) f := by
    rw [mul_div_cancel₀ _ hD.ne']; exact dD
  have hr := Real.sqrt_pos.2 hD
  have hG := mul_logd (mul_logd (mul_logd (pow_logd dD' h) (sqrt_logd dD hD)) (pow_logd dS i))
    (pow_logd dp k)
  refine (div_logd (hasDerivAt_ev P f) hG (by positivity)).congr_deriv ?_
  unfold R
  have eT : ev N.DL f ^ (h + 1) * √(ev N.DL f) * ev N.SL f ^ ex i * ev N.pL f ^ ex k =
      (ev N.DL f ^ h * √(ev N.DL f) * ev N.SL f ^ i * ev N.pL f ^ k) *
        (ev N.DL f * ev (N.Tf i k) f) := by
    unfold Nd.Tf ex
    split_ifs <;> simp_all <;> ring
  have hT : 0 < ev (N.Tf i k) f := by
    unfold Nd.Tf
    split_ifs <;> simp [hS, hp]
  have eN : ev (N.stepN h i k P) f = (ev (pder P) f - ev P f *
      (h * (ev (pder N.DL) f / ev N.DL f) + ev (pder N.DL) f / (2 * ev N.DL f)
        + i * (-N.l / ev N.SL f) + k * (N.l / ev N.pL f))) * (ev N.DL f * ev (N.Tf i k) f) := by
    unfold Nd.stepN
    have eL : ev (N.Lf i k) f = (i / ev N.SL f - k / ev N.pL f) * ev (N.Tf i k) f := by
      unfold Nd.Lf Nd.Tf
      split_ifs <;> simp_all <;> field_simp
      ring
    simp only [ev_padd, ev_pmul, ev_psc, eL]
    push_cast
    field_simp
    ring
  rw [eT, eN]
  have hG0 : (ev N.DL f ^ h * √(ev N.DL f) * ev N.SL f ^ i * ev N.pL f ^ k) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ (by positivity)]

end KeplerHand.Ch20
