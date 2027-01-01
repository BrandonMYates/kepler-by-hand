module

public import KeplerHand.Ch20.Poly

/-! Chapter 20, subsection "The angles": the polynomial vectors `(U, V, Z)` of the five entries and
the printed table, verified exactly. -/

@[expose] public section

namespace KeplerHand.Ch20

def nO : Nd := ⟨3 / 5, 1 / 2, 1 / 2⟩
def nA : Nd := ⟨3 / 5 * (87 / 100), 63 / 100, 1 / 2⟩
def nB : Nd := ⟨3 / 5 * (74 / 100), 63 / 100, 63 / 100⟩

namespace Nd
variable (N : Nd)
/-- three and four applications of the recurrence, starting from `P/(√D S^i p^k)` -/
def st3 (i k : ℕ) (P : List ℚ) : List ℚ :=
  N.stepN 2 (ex (ex i)) (ex (ex k)) (N.stepN 1 (ex i) (ex k) (N.stepN 0 i k P))
def st4 (i k : ℕ) (P : List ℚ) : List ℚ :=
  N.stepN 3 (ex (ex (ex i))) (ex (ex (ex k))) (N.st3 i k P)
/-- `-α₁'''' D^(7/2)` -/
def u4 : List ℚ := psc (-1) (N.st3 0 0 [N.l])
/-- `-α₂'''' D^(7/2) S^4 p^4`, `-α₃'''' D^(7/2) S^4 p^4` -/
def v4 : List ℚ := N.st3 1 1 (psc N.l (padd [N.Y] (psc (-N.X) N.tL)))
def z4 : List ℚ := N.st3 1 1 (psc N.l (padd [N.X] (psc (-N.Y) N.tL)))
/-- `-α₂'''' D^(7/2) S^4` when `X = Y`, with `p` cancelled first -/
def e4 : List ℚ := N.st3 1 0 [N.l * N.X]
end Nd

/-- `H = (2c - .6f)/3` and `(HZ)'''' D^(9/2)` -/
def HL : List ℚ := [32 / 81, -(1 / 5)]
def h4 : List ℚ := nO.st4 0 0 HL
/-- numerator of `u + v (4p/3) - J/S` over `S`, and its fourth derivative times `D^(9/2) S^5` -/
def BL (u v : ℚ) : List ℚ :=
  padd (pmul (padd [u] (psc (v * (4 / 3)) nO.pL)) nO.SL) [-(19 / 27)]
def b4 (u v : ℚ) : List ℚ := nO.st4 1 0 (BL u v)

/-- a row vector of polynomials in degree `n` -/
structure Tab where
  n : ℕ
  U : List ℚ
  V : List ℚ
  Z : List ℚ
def tO : Tab := ⟨7, pmul nO.u4 (ppow nO.SL 4), nO.e4, nO.e4⟩
def tA : Tab := ⟨11, pmul (pmul nA.u4 (ppow nA.SL 4)) (ppow nA.pL 4), nA.v4, nA.z4⟩
def tB : Tab := ⟨7, pmul nB.u4 (ppow nB.SL 4), nB.e4, nB.e4⟩
def tM (β u v u' v' : ℚ) : Tab :=
  ⟨10, padd (pmul (pmul tO.U nO.DL) nO.SL) (psc (-β) (pmul h4 (ppow nO.SL 5))),
    padd (pmul (pmul nO.e4 nO.DL) nO.SL) (psc β (b4 u v)),
    padd (pmul (pmul nO.e4 nO.DL) nO.SL) (psc β (b4 u' v'))⟩
def tOA : Tab := tM (65 / 1000) (3 / 2) 0 (-(1 / 2)) 1
def tOB : Tab := tM (13 / 100) (1 / 2) (1 / 2) (1 / 2) (1 / 2)

namespace Tab
variable (T : Tab)
def Uj (j : ℕ) : ℚ := bcoef T.n T.U j
def Vj (j : ℕ) : ℚ := bcoef T.n T.V j
def Zj (j : ℕ) : ℚ := bcoef T.n T.Z j
def ok : Bool := bernOK T.n T.U && bernOK T.n T.V && bernOK T.n T.Z
/-- `m_j = min (V_j, Z_j)` and the two printed quantities -/
def m (j : ℕ) : ℚ := min (T.Vj j) (T.Zj j)
def m' (j : ℕ) : ℚ := T.m j + 4 / 5 * T.Uj j
def minFrom (g : ℕ → ℚ) (j₀ : ℕ) : ℚ :=
  ((List.range (T.n + 1 - j₀)).map fun i => g (j₀ + i)).foldl min (g j₀)
/-- the column of the printed table, in millionths, rounded down -/
def col (j₀ : ℕ) : ℤ × ℤ := (⌊T.minFrom T.m j₀ * 10 ^ 6⌋, ⌊T.minFrom T.m' j₀ * 10 ^ 6⌋)
/-- the two inequalities a row from the table provides -/
def good (j₀ : ℕ) : Prop := ∀ j < T.n + 1, j₀ ≤ j → 0 < T.m j ∧ 0 < T.m' j
instance (j₀) : Decidable (T.good j₀) := by unfold good; infer_instance
end Tab
theorem ok_O : tO.ok = true := by decide +kernel
theorem ok_A : tA.ok = true := by decide +kernel
theorem ok_B : tB.ok = true := by decide +kernel
theorem ok_OA : tOA.ok = true := by decide +kernel
theorem ok_OB : tOB.ok = true := by decide +kernel

/-- The printed table: `min m_j` and `min (m_j + .8 U_j)`, omitting `j = 0, 1` at `A, OA` only. -/
theorem table : tO.col 0 = (14095, 54686) ∧ tA.col 2 = (1236, 2657) ∧ tB.col 0 = (23681, 2229) ∧
    tOA.col 2 = (49797, 11631) ∧ tOB.col 0 = (37779, 8814) := by decide +kernel

theorem good_O : tO.good 0 := by decide +kernel
theorem good_A : tA.good 2 := by decide +kernel
theorem good_B : tB.good 0 := by decide +kernel
theorem good_OA : tOA.good 2 := by decide +kernel
theorem good_OB : tOB.good 0 := by decide +kernel

/-- the omitted rows; `B2 = B_*(0)²` -/
def Tab.omitted (T : Tab) (B2 : ℚ) : Prop := ∀ j < 2,
  0 ≤ T.Uj j + 95 / 100 * T.Zj j ∧ 0 ≤ T.Vj j + T.Zj j ∧ T.Zj j ≤ 0 ∧
    T.Zj j ^ 2 ≤ (if j = 0 then 1 / 2 else 271 / 1000) ^ 2 * B2
instance (T : Tab) (B2) : Decidable (T.omitted B2) := by unfold Tab.omitted; infer_instance
theorem omitted_A :
    tA.omitted (nA.DL.getD 0 0 ^ 7 * (nA.SL.getD 0 0 ^ 4) ^ 2 * (nA.pL.getD 0 0 ^ 4) ^ 2) := by
  decide +kernel
theorem omitted_OA : tOA.omitted (nO.DL.getD 0 0 ^ 9 * (nO.SL.getD 0 0 ^ 5) ^ 2) := by
  decide +kernel

/-- the fourth derivative of `HZ` at `O`: five coefficients in degree four, all at least `.041` -/
theorem h4_ok : bernOK 4 h4 = true ∧ ∀ j < 5, 41 / 1000 ≤ bcoef 4 h4 j := by decide +kernel

end KeplerHand.Ch20
