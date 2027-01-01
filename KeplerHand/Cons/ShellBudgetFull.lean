module

public import KeplerHand.Cons.ShellBudget
public import KeplerHand.Cons.ShellCover

/-! Theorem 24.1, "The area budget", without hypotheses. -/

@[expose] public section

namespace KeplerHand.Shell

theorem shellBudget : Budget := budget shellFour diag
/-- the displayed inequality of the budget -/
theorem shellBudget_ineq {v : Fin 12 → V3} {T : SphereTri 12} (hv : IsShell v) (hT : IsShellTri v T) :
    2 * 0.1025 * ((longEdges v T).card : ℝ) + 0.054 * ((N v T 2 : ℝ) + 2 * N v T 3)
      ≤ 4 * Real.pi - 20 * sig ∧ 4 * Real.pi - 20 * sig < 1.541 :=
  ⟨budget_ineq diag hv hT, by linarith [consts.2.2.2.2.2.2.2]⟩

end KeplerHand.Shell
