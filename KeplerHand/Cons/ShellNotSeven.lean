module

public import KeplerHand.Cons.ShellSeven
public import KeplerHand.Cons.ShellCount
public import KeplerHand.Cons.ShellQuad
public import KeplerHand.Cons.ShellAreaPent
public import KeplerHand.Cons.ShellBudget

/-! Theorem 24.1, "Seven long edges": `k = 7` is impossible. -/

@[expose] public section

namespace KeplerHand.Shell

/-- "Hence `k = 6`." -/
theorem not_seven : NotSeven :=
  notSeven consts diag areaSum quadRange quadAdj areaNNS pentDots pentAngles (countQuads consts) (countPent consts)

end KeplerHand.Shell
