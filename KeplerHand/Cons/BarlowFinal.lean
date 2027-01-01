module

public import KeplerHand.Cons.BarlowPrinted
public import KeplerHand.Cons.ShellTheorem

/-! Theorem 24.2 with Theorem 24.1 (around a point) put in. The input left is Theorem B, `n ≤ 12`
for thirteen points (`ThirteenBound`), which `main_thirteenBound` in Main.lean proves. -/

@[expose] public section

namespace KeplerHand.Cons.Barlow

/-- **Theorem 24.2** from Theorem B. -/
theorem barlow_final (h13 : ThirteenBound) : BarlowTheorem :=
  barlowTheorem (cor1b h13) Shell.shellAround

end KeplerHand.Cons.Barlow
