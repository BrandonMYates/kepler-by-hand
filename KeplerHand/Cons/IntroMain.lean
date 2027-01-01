module

public import KeplerHand.Main
public import KeplerHand.Cons.Assembly

/-! Every statement of the introduction and of Section 24, with no hypotheses left. -/

@[expose] public section

namespace KeplerHand
namespace Cons

theorem allStatements_main : AllStatements :=
  allStatements main_harmonicBound main_fourteenBound main_thirteenBound main_volume

end Cons
end KeplerHand
