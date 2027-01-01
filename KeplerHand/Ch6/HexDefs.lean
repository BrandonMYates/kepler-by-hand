module

public import KeplerHand.Ch6.Sum

/-! Chapter 6, Section 2: the labels of the two markings of each hexagon. -/

@[expose] public section

open Finset
namespace KeplerHand.Ch6
open Ch2 (Lab ct)
open Ch2.Lab

/-- labels for the marked face `x y z` and the isolated vertex `o` -/
def mk (x y z o : Fin 13) (i : Fin 13) : Lab :=
  if i = o then F else if i = x ∨ i = y ∨ i = z then H else L

/-- `P S₀ S₅` marked, `S_v` isolated -/
abbrev l2a := mk 0 4 9 6
/-- `Q S₂ S₃` marked, `S₀` isolated -/
abbrev l2b := mk 1 6 7 4
abbrev l3a := mk 0 4 9 7
abbrev l3b := mk 1 6 7 4

end KeplerHand.Ch6
