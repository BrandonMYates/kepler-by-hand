module

public import KeplerHand.Cons.Truncated
public import KeplerHand.Cons.Cor1
public import KeplerHand.Cons.BarlowPrinted
public import KeplerHand.Cons.TouchExposed
public import KeplerHand.Cons.CompactFacts
public import KeplerHand.Cons.RecurrentMain
public import KeplerHand.Cons.ShellTheorem

/-! The introduction and Section 24 put together: every statement of `Contracts/Cons.lean` from the
bounds for the number of neighbors and formula (V). -/

@[expose] public section

namespace KeplerHand
namespace Cons

/-- everything stated in the introduction and in Section 24 -/
structure AllStatements : Prop where
  theoremA1 : TheoremA1
  theoremA2 : TheoremA2
  theoremB : TheoremB
  corollaryC : CorollaryC
  corollaryD : CorollaryD
  corollaryE : CorollaryE
  corollaryF : CorollaryF
  cor24_1a : Cor1a
  cor24_1b : Cor1b
  cor24_2 : Cor2
  lemma24_1 : ExposedArea
  cellArea : CellArea
  theorem24_1 : ShellTheorem
  theorem24_2 : BarlowTheorem
  barlowFacts : BarlowFacts
  movingLe : MovingLe
  lemma24_2 : Compact1 ∧ Compact2 ∧ Compact3
  barlowCount : BarlowCount
  barlowDensity : BarlowDensity
  deficitSum : DeficitSum
  theorem24_3 : EqualityTheorem
  cor24_3 : RecurrentTheorem

theorem allStatements (h15 : HarmonicBound) (h14 : FourteenBound) (h13 : ThirteenBound)
    (hV : VolumeDeficit) : AllStatements :=
  have hS := Shell.shellTheorem
  have hN := neighborBound h15 h14 h13
  have hA1 := theoremA1 hN hV
  have hA := theoremA2 hN hV
  have hB := theoremB h15 h14 h13
  have hT := Barlow.barlow_of_shell h13 hS
  { theoremA1 := hA1
    theoremA2 := hA
    theoremB := hB
    corollaryC := corollaryC hA1
    corollaryD := corollaryD hA1
    corollaryE := corollaryE (corollaryE1_of_main h13 (finiteUnion_of hN hV))
    corollaryF := corollaryF hA hB hT
    cor24_1a := cor1a h13
    cor24_1b := cor1b h13
    cor24_2 := cor2 hA1
    lemma24_1 := exposedArea
    cellArea := cellArea
    theorem24_1 := hS
    theorem24_2 := hT
    barlowFacts := barlowFacts
    movingLe := movingLe hA1
    lemma24_2 := ⟨compact1, compact2 hB hT, compact3_of hB hT⟩
    barlowCount := barlowCount
    barlowDensity := barlowDensity
    deficitSum := Equal.deficitSum hA
    theorem24_3 := equalityTheorem hA hB hT
    cor24_3 := corollary_recurrent hA hB hT }

end Cons
end KeplerHand
