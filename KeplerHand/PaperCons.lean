module

public import KeplerHand.Cons.IntroMain
public import KeplerHand.Cons.CorollaryFPrinted

/-! The numbered statements of the introduction (Theorems A, B, Corollaries C to F) and of Section 24, under
their printed numbers, with no hypotheses. The statements are the `Prop`s of `Contracts/Cons.lean`, written
there as printed, and `CorollaryFPrinted` of `Cons/CorollaryFPrinted.lean`. -/

@[expose] public section

namespace KeplerHand.Paper
open Cons

/-- **Theorem A**: (1), and (2) with the bounds on `k₂`. -/
theorem theorem_A : TheoremA1 ∧ TheoremA2 := ⟨allStatements_main.theoremA1, allStatements_main.theoremA2⟩
/-- **Theorem B**, with the case of equality. -/
theorem theorem_B : TheoremB := allStatements_main.theoremB
/-- **Corollary C.** -/
theorem corollary_C : CorollaryC := allStatements_main.corollaryC
/-- **Corollary D.** -/
theorem corollary_D : CorollaryD := allStatements_main.corollaryD
/-- **Corollary E.** -/
theorem corollary_E : CorollaryE := allStatements_main.corollaryE
/-- **Corollary F**, as printed: near-maximal packings with `δ` and `R₀`, and periodic packings. -/
theorem corollary_F : CorollaryFPrinted := corollaryF_printed
/-- Corollary F for sequences of packings whose density tends to `π/√18`. -/
theorem corollary_F_sequences : CorollaryF := allStatements_main.corollaryF
/-- **Corollary 24.1**, (a) and (b). -/
theorem corollary_24_1 : Cor1a ∧ Cor1b := ⟨allStatements_main.cor24_1a, allStatements_main.cor24_1b⟩
/-- **Corollary 24.2.** -/
theorem corollary_24_2 : Cor2 := allStatements_main.cor24_2
/-- **Lemma 24.1.** -/
theorem lemma_24_1 : ExposedArea := allStatements_main.lemma24_1
/-- **Theorem 24.1.** -/
theorem theorem_24_1 : ShellTheorem := allStatements_main.theorem24_1
/-- **Theorem 24.2.** -/
theorem theorem_24_2 : BarlowTheorem := allStatements_main.theorem24_2
/-- **Lemma 24.2**, its three sentences. -/
theorem lemma_24_2 : Compact1 ∧ Compact2 ∧ Compact3 := allStatements_main.lemma24_2
/-- **Theorem 24.3.** -/
theorem theorem_24_3 : EqualityTheorem := allStatements_main.theorem24_3
/-- **Corollary 24.3.** -/
theorem corollary_24_3 : RecurrentTheorem := allStatements_main.cor24_3

end KeplerHand.Paper
