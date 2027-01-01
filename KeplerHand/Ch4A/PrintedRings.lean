module

public import KeplerHand.Ch4A.HighEdgeText

/-! Chapter 4 (`High13.tex`): the two ring tables with all printed entries. The proofs in
`HighEdgeText.lean` and `Failure.lean` use the parts of them that the argument needs.
Labels: `0` is `A`, `1,…,6` are `0,…,5`, and `7,…,12` are `u,…,z`. -/

@[expose] public section

open Finset
namespace KeplerHand
open SphereTri Ch4A Ch4B
namespace Ch4A

/-- the low vertices of a drawing -/
def lowsF (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := univ.filter fun v => degF L v ≤ 4
/-- the ordinary opposites of `l` across ordinary edges -/
def oppF (L : Finset (Finset (Fin 13))) (l : Fin 13) : Finset (Fin 13) :=
  univ.filter fun v => v ≠ l ∧ degF L v = 5 ∧ ∃ a, degF L a = 5 ∧ ∃ b, degF L b = 5 ∧
    {l, a, b} ∈ L ∧ {v, a, b} ∈ L

/-- "low vertices" and "ordinary opposites across ordinary edges": `F` has `1, z` and `w, 4`. -/
theorem lows_fan : lowsF ringFanFaces = {2, 12} ∧ oppF ringFanFaces 2 = {9} ∧
    oppF ringFanFaces 12 = {5} := by decide +kernel
/-- `O₁` has `1, y` and `w, ∅`. -/
theorem lows_ears1 : lowsF ringEars1Faces = {2, 11} ∧ oppF ringEars1Faces 2 = {9} ∧
    oppF ringEars1Faces 11 = ∅ := by decide +kernel
/-- `O₂` has `2, z` and `v, 4`. -/
theorem lows_ears2 : lowsF ringEars2Faces = {3, 12} ∧ oppF ringEars2Faces 3 = {8} ∧
    oppF ringEars2Faces 12 = {5} := by decide +kernel

/-- One row of the table of inverse flips: `X Y` is an edge with opposites `P, Q`, and `S` has no
defect and `Z > 4Y₆ + 5Y₅` after the flip to `P Q`. -/
def Row (L : Finset (Finset (Fin 13))) (x y p q : Fin 13) (S : Finset (Fin 13)) : Prop :=
  {x, y, p} ∈ L ∧ {x, y, q} ∈ L ∧ p ≠ q ∧ GoodL (flipL L x y p q) S
set_option synthInstance.maxHeartbeats 400000 in
instance (L : Finset (Finset (Fin 13))) (x y p q S) : Decidable (Row L x y p q S) := by
  unfold Row; infer_instance

/-- `F`: `1v, 02, A0235uv`; `2w, 3v, A05uv`; `3w, 2x, A045uvxy`; `3x, 4w, A05uvw`. -/
theorem rows_fan : Row ringFanFaces 2 8 1 3 {0, 1, 3, 4, 6, 7, 8} ∧
    Row ringFanFaces 3 9 4 8 {0, 1, 6, 7, 8} ∧
    Row ringFanFaces 4 9 3 10 {0, 1, 5, 6, 7, 8, 10, 11} ∧
    Row ringFanFaces 4 10 5 9 {0, 1, 6, 7, 8, 9} := by decide +kernel
/-- `O₁`: `5y, 4z, A0345uxz`. -/
theorem row_ears1 : Row ringEars1Faces 6 11 5 12 {0, 1, 4, 5, 6, 7, 10, 12} := by decide +kernel
/-- `O₂`: `2w, 13, A01x`. -/
theorem row_ears2 : Row ringEars2Faces 3 9 2 4 {0, 1, 2, 10} := by decide +kernel

end Ch4A
end KeplerHand
