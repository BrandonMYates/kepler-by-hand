module

public import KeplerHand.Ch4B.HighEdge

/-! Section 4, "Four units of excess": the tables (F8) and (F9) as printed, in the letters of (F1).
`a A x c C b B i I d D e E` are the labels `0,…,12` of `splitFaces`. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset

namespace L
abbrev a : Fin 13 := 0
abbrev A : Fin 13 := 1
abbrev x : Fin 13 := 2
abbrev c : Fin 13 := 3
abbrev C : Fin 13 := 4
abbrev b : Fin 13 := 5
abbrev B : Fin 13 := 6
abbrev i : Fin 13 := 7
abbrev I : Fin 13 := 8
abbrev d : Fin 13 := 9
abbrev D : Fin 13 := 10
abbrev e : Fin 13 := 11
abbrev E : Fin 13 := 12
end L

/-- (F1) as printed. -/
theorem f1_printed : splitFaces =
    {{L.a, L.c, L.x}, {L.a, L.b, L.c}, {L.a, L.b, L.e}, {L.B, L.a, L.e}, {L.B, L.C, L.a}, {L.C, L.a, L.x},
     {L.A, L.c, L.x}, {L.A, L.C, L.x}, {L.b, L.c, L.i}, {L.b, L.d, L.e}, {L.B, L.D, L.e}, {L.B, L.C, L.I},
     {L.A, L.c, L.i}, {L.b, L.d, L.i}, {L.D, L.d, L.e}, {L.B, L.D, L.I}, {L.A, L.C, L.I}, {L.A, L.E, L.i},
     {L.E, L.d, L.i}, {L.D, L.E, L.d}, {L.D, L.E, L.I}, {L.A, L.E, L.I}} := by decide +kernel

/-- the first symmetry `(aA)(bi)(BI)(eE)` -/
def symA : Fin 13 → Fin 13 := ![L.A, L.a, L.x, L.c, L.C, L.i, L.I, L.b, L.B, L.d, L.D, L.E, L.e]
/-- the second symmetry `(cC)(bB)(iI)(dD)` -/
def symC : Fin 13 → Fin 13 := ![L.a, L.A, L.x, L.C, L.c, L.B, L.b, L.I, L.i, L.D, L.d, L.e, L.E]
theorem symA_faces : splitFaces.image (·.image symA) = splitFaces := by decide +kernel
theorem symC_faces : splitFaces.image (·.image symC) = splitFaces := by decide +kernel

/-- the row of (F8) with edge `u v` and opposites `p q`: ends of degree at most five, opposites of
degree at least five, and `p, q` are the opposites -/
def IsRow (u v p q : Fin 13) : Prop :=
  degF splitFaces u ≤ 5 ∧ degF splitFaces v ≤ 5 ∧ 5 ≤ degF splitFaces p ∧ 5 ≤ degF splitFaces q ∧
    p ≠ q ∧ {u, v, p} ∈ splitFaces ∧ {u, v, q} ∈ splitFaces
instance (u v p q : Fin 13) : Decidable (IsRow u v p q) := by unfold IsRow; infer_instance

/-- `cx`, opposites `a, A`: two sevens. -/
theorem f8_cx : IsRow L.c L.x L.a L.A ∧ degF (flipL splitFaces L.c L.x L.a L.A) L.a = 7 ∧
    degF (flipL splitFaces L.c L.x L.a L.A) L.A = 7 := by decide +kernel
/-- `bc`, opposites `a, i`: `a` of degree seven, not adjacent to `A`. -/
theorem f8_bc : IsRow L.b L.c L.a L.i ∧ degF (flipL splitFaces L.b L.c L.a L.i) L.a = 7 ∧
    6 ≤ degF (flipL splitFaces L.b L.c L.a L.i) L.A ∧
    ¬ adjF (flipL splitFaces L.b L.c L.a L.i) L.a L.A := by decide +kernel
/-- `be`, opposites `a, d`: `a` of degree seven, not adjacent to `A`. -/
theorem f8_be : IsRow L.b L.e L.a L.d ∧ degF (flipL splitFaces L.b L.e L.a L.d) L.a = 7 ∧
    6 ≤ degF (flipL splitFaces L.b L.e L.a L.d) L.A ∧
    ¬ adjF (flipL splitFaces L.b L.e L.a L.d) L.a L.A := by decide +kernel
/-- `bi`, opposites `c, d`: `a, A, d` are independent and high. -/
theorem f8_bi : IsRow L.b L.i L.c L.d ∧
    (∀ v ∈ ({L.a, L.A, L.d} : Finset (Fin 13)), 6 ≤ degF (flipL splitFaces L.b L.i L.c L.d) v) ∧
    ∀ v ∈ ({L.a, L.A, L.d} : Finset (Fin 13)), ∀ w ∈ ({L.a, L.A, L.d} : Finset (Fin 13)),
      ¬ adjF (flipL splitFaces L.b L.i L.c L.d) v w := by decide +kernel
/-- `de`, opposites `b, D`: `a, A, D` are independent and high. -/
theorem f8_de : IsRow L.d L.e L.b L.D ∧
    (∀ v ∈ ({L.a, L.A, L.D} : Finset (Fin 13)), 6 ≤ degF (flipL splitFaces L.d L.e L.b L.D) v) ∧
    ∀ v ∈ ({L.a, L.A, L.D} : Finset (Fin 13)), ∀ w ∈ ({L.a, L.A, L.D} : Finset (Fin 13)),
      ¬ adjF (flipL splitFaces L.d L.e L.b L.D) v w := by decide +kernel

/-- (F9), row `v = 2`: `P Q X Y S₀ … S₅ D M E ↦ i e b d A c a B D E x C I`. -/
def sub2 : Fin 13 → Fin 13 :=
  ![L.i, L.e, L.b, L.d, L.A, L.c, L.a, L.B, L.D, L.E, L.x, L.C, L.I]
/-- (F9), row `v = 3`: `P Q X Y S₀ … S₅ D M E ↦ e E d D a b i A I B c x C`. -/
def sub3 : Fin 13 → Fin 13 :=
  ![L.e, L.E, L.d, L.D, L.a, L.b, L.i, L.A, L.I, L.B, L.c, L.x, L.C]
/-- `bd`, opposites `e, i`: the hexagon with `v = 2`, by the first substitution of (F9). -/
theorem f8_bd : IsRow L.b L.d L.e L.i ∧ Function.Injective sub2 ∧
    hex2Faces.image (·.image sub2) = flipL splitFaces L.b L.d L.e L.i := by decide +kernel
/-- `Dd`, opposites `e, E`: the hexagon with `v = 3`, by the second substitution of (F9). -/
theorem f8_Dd : IsRow L.D L.d L.e L.E ∧ Function.Injective sub3 ∧
    hex3Faces.image (·.image sub3) = flipL splitFaces L.D L.d L.e L.E := by decide +kernel

/-- the edges in the first column of (F8) -/
def f8Edges : Finset (Finset (Fin 13)) :=
  {{L.c, L.x}, {L.b, L.c}, {L.b, L.e}, {L.b, L.i}, {L.d, L.e}, {L.b, L.d}, {L.D, L.d}}

/-- "The two displayed symmetries give the following short list": every edge of (F1) with ends of
degree at most five and opposites of degree at least five goes to a row of (F8). -/
theorem f8_short : ∀ u v : Fin 13, (∃ p q, IsRow u v p q) →
    {u, v} ∈ f8Edges ∨ {symA u, symA v} ∈ f8Edges ∨ {symC u, symC v} ∈ f8Edges ∨
      {symA (symC u), symA (symC v)} ∈ f8Edges := by
  have key : ∀ u v : Fin 13, degF splitFaces u ≤ 5 → degF splitFaces v ≤ 5 → adjF splitFaces u v →
      {u, v} ∈ f8Edges ∨ {symA u, symA v} ∈ f8Edges ∨ {symC u, symC v} ∈ f8Edges ∨
      {symA (symC u), symA (symC v)} ∈ f8Edges := by decide +kernel
  have irr : ∀ v p : Fin 13, ({v, v, p} : Finset (Fin 13)) ∉ splitFaces := by decide +kernel
  rintro u v ⟨p, q, h1, h2, -, -, -, h3, -⟩
  exact key u v h1 h2 ⟨by rintro rfl; exact irr _ _ h3, _, h3, by simp, by simp⟩

/-- "Flip `PQ` to obtain (F1). To recover the original graph flip an edge of (F1) with both ends of
degree at most five and opposites of degree at least five." -/
theorem recover (hE : ExcessTwoIso) {T : SphereTri 13} (hT : T.excess = 4) {P Q X Y : Fin 13}
    (h : T.CanFlip P Q X Y) (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4) :
    h.flip.excess = 2 ∧ h.flip.IsoTo splitFaces ∧ h.flip.deg X ≤ 5 ∧ h.flip.deg Y ≤ 5 ∧
      5 ≤ h.flip.deg P ∧ 5 ≤ h.flip.deg Q ∧ h.flip.flipFaces X Y P Q = T.faces := by
  have h2 : h.flip.excess = 2 := by have := h.excess_flip_high hP hQ hX hY; omega
  have h3 := h.deg_P; have h4 := h.deg_Q; have h5 := h.deg_X; have h6 := h.deg_Y
  exact ⟨h2, hE _ h2, by omega, by omega, by omega, by omega, h.flip_back⟩

end Ch4B
end KeplerHand
