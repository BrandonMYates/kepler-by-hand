module

public import KeplerHand.OuterSquare.Paper

/-! The numbers printed in Chapter 15 and in the columns `a, b, J` of the table in Chapter 9,
Section 7, all rounded down in units of `10⁻⁵`. The final theorem does not depend on this file. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq
open Ch9

/-- `⌊10⁵ q⌋ = m`, written with two inequalities -/
def Rounds (q : ℚ) (m : ℤ) : Prop := (m : ℚ) ≤ q*100000 ∧ q*100000 < m + 1
instance (q : ℚ) (m : ℤ) : Decidable (Rounds q m) := by unfold Rounds; infer_instance
theorem rounds_iff (q : ℚ) (m : ℤ) : Rounds q m ↔ ⌊q*100000⌋ = m := Int.floor_eq_iff.symm

/-- the triple `(a, b, J)` in order `CBA` at `01` -/
theorem CBA_01 : Rounds (Z0 (nums .C .B .A) 0 1) 1060 ∧ Rounds (Zh (nums .C .B .A) 0 1) 390 ∧
    Rounds (JJ (nums .C .B .A) 0 1) (-295) := by decide +kernel
/-- the triple `(a, b, J)` in order `CBA` at `22` -/
theorem CBA_22 : Rounds (Z0 (nums .C .B .A) 2 2) 5909 ∧ Rounds (Zh (nums .C .B .A) 2 2) 1496 ∧
    Rounds (JJ (nums .C .B .A) 2 2) (-2806) := by decide +kernel

/-! ### The columns `a, b, J` of the table in Chapter 9, Section 7 -/
def labs : List Lab := [.A, .B, .C, .D, .E, .X]
/-- all triples of all orders of the face `x y z` -/
def faceTriples (x y z : Lab) : List (ℚ × ℚ × ℚ) :=
  labs.flatMap fun a => labs.flatMap fun b => labs.flatMap fun c =>
    if ({a, b, c} : Multiset Lab) = {x, y, z} then triples a b c else []
/-- `m` is, after rounding down in units of `10⁻⁵`, the least entry of `l`. -/
def IsMin (l : List ℚ) (m : ℤ) : Prop := (∀ q ∈ l, (m : ℚ) ≤ q*100000) ∧ ∃ q ∈ l, Rounds q m
instance (l : List ℚ) (m : ℤ) : Decidable (IsMin l m) := by unfold IsMin; infer_instance
/-- One printed row; the two negative `J`, treated separately, are omitted from the last column. -/
def Row (x y z : Lab) (a b J : ℤ) : Prop :=
  IsMin ((faceTriples x y z).map (·.1)) a ∧ IsMin ((faceTriples x y z).map (·.2.1)) b ∧
    IsMin (((faceTriples x y z).map (·.2.2)).filter (0 ≤ ·)) J
instance (x y z : Lab) (a b J : ℤ) : Decidable (Row x y z a b J) := by unfold Row; infer_instance

theorem row_ACX : Row .A .C .X 2372 6823 9167 := by decide +kernel
theorem row_ABC : Row .A .B .C 954 390 1268 := by decide +kernel
theorem row_ABE : Row .A .B .E 15 1268 94 := by decide +kernel
theorem row_BBC : Row .B .B .C 113 9762 10251 := by decide +kernel
theorem row_BDE : Row .B .D .E 1182 6157 9056 := by decide +kernel
theorem row_BBD : Row .B .B .D 137 416 2214 := by decide +kernel
theorem row_DDE : Row .D .D .E 1005 6515 2375 := by decide +kernel

end OuterSq
end KeplerHand
