module

public import ChallengeDeps
public import KeplerHand.Main
public import KeplerHand.Density
public import KeplerHand.IntegerBoxes

/-! The statements of `Challenge.lean`, proved. Both follow from `KeplerHand.finiteUnion`, which is (1) of
Theorem A in the paper. The density definitions come from `ChallengeDeps.lean`; the two definitions for
natural numbers are repeated here. Comparator checks that all of them agree with `Challenge.lean`. -/

@[expose] public section

namespace KeplerStatement

/-- The distance `|a - b|` of two natural numbers. Subtraction of natural numbers stops at zero, so one
of the two terms is zero and the other is the distance. -/
def adiff (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The square of the Euclidean distance of two points of `ℕ³`. -/
def d (x y : Fin 3 → ℕ) : ℕ := ∑ i, adiff (x i) (y i) ^ 2

lemma cast_d (x y : Fin 3 → ℕ) : (d x y : ℝ) = ∑ i, ((x i : ℝ) - y i) ^ 2 := by
  have h : ∀ a b : ℕ, ((adiff a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · rw [adiff, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
    · rw [adiff, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  simp only [d, Nat.cast_sum, Nat.cast_pow, h]

/-- Statement 2.1 of "Linchpin Theorems". -/
theorem integer_packings_in_a_box (m n : ℕ) (hm : 1 ≤ m) (S : Finset (Fin 3 → ℕ))
    (hbox : ∀ x ∈ S, ∀ i, x i ≤ m * n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, d x y < 4 * m ^ 2 → x = y) :
    32 * S.card ^ 2 ≤ (n + 2) ^ 6 :=
  KeplerHand.box_count_sq KeplerHand.finiteUnion hm hbox fun x hx y hy hxy => by
    rw [← cast_d]
    exact_mod_cast not_lt.1 fun h => hxy (hsep x hx y hy h)

end KeplerStatement

open LeanEval.Geometry.KeplerConjectureProblem in
/-- The Kepler conjecture, in the form of the lean-eval problem. -/
theorem kepler_conjecture : Δ 3 = Real.pi / Real.sqrt 18 :=
  KeplerHand.kepler_of_finiteUnion KeplerHand.finiteUnion
