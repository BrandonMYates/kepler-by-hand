module

public import KeplerHand.Ch6.HexDefs
public import KeplerHand.Ch6.Price

/-! Chapter 6, Section 2: incidences read off the printed face list with `v = 2`: both markings
are allowed, the `HH` transfers cancel, the degrees `d` and the counts `(k, r)`. -/

@[expose] public section

namespace KeplerHand.Ch6

lemma deg2 : ∀ i, dF hex2Faces i = (![6, 6, 4, 4, 6, 5, 6, 5, 5, 5, 4, 5, 5] : Fin 13 → ℕ) i := by decide +kernel
lemma al2a : AllAllowed l2a hex2Faces := by decide +kernel
lemma co2a : ∀ a b, coef l2a hex2Faces a b = 0 := by decide +kernel
lemma k2a : ∀ i, kF l2a hex2Faces i = (![2, 2, 2, 2, 2, 3, 0, 1, 1, 2, 2, 2, 2] : Fin 13 → ℕ) i := by decide +kernel
lemma r2a : ∀ i, rF l2a hex2Faces i = (![1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 13 → ℕ) i := by decide +kernel
lemma al2b : AllAllowed l2b hex2Faces := by decide +kernel
lemma co2b : ∀ a b, coef l2b hex2Faces a b = 0 := by decide +kernel
lemma k2b : ∀ i, kF l2b hex2Faces i = (![2, 2, 2, 1, 0, 2, 2, 2, 2, 1, 2, 3, 2] : Fin 13 → ℕ) i := by decide +kernel
lemma r2b : ∀ i, rF l2b hex2Faces i = (![0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0] : Fin 13 → ℕ) i := by decide +kernel

end KeplerHand.Ch6
