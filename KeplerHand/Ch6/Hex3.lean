module

public import KeplerHand.Ch6.HexDefs
public import KeplerHand.Ch6.Price

/-! Chapter 6, Section 2: incidences read off the printed face list with `v = 3`: both markings
are allowed, the `HH` transfers cancel, the degrees `d` and the counts `(k, r)`. -/

@[expose] public section

namespace KeplerHand.Ch6

lemma deg3 : ∀ i, dF hex3Faces i = (![6, 6, 4, 4, 6, 5, 5, 6, 5, 5, 5, 4, 5] : Fin 13 → ℕ) i := by decide +kernel
lemma al3a : AllAllowed l3a hex3Faces := by decide +kernel
lemma co3a : ∀ a b, coef l3a hex3Faces a b = 0 := by decide +kernel
lemma k3a : ∀ i, kF l3a hex3Faces i = (![2, 2, 1, 2, 2, 2, 1, 0, 2, 2, 2, 2, 3] : Fin 13 → ℕ) i := by decide +kernel
lemma r3a : ∀ i, rF l3a hex3Faces i = (![1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] : Fin 13 → ℕ) i := by decide +kernel
lemma al3b : AllAllowed l3b hex3Faces := by decide +kernel
lemma co3b : ∀ a b, coef l3b hex3Faces a b = 0 := by decide +kernel
lemma k3b : ∀ i, kF l3b hex3Faces i = (![2, 2, 2, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2] : Fin 13 → ℕ) i := by decide +kernel
lemma r3b : ∀ i, rF l3b hex3Faces i = (![0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0] : Fin 13 → ℕ) i := by decide +kernel

end KeplerHand.Ch6
