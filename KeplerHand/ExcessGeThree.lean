module

public import KeplerHand.Statements
public import KeplerHand.Contracts.Ch4A
public import KeplerHand.Contracts.Ch5
public import KeplerHand.Contracts.Ch6
public import KeplerHand.Contracts.Insertion
public import KeplerHand.Contracts.Hexagon

/-! Chapter 21: the excess is at most two, combining Chapters 4 to 8. -/

@[expose] public section

namespace KeplerHand

namespace SphereTri
variable {n : ℕ} {T : SphereTri n} {L : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}

theorem deg_of_image (h : T.faces = L.image (·.image σ)) (v : Fin n) :
    T.deg (σ v) = (L.filter (v ∈ ·)).card := by
  have hinj : Function.Injective (fun f : Finset (Fin n) => f.image σ) :=
    Finset.image_injective σ.injective
  rw [deg, h, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  congr 1
  ext f
  simp

theorem adj_of_image (h : T.faces = L.image (·.image σ)) (v w : Fin n) :
    T.Adj (σ v) (σ w) ↔ v ≠ w ∧ ∃ f ∈ L, v ∈ f ∧ w ∈ f := by
  simp [Adj, h]
end SphereTri

theorem isInsertion_of_isoTo {T : SphereTri 13} (h : T.IsoTo insertionFaces) :
    IsInsertion T := by
  obtain ⟨σ, h⟩ := h
  have key : (insertionFaces.filter ((0 : Fin 13) ∈ ·)).card = 3 ∧ ∀ w : Fin 13, w ≠ 0 →
      (((0 : Fin 13) ≠ w ∧ ∃ f ∈ insertionFaces, 0 ∈ f ∧ w ∈ f) →
        (insertionFaces.filter (w ∈ ·)).card = 6) ∧
      (¬ ((0 : Fin 13) ≠ w ∧ ∃ f ∈ insertionFaces, 0 ∈ f ∧ w ∈ f) →
        (insertionFaces.filter (w ∈ ·)).card = 5) := by decide +kernel
  refine ⟨σ 0, by rw [SphereTri.deg_of_image h]; exact key.1, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := σ.surjective w
  have := key.2 w (fun e => hw (by rw [e]))
  rwa [SphereTri.adj_of_image h, SphereTri.deg_of_image h]

/-- `h5`, `hind` are Chapter 4 (excess five or more; the independent-set lemma), `h4` the rest of
Chapter 4, `hb` Chapter 6, `h3` Chapter 5, `hi` Chapter 7 and `hr` Chapter 8. -/
theorem excessGeThreeImpossible
    (h5 : ExcessLeFour) (hind : NoIndepThreeHull)
    (h4 : ExcessFourHexagon) (hb : Ch6.BeltImpossible) (h3 : ExcessThreeRings)
    (hi : ∀ (p : Fin 13 → V3) (T : SphereTri 13), IsLocal p → IsHullTri p T → U p ≤ 0.26 →
      ¬ IsInsertion T)
    (hr : Hex.RingsImpossible) :
    ExcessGeThreeImpossible := by
  intro p T hp hT hU
  by_contra hc
  have := h5 p T hp hT hU
  obtain h | h : T.excess = 3 ∨ T.excess = 4 := by omega
  · rcases h3 T h (hind p T hp hT hU) with h | h
    · exact hi p T hp hT hU (isInsertion_of_isoTo h)
    · exact hr p T hp hT hU h
  · exact hb p T hp hT hU (h4 p T hp hT hU h)

end KeplerHand
