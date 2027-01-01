module

public import KeplerHand.Ch4B.Table

/-! Chapter 4, "Four units of excess": a high edge with two low opposites forces a hexagon. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri.CanFlip
variable {n : ℕ} {T : SphereTri n} {P Q X Y : Fin n} (h : T.CanFlip P Q X Y)
include h

/-- Flipping a high edge with low opposites lowers the excess by two. -/
theorem excess_flip_high (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4) :
    h.flip.excess + 2 = T.excess := by
  have e : ∀ v, (h.flip.deg v - 5) + ((if v = P then 1 else 0) + if v = Q then 1 else 0) = T.deg v - 5 := by
    intro v
    have h1 := h.deg_flip v
    have := h.pq; have := h.xy; have := h.px; have := h.py; have := h.qx; have := h.qy
    by_cases vP : v = P
    · subst vP; simp_all; omega
    by_cases vQ : v = Q
    · subst vQ; simp_all; omega
    by_cases vX : v = X
    · subst vX; simp_all; omega
    by_cases vY : v = Y
    · subst vY; simp_all; omega
    simp_all
  unfold excess
  rw [← Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

end SphereTri.CanFlip

theorem Ch4B.high_edge (hE : ExcessTwoIso) {T : SphereTri 13} (hT : T.excess = 4) (hI : T.NoIndepThree)
    (h7 : ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w) {P Q X Y : Fin 13} (h : T.CanFlip P Q X Y)
    (hP : 6 ≤ T.deg P) (hQ : 6 ≤ T.deg Q) (hX : T.deg X ≤ 4) (hY : T.deg Y ≤ 4) :
    T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces := by
  have h2 : h.flip.excess = 2 := by have := h.excess_flip_high hP hQ hX hY; omega
  obtain ⟨σ, hσ⟩ := hE _ h2
  obtain ⟨x, rfl⟩ := σ.surjective X
  obtain ⟨y, rfl⟩ := σ.surjective Y
  obtain ⟨p, rfl⟩ := σ.surjective P
  obtain ⟨q, rfl⟩ := σ.surjective Q
  have im : ∀ a b c : Fin 13, ({σ a, σ b, σ c} : Finset (Fin 13)) = ({a, b, c} : Finset (Fin 13)).image σ := by
    intro a b c; simp [Finset.image_insert]
  have fp : {x, y, p} ∈ splitFaces := by
    rw [← SphereTri.face_iff hσ, ← im]; exact h.new1
  have fq : {x, y, q} ∈ splitFaces := by
    rw [← SphereTri.face_iff hσ, ← im]; exact h.new2
  have dx : degF splitFaces x ≤ 5 := by rw [← SphereTri.deg_iso hσ, h.deg_X]; omega
  have dy : degF splitFaces y ≤ 5 := by rw [← SphereTri.deg_iso hσ, h.deg_Y]; omega
  have row := Ch4B.row_all (fun e => h.xy (by rw [e])) dx dy fp fq (fun e => h.pq (by rw [e]))
  have hL : T.faces = (Ch4B.flipL splitFaces x y p q).image (·.image σ) := by
    rw [← h.flip_back, SphereTri.flipFaces, hσ, Ch4B.flipL, Finset.image_union,
      Finset.image_sdiff _ _ (Finset.image_injective σ.injective)]
    simp only [Finset.image_insert, Finset.image_singleton]
  rcases row with ⟨a, b, hab, h1, h2⟩ | ⟨S, h1, h2⟩ | ⟨τ, h1 | h1⟩
  · exact absurd (σ.injective (h7 (σ a) (σ b) (by rw [SphereTri.deg_iso hL, h1]) (by rw [SphereTri.deg_iso hL, h2]))) hab
  · exact absurd hI (SphereTri.not_indep_iso hL S h1 h2)
  · exact .inl (SphereTri.IsoTo.trans ⟨σ, hL⟩ τ h1)
  · exact .inr (SphereTri.IsoTo.trans ⟨σ, hL⟩ τ h1)

end KeplerHand
