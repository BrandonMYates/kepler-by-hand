module

public import KeplerHand.VolSpoke.Defs

/-! "Two halves of the motion": the calculus part. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke

/-- If `W F' ≥ K` with `K` linear, `K(2) ≥ 0`, `K(2) + K(p) ≥ 0`, and `W` is larger on the far half
of `[2,p]` than at the mirror point, then `F(2) ≤ F(p)`. -/
theorem stretch {F W : ℝ → ℝ} {p k₀ k₁ : ℝ} (hp : 2 ≤ p)
    (hF : ∀ s, 2 ≤ s → s ≤ p → 0 < W s ∧ ∃ F', HasDerivAt F F' s ∧ k₀ + k₁ * (s - 2) ≤ W s * F')
    (hW : ∀ s, 0 ≤ s → s ≤ p / 2 - 1 → W (1 + p / 2 - s) ≤ W (1 + p / 2 + s))
    (h0 : 0 ≤ k₀) (h1 : 0 ≤ k₀ + (k₀ + k₁ * (p - 2))) : F 2 ≤ F p := by
  set c := 1 + p / 2 with hc
  let g : ℝ → ℝ := fun s => F (c + s) - F (c - s)
  have key : ∀ s, 0 ≤ s → s ≤ p / 2 - 1 → ∃ g', HasDerivAt g g' s ∧ 0 ≤ g' := by
    intro s hs hs'
    obtain ⟨w1, a, da, ha⟩ := hF (c + s) (by linarith) (by linarith)
    obtain ⟨w2, b, db, hb⟩ := hF (c - s) (by linarith) (by linarith)
    refine ⟨a + b, ?_, ?_⟩
    · have e1 : HasDerivAt (fun s => F (c + s)) a s := by
        exact HasDerivAt.comp_const_add c s da
      have e2 : HasDerivAt (fun s => F (c - s)) (-b) s := by
        exact HasDerivAt.comp_const_sub c s db
      exact (e1.sub e2).congr_deriv (by ring)
    · have hw := hW s hs hs'
      have hsum : (k₀ + k₁ * (c + s - 2)) + (k₀ + k₁ * (c - s - 2)) = k₀ + (k₀ + k₁ * (p - 2)) := by
        rw [hc]; ring
      have hkm : 0 ≤ k₀ + k₁ * (c - s - 2) := by
        rcases le_total 0 k₁ with hk | hk
        · have : 0 ≤ k₁ * (c - s - 2) := mul_nonneg hk (by linarith)
          linarith
        · have : k₁ * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk hs
          have e : 2 * (k₁ * (c - 2)) = k₁ * (p - 2) := by rw [hc]; ring
          have e' : k₁ * (c - s - 2) = k₁ * (c - 2) - k₁ * s := by ring
          linarith
      have hb0 : 0 ≤ b := by
        by_contra h
        nlinarith [mul_pos w2 (neg_pos.2 (not_le.1 h))]
      by_contra h
      have hab : a < -b := by linarith
      have ha0 : a < 0 := by linarith
      have t1 : W (c + s) * a ≤ W (c - s) * a := mul_le_mul_of_nonpos_right hw ha0.le
      have t2 : W (c - s) * (a + b) < 0 := mul_neg_of_pos_of_neg w2 (by linarith)
      nlinarith
  have hmono : MonotoneOn g (Set.Icc 0 (p / 2 - 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      obtain ⟨g', h, -⟩ := key s hs.1 hs.2
      exact h.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨g', h, -⟩ := key s hs.1.le hs.2.le
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨g', h, h'⟩ := key s hs.1.le hs.2.le
      rwa [h.deriv]
  have h := hmono (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    (by linarith : (0 : ℝ) ≤ p / 2 - 1)
  have e1 : c + (p / 2 - 1) = p := by rw [hc]; ring
  have e2 : c - (p / 2 - 1) = 2 := by rw [hc]; ring
  simp only [g, add_zero, sub_zero, sub_self, e1, e2] at h
  linarith

end VolSpoke
end KeplerHand
