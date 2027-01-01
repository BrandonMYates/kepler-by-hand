module

public import KeplerHand.Contracts.Ch3A
public import KeplerHand.Contracts.Ch2Loc
public import KeplerHand.Contracts.Trig

/-! Part Ch3A: angles exceed `.55`, and (S1) for `LLL` and `HLL` from the local lemma of Chapter 2. -/

@[expose] public section

open Real
namespace KeplerHand

theorem Astar_le_suppl : Astar ≤ 1.2375 := by
  unfold Astar
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have h : (1 / 3 : ℝ) ≤ arcsin (1 / 3) := by
    rw [Real.le_arcsin_iff_sin_le' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
    exact Real.sin_le (by norm_num)
  linarith [pi_lt_d4]

theorem suppAngle (h1 : AngLower) (h2 : Height63) (h3 : ContactSmall) : SuppAngle := by
  intro u₁ u₂ u₃ t₁ t₂ t₃ h
  obtain ⟨⟨a, b, c, s⟩, l1, l2, l3, e1, e2, e3, H⟩ := h
  have e1' := (h3 u₂ u₃ b c (by linarith)).2
  have e2' := (h3 u₃ u₁ c a (by linarith)).2
  have e3' := (h3 u₁ u₂ a b (by linarith)).2
  have := h2 t₁ t₂ t₃ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) H
  exact h1 _ _ _ this.1 (by linarith) (by linarith) (by linarith) this.2.1.le

theorem Supported.Adm.rot {u₁ u₂ u₃ t₁ t₂ t₃ : ℝ} (h : Supported.Adm u₁ u₂ u₃ t₁ t₂ t₃) :
    Supported.Adm u₂ u₃ u₁ t₂ t₃ t₁ := by
  obtain ⟨⟨a, b, c, s⟩, l1, l2, l3, e1, e2, e3, H⟩ := h
  refine ⟨⟨b, c, a, by linarith⟩, l2, l3, l1, e2, e3, e1, ?_, ?_⟩
  · rw [gramD_rot]; exact H.1
  · have := H.2
    rw [gramD_rot]; linarith

theorem easyCases (h : Ch2.TriangleIneq) (hα : SuppAngle) : Supported.EasyCases := by
  intro u₁ u₂ u₃ t₁ t₂ t₃ hA
  have a1 := hα _ _ _ _ _ _ hA
  have a2 := hα _ _ _ _ _ _ hA.rot
  have a3 := hα _ _ _ _ _ _ hA.rot.rot
  have hS := Astar_le_suppl
  obtain ⟨⟨a, b, c, s⟩, l1, l2, l3, e1, e2, e3, H⟩ := hA
  have hL : Ch2.Lifts u₁ u₂ u₃ :=
    ⟨a, by linarith, b, by linarith, c, by linarith, by linarith⟩
  have k1 := h .L .L .L u₁ u₂ u₃ t₁ t₂ t₃ (by decide) hL l1 l2 l3 e1 e2 e3 H
  have k2 := h .F .L .L u₁ u₂ u₃ t₁ t₂ t₃ (by decide) hL l1 l2 l3 e1 e2 e3 H
  have m1 : 0 ≤ u₁ * (ang t₁ t₂ t₃ - Astar + 0.69) := mul_nonneg a (by linarith)
  have m2 : 0 ≤ u₂ * (ang t₂ t₃ t₁ - Astar + 0.69) := mul_nonneg b (by linarith)
  have m3 : 0 ≤ u₃ * (ang t₃ t₁ t₂ - Astar + 0.69) := mul_nonneg c (by linarith)
  have cLL : ∀ b c t, Supported.Cf .L .L b c t = Ch2.Cedge .L .L b c t := by
    intro b c t
    simp only [Supported.Cf, Ch2.Cedge, Ch2.lam, Ch2.W, Ch2.wt, Ch2.sl, Supported.lamLL]
    congr 1; ring_nf
  have cHL : ∀ b c t, Supported.Cf .H .L b c t = Ch2.Cedge .F .L b c t := by
    intro b c t
    simp only [Supported.Cf, Supported.CHL, Ch2.Cedge, Ch2.lam, Ch2.W, Ch2.wt, Ch2.sl,
      Supported.lamHL]
    congr 1; ring_nf
  have cLH : ∀ b c t, Supported.Cf .L .H b c t = Ch2.Cedge .L .F b c t := by
    intro b c t
    simp only [Supported.Cf, Supported.CHL, Ch2.Cedge, Ch2.lam, Ch2.W, Ch2.wt, Ch2.sl,
      Supported.lamHL]
    rw [add_comm c b]
    congr 1; ring_nf
  constructor
  · unfold Supported.score
    unfold Ch2.R Ch2.term at k1
    rw [cLL, cLL, cLL]
    simp only [Supported.Wt, Supported.pr3, Supported.Tf]
    simp only [Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at k1
    nlinarith
  · unfold Supported.score
    unfold Ch2.R Ch2.term at k2
    rw [cLL, cLH, cHL]
    simp only [Supported.Wt, Supported.pr3, Supported.Tf]
    simp only [Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at k2
    nlinarith

end KeplerHand
