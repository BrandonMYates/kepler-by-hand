module

public import KeplerHand.Cons.Gaps
public import KeplerHand.Cons.ShellSixMarked

/-! Section 24: the gaps around a point with one sense of rotation. `gapsOriented` is `GapsExist`
together with the sine of each gap, `w' · (x × w) = √((1-(x·w)²)(1-(x·w')²)) sin g`. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Real
namespace KeplerHand
namespace Shell

/-- a positively oriented frame `e, x × e` perpendicular to `x` -/
theorem exists_oriented_frame (x : V3) (hx : ‖x‖ = 1) : ∃ e : V3,
    ∀ z : V3, (z = ⟪x, z⟫ • x + ⟪e, z⟫ • e + ⟪cr x e, z⟫ • cr x e) ∧
      ∀ z' : V3, ⟪z', cr x z⟫ = ⟪e, z⟫ * ⟪cr x e, z'⟫ - ⟪cr x e, z⟫ * ⟪e, z'⟫ := by
  obtain ⟨e, f, he, hf, hef, hxe, hxf, hfr⟩ := Hull.exists_frame x hx
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have ex : ⟪x, cr x e⟫ = 0 := by simp only [inner3, cr]; simp; ring
  have ee : ⟪e, cr x e⟫ = 0 := by simp only [inner3, cr]; simp; ring
  have nn : ⟪cr x e, cr x e⟫ = 1 := by
    have : ⟪cr x e, cr x e⟫ = ⟪x, x⟫ * ⟪e, e⟫ - ⟪x, e⟫ ^ 2 := by
      simp only [inner3, cr]; simp; ring
    rw [this, hxx, he, hxe]; norm_num
  have es : cr x e = ⟪f, cr x e⟫ • f := by
    have := hfr (cr x e); rw [ex, ee] at this; simpa using this
  have s2 : ⟪f, cr x e⟫ ^ 2 = 1 := by
    rw [es, inner_smul_left, inner_smul_right, hf] at nn
    simp at nn; rw [pow_two]; exact nn
  have cc : cr x (cr x e) = -e := by
    have : ∀ y z : V3, cr y (cr z e) = ⟪y, e⟫ • z - ⟪y, z⟫ • e := by
      intro y z
      ext i; fin_cases i <;> simp only [cr, inner3] <;> simp <;> ring
    rw [this, hxe, hxx]; simp
  refine ⟨e, fun z => ?_⟩
  have h1 : z = ⟪x, z⟫ • x + ⟪e, z⟫ • e + ⟪cr x e, z⟫ • cr x e := by
    have e1 : ⟪cr x e, z⟫ • cr x e = ⟪f, z⟫ • f := by
      set s := ⟪f, cr x e⟫
      rw [es, inner_smul_left, smul_smul, conj_trivial,
        show s * ⟪f, z⟫ * s = s ^ 2 * ⟪f, z⟫ by ring, s2, one_mul]
    rw [e1]; exact hfr z
  refine ⟨h1, fun z' => ?_⟩
  have lin : ∀ (a b c : ℝ) (p q : V3), cr x (a • x + b • p + c • q) = b • cr x p + c • cr x q := by
    intro a b c p q
    ext i; fin_cases i <;> simp [cr] <;> ring
  have h2 : cr x z = ⟪e, z⟫ • cr x e - ⟪cr x e, z⟫ • e := by
    conv_lhs => rw [h1]
    rw [lin, cc, smul_neg, sub_eq_add_neg]
  rw [h2, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm (cr x e) z',
    real_inner_comm e z']

/-- The gaps around `x` in cyclic order, all with the same sense of rotation. -/
theorem gapsOriented (k : ℕ) (x : V3) (w : Fin (k + 2) → V3) (hx : ‖x‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (hc : ∀ i, ⟪x, w i⟫ ^ 2 < 1)
    (hne : ∀ i j, i ≠ j → angX ⟪x, w i⟫ ⟪x, w j⟫ ⟪w i, w j⟫ ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin (k + 2))) (g : Fin (k + 2) → ℝ), (∀ i, 0 < g i) ∧
    ∑ i, g i = 2 * π ∧ (∀ i, cos (g i) =
      (⟪w (σ i), w (σ (i + 1))⟫ - ⟪x, w (σ i)⟫ * ⟪x, w (σ (i + 1))⟫) /
        √((1 - ⟪x, w (σ i)⟫ ^ 2) * (1 - ⟪x, w (σ (i + 1))⟫ ^ 2))) ∧
    ∀ i, ⟪w (σ (i + 1)), cr x (w (σ i))⟫ =
      √((1 - ⟪x, w (σ i)⟫ ^ 2) * (1 - ⟪x, w (σ (i + 1))⟫ ^ 2)) * sin (g i) := by
  obtain ⟨e, h⟩ := exists_oriented_frame x hx
  obtain ⟨σ, g, g1, g2, g3, g4⟩ := gaps_frame hx hw hc hne fun z => (h z).1
  exact ⟨σ, g, g1, g2, g3, fun i => by rw [g4 i, (h _).2]⟩

end Shell
end KeplerHand
