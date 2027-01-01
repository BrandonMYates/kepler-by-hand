module

public import KeplerHand.Contracts.Shell
public import KeplerHand.Cons.ShellSixMarked

/-! Section 24, "Contacts at a point" and "Six long edges": oriented angles at a unit vector `b`.
`Turn b a ψ c`: seen from `b`, the direction of `c` is that of `a` turned by `ψ`, counted in the
sense of `b × a`. Angles add (`Turn.add`), and `turn_ang` gives the angle `X` of the paper. -/

@[expose] public section

open Real
open scoped RealInnerProductSpace
namespace KeplerHand.Shell.W

/-- the length of the projection of `a` to the plane orthogonal to `b` -/
noncomputable def rh (b a : V3) : ℝ := √(1 - ⟪b, a⟫ ^ 2)

/-- `c` is seen from `b` at the angle `ψ` from `a` -/
def Turn (b a : V3) (ψ : ℝ) (c : V3) : Prop :=
  ⟪a, c⟫ - ⟪b, a⟫ * ⟪b, c⟫ = rh b a * rh b c * cos ψ ∧ ⟪c, cr b a⟫ = rh b a * rh b c * sin ψ

theorem rh_sq {b a : V3} (hb : ⟪b, b⟫ = 1) (ha : ⟪a, a⟫ = 1) : rh b a ^ 2 = 1 - ⟪b, a⟫ ^ 2 := by
  refine sq_sqrt ?_
  have := real_inner_mul_inner_self_le b a
  rw [ha, hb] at this
  nlinarith

theorem turn_zero {b a : V3} (hb : ⟪b, b⟫ = 1) (ha : ⟪a, a⟫ = 1) : Turn b a 0 a := by
  constructor
  · rw [cos_zero, mul_one, ← sq (rh b a), rh_sq hb ha, ha]; ring
  · rw [sin_zero, mul_zero]; simp only [inner3, cr]; simp; ring

theorem cos_id (a b c e : V3) : (⟪b, b⟫ * ⟪a, e⟫ - ⟪b, a⟫ * ⟪b, e⟫) * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) =
    (⟪b, b⟫ * ⟪a, c⟫ - ⟪b, a⟫ * ⟪b, c⟫) * (⟪b, b⟫ * ⟪c, e⟫ - ⟪b, c⟫ * ⟪b, e⟫) -
      ⟪b, b⟫ * (⟪c, cr b a⟫ * ⟪e, cr b c⟫) := by
  simp only [inner3, cr]; simp; ring
theorem sin_id (a b c e : V3) : ⟪e, cr b a⟫ * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) =
    ⟪c, cr b a⟫ * (⟪b, b⟫ * ⟪c, e⟫ - ⟪b, c⟫ * ⟪b, e⟫) +
      (⟪b, b⟫ * ⟪a, c⟫ - ⟪b, a⟫ * ⟪b, c⟫) * ⟪e, cr b c⟫ := by
  simp only [inner3, cr]; simp; ring

theorem Turn.add {b a c e : V3} {ψ χ : ℝ} (hb : ⟪b, b⟫ = 1) (hc : ⟪c, c⟫ = 1) (h0 : 0 < rh b c)
    (h : Turn b a ψ c) (h' : Turn b c χ e) : Turn b a (ψ + χ) e := by
  have h1 := cos_id a b c e
  have h2 := sin_id a b c e
  have r := rh_sq hb hc
  simp only [hb, hc, one_mul] at h1 h2
  rw [← r, h.1, h.2, h'.1, h'.2] at h1
  rw [← r, h.1, h.2, h'.1, h'.2] at h2
  have r0 : rh b c ^ 2 ≠ 0 := by positivity
  constructor
  · apply mul_right_cancel₀ r0; rw [h1, cos_add]; ring
  · apply mul_right_cancel₀ r0; rw [h2, sin_add]; ring

theorem gram_id (a b c : V3) : (⟪b, b⟫ * ⟪a, c⟫ - ⟪b, a⟫ * ⟪b, c⟫) ^ 2 + ⟪b, b⟫ * ⟪c, cr b a⟫ ^ 2 =
    (⟪b, b⟫ * ⟪a, a⟫ - ⟪b, a⟫ ^ 2) * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) := by
  simp only [inner3, cr]; simp; ring

/-- The angle `X` of a triangle is the turn from `a` to `c`, if `c` is on the side of `b × a`. -/
theorem turn_ang {a b c : V3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hc : ⟪c, c⟫ = 1)
    (hs : 0 < ⟪c, cr b a⟫) : Turn b a (angX ⟪b, a⟫ ⟪b, c⟫ ⟪a, c⟫) c ∧
      0 < angX ⟪b, a⟫ ⟪b, c⟫ ⟪a, c⟫ ∧ angX ⟪b, a⟫ ⟪b, c⟫ ⟪a, c⟫ < π := by
  have g := gram_id a b c
  simp only [ha, hb, hc, one_mul, mul_one] at g
  have ra := rh_sq hb ha
  have rc := rh_sq hb hc
  have na : 0 ≤ rh b a := sqrt_nonneg _
  have nc : 0 ≤ rh b c := sqrt_nonneg _
  have e : √((1 - ⟪b, a⟫ ^ 2) * (1 - ⟪b, c⟫ ^ 2)) = rh b a * rh b c := by
    rw [← ra, ← rc, ← mul_pow, sqrt_sq (by positivity)]
  rw [← ra, ← rc] at g
  set t := ⟪a, c⟫ - ⟪b, a⟫ * ⟪b, c⟫ with ht
  set s := ⟪c, cr b a⟫
  set R := rh b a * rh b c with hR
  have R0 : 0 < R := by
    rcases (by positivity : 0 ≤ R).eq_or_lt with h | h
    · exfalso
      have : t ^ 2 + s ^ 2 = R ^ 2 := by rw [g, hR]; ring
      rw [← h] at this; nlinarith [sq_nonneg t, pow_pos hs 2]
    · exact h
  have g' : t ^ 2 + s ^ 2 = R ^ 2 := by rw [g, hR]; ring
  have b1 : -1 < t / R := by rw [lt_div_iff₀ R0]; nlinarith [pow_pos hs 2]
  have b2 : t / R < 1 := by rw [div_lt_one R0]; nlinarith [pow_pos hs 2]
  unfold angX
  rw [e, ← ht]
  refine ⟨⟨?_, ?_⟩, arccos_pos.2 b2, ?_⟩
  · rw [cos_arccos b1.le b2.le, ← hR]; field_simp; exact ht.symm
  · rw [sin_arccos, ← hR]
    have : 1 - (t / R) ^ 2 = (s / R) ^ 2 := by field_simp; linarith
    rw [this, sqrt_sq (by positivity)]; field_simp; rfl
  · refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
    rw [arccos_eq_pi] at h; linarith

/-! ### At two contacts -/
theorem rh_contact {b a : V3} (h : ⟪b, a⟫ = 1 / 2) : rh b a ^ 2 = 3 / 4 := by
  unfold rh; rw [h, sq_sqrt (by norm_num)]; norm_num
theorem Turn.contact {b a c : V3} {ψ : ℝ} (h : Turn b a ψ c) (ha : ⟪b, a⟫ = 1 / 2)
    (hc : ⟪b, c⟫ = 1 / 2) : ⟪a, c⟫ = 1 / 4 + 3 / 4 * cos ψ ∧ ⟪c, cr b a⟫ = 3 / 4 * sin ψ := by
  have e : rh b a * rh b c = 3 / 4 := by
    rw [← rh_contact ha]; unfold rh; rw [ha, hc]; ring
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2; rw [ha, hc] at h1
  exact ⟨by linarith, h2⟩
end KeplerHand.Shell.W
