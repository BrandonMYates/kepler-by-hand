module

public import KeplerHand.Strip.Speed
public import KeplerHand.Strip.EdgeBound
public import KeplerHand.Strip.Quad

/-! Chapter 16: the edge factor, and the sign of the derivative along the diagonal. -/

@[expose] public section

namespace KeplerHand.Strip
open StripBern Real

noncomputable def fX (s y u : ℝ) : ℝ := (1 - u) * (1/2 + y) * (1/2 + (5/54 + s))
noncomputable def fr (s y u : ℝ) : ℝ := 1/2 * (1 - u) - (5/54 + s) + y
/-- `s` times this is the derivative of `s² r₁ / M` along the diagonal -/
noncomputable def fac (s y u : ℝ) : ℝ :=
  fr s y u * (4 * (1/2 + y) * (1/2 + (5/54 + s)) - s * ((1/2 + y) + (1/2 + (5/54 + s)))) /
    (2 * (1/2 + y) * (1/2 + (5/54 + s)) * √(fX s y u))

variable {s y u : ℝ}
theorem fX_pos (h : Box s y u) : 0 < fX s y u := by
  have := h.s0; have := h.y0; have := h.u1
  unfold fX; have : 0 < 1 - u := by linarith
  positivity

/-- the edge factor, by monotonicity in `y`, the tangent in `a` and the sign of `V` -/
theorem fac_le (h : Box s y u) : fac s y u ≤ L s u * V s := by
  have s0 := h.s0; have s1 := h.s1; have y0 := h.y0; have y1 := h.y1; have u0 := h.u0; have u1 := h.u1
  have m := mono_b (s := s) (j := s + 16/27) (e := s + 16/27 - (1 - u) / 2) (b₀ := 1/2 + y) (b₁ := 16/27)
    (by linarith) (by linarith) s0 (by linarith) le_rfl (by linarith) (by linarith)
  have a0 : 0 < (1 - u) / 2 := by linarith
  have j0 : 0 < s + 16/27 := by linarith
  have b0 : 0 < 1/2 + y := by linarith
  have g0 : 0 < 1 - u := by linarith
  have q1 := sqrt_pos.2 g0
  have q2 := sqrt_pos.2 j0
  have q3 := sqrt_pos.2 b0
  have e1 : fac s y u = 1 / (√(1 - u) * √(s + 16/27)) *
      ((1/2 + y - (s + 16/27 - (1 - u) / 2)) * (2 - s / (2 * (s + 16/27)) - s / 2 * (1 / (1/2 + y))) / √(1/2 + y)) := by
    unfold fac fr fX
    rw [show 1/2 + (5/54 + s) = s + 16/27 by ring, sqrt_mul (by positivity), sqrt_mul g0.le]
    field_simp
    ring
  have e2 : ((1 - u) / 2 - s) / √((1 - u) / 2) * V s = 1 / (√(1 - u) * √(s + 16/27)) *
      ((16/27 - (s + 16/27 - (1 - u) / 2)) * (2 - s / (2 * (s + 16/27)) - s / 2 * (1 / (16/27))) / √(16/27)) := by
    unfold V
    rw [div_mul_div_comm, ← sqrt_mul a0.le, show (1 - u) / 2 * (2 * (16/27) * (16/27 + s)) =
      (1 - u) * (s + 16/27) * (16/27) by ring, sqrt_mul (by positivity), sqrt_mul g0.le]
    have q4 : 0 < √(16/27 : ℝ) := sqrt_pos.2 (by norm_num)
    rw [show 16/27 + s = s + 16/27 by ring]
    field_simp
    ring
  calc fac s y u ≤ ((1 - u) / 2 - s) / √((1 - u) / 2) * V s := by
        rw [e1, e2]; exact mul_le_mul_of_nonneg_left m (by positivity)
    _ ≤ L s u * V s := mul_le_mul_of_nonneg_right (tan_L s0 (by linarith)) (V_nn s0 (by linarith))

/-- interpolation in the printed table -/
theorem edge0 (h : Box s y u) (h1 : s ≤ 19/100) : fac s y u ≤ E.val s y u Bt0 := by
  refine (fac_le h).trans ?_
  obtain ⟨t1, t2, -, t4, t5, -⟩ := tab
  have := LV_le (s₀ := 0) (s₁ := 0.19) (z := s / 0.19) (u := u) le_rfl (by norm_num)
    (div_nonneg h.s0 (by norm_num)) (by rw [div_le_one (by norm_num)]; norm_num; exact h1) h.u0
    (by linarith [h.u1]) t1 t2 t4 t5
  rw [show (1 - s / 0.19) * 0 + s / 0.19 * 0.19 = s by ring] at this
  refine this.trans (le_of_eq ?_)
  unfold Bt0; pgoal; push_cast; ring
theorem edge1 (h : Box s y u) (h0 : 19/100 ≤ s) : fac s y u ≤ E.val s y u Bt1 := by
  refine (fac_le h).trans ?_
  obtain ⟨-, t2, t3, -, t5, t6⟩ := tab
  have := LV_le (s₀ := 0.19) (s₁ := 0.615) (z := (s - 0.19) / 0.425) (u := u) (by norm_num) (by norm_num)
    (div_nonneg (by linarith) (by norm_num)) (by rw [div_le_one (by norm_num)]; linarith [h.s1]) h.u0
    (by linarith [h.u1]) t2 t3 t5 t6
  rw [show (1 - (s - 0.19) / 0.425) * 0.19 + (s - 0.19) / 0.425 * 0.615 = s by ring] at this
  refine this.trans (le_of_eq ?_)
  unfold Bt1; pgoal; push_cast; ring
/-- The sign of the derivative from one finite check. `l`: the lift is at corner 1. -/
theorem deriv_nonneg (d : SD) (χ₁ χ₂ : ℚ) (Yl B : E) (l : Bool) (h : Box s y u)
    (key : 0 ≤ (fin' d χ₁ χ₂ Yl B l).val s y u)
    (hB : fac s y u ≤ B.val s y u) (hY : Yl.val s y u ≤ y)
    (c1 : 0 ≤ χ₁) (c2 : 0 ≤ χ₂)
    (sg : 0 ≤ d.w₃ ∧ 0 ≤ d.s₁ ∧ 0 ≤ d.s₂ ∧ 0 ≤ d.m₁ ∧ 0 ≤ d.m₂ ∧ 0 ≤ d.A ∧
      26/100 * d.m₁ ≤ d.g₁ ∧ 26/100 * d.m₂ ≤ d.g₂) :
    0 ≤ (d.w₁ + d.s₁ * (if l then u else 0) - χ₁ * (d.g₁ - d.m₁ * (if l then u else 0))) * spP s y u
      + (d.w₂ + d.s₂ * (if l then 0 else u) - χ₂ * (d.g₂ - d.m₂ * (if l then 0 else u))) * spQ s y u
      + d.w₃ * (-(1/2 - y) * spP s y u - (11/27 - s) * spQ s y u) - d.A * (s * fac s y u)
      + (d.D₁ + d.E₁ + d.L₁ * (if l then 0 else u) + d.D₂ + d.L₂ * (if l then u else 0))
      + 2 * d.H₁ * s := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -⟩ := sg
  have G1 : (0:ℝ) ≤ d.w₃ := by exact_mod_cast g1
  have G2 : (0:ℝ) ≤ d.s₁ := by exact_mod_cast g2
  have G3 : (0:ℝ) ≤ d.s₂ := by exact_mod_cast g3
  have G4 : (0:ℝ) ≤ d.m₁ := by exact_mod_cast g4
  have G5 : (0:ℝ) ≤ d.m₂ := by exact_mod_cast g5
  have G6 : (0:ℝ) ≤ d.A := by exact_mod_cast g6
  have C1 : (0:ℝ) ≤ χ₁ := by exact_mod_cast c1
  have C2 : (0:ℝ) ≤ χ₂ := by exact_mod_cast c2
  have p1 := P_lo h
  have p2 := P_hi h
  have q1 := Q_lo h
  have q2 := Q_hi h
  have p0 := lowP_nn h
  have q0 := lowQ_nn h
  have hp : E.val s y u P.p = lowP s u := by pgoal; push_cast; unfold lowP; ring
  have hq : E.val s y u P.qq = lowQ s u := by pgoal; push_cast; unfold lowQ; ring
  have hU : ((d.w₁ - χ₁ * d.g₁ - d.w₃ / 2 : ℚ) : ℝ) *
      E.val s y u (if 0 ≤ d.w₁ - χ₁ * d.g₁ - d.w₃ / 2 then P.p else P.q (12/10)) ≤
      ((d.w₁ - χ₁ * d.g₁ - d.w₃ / 2 : ℚ) : ℝ) * spP s y u := by
    split_ifs with hh
    · rw [hp]; exact mul_le_mul_of_nonneg_left p1 (by exact_mod_cast hh)
    · refine mul_le_mul_of_nonpos_left ?_ (by exact_mod_cast (not_le.1 hh).le)
      simpa [P.q] using p2
  have hV : ((d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃ : ℚ) : ℝ) *
      E.val s y u (if 0 ≤ d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃ then P.qq else P.q (12/10)) ≤
      ((d.w₂ - χ₂ * d.g₂ - 11/27 * d.w₃ : ℚ) : ℝ) * spQ s y u := by
    split_ifs with hh
    · rw [hq]; exact mul_le_mul_of_nonneg_left q1 (by exact_mod_cast hh)
    · refine mul_le_mul_of_nonpos_left ?_ (by exact_mod_cast (not_le.1 hh).le)
      simpa [P.q] using q2
  have h3 : (d.w₃ : ℝ) * (Yl.val s y u * lowP s u + s * lowQ s u) ≤
      d.w₃ * (y * spP s y u + s * spQ s y u) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left q1 h.s0)) G1
    exact (mul_le_mul_of_nonneg_right hY p0).trans (mul_le_mul_of_nonneg_left p1 h.y0)
  have h4 : (d.A : ℝ) * (s * fac s y u) ≤ d.A * (s * B.val s y u) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB h.s0) G6
  have u0 := h.u0
  cases l
  · have h5 : u * ((d.s₂ + χ₂ * d.m₂) * lowQ s u) ≤ u * ((d.s₂ + χ₂ * d.m₂) * spQ s y u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 (by positivity)) u0
    simp only [fin', E.val_add, E.val_sub, E.val_mul, hq, hp, P.q, P.s, P.u, E.val_c, E.val_x, E.val_z,
      Bool.false_eq_true, ite_false] at key hU hV ⊢
    push_cast at key hU hV ⊢
    linarith
  · have h5 : u * ((d.s₁ + χ₁ * d.m₁) * lowP s u) ≤ u * ((d.s₁ + χ₁ * d.m₁) * spP s y u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1 (by positivity)) u0
    simp only [fin', E.val_add, E.val_sub, E.val_mul, hq, hp, P.q, P.s, P.u, E.val_c, E.val_x, E.val_z,
      ite_true] at key hU hV ⊢
    push_cast at key hU hV ⊢
    linarith

/-- the derivative of `Φ` along the diagonal -/
noncomputable def dPhi (d : SD) (χ₁ χ₂ : ℚ) (l : Bool) (s y u : ℝ) : ℝ :=
  (d.w₁ + d.s₁ * (if l then u else 0) - χ₁ * (d.g₁ - d.m₁ * (if l then u else 0))) * spP s y u
      + (d.w₂ + d.s₂ * (if l then 0 else u) - χ₂ * (d.g₂ - d.m₂ * (if l then 0 else u))) * spQ s y u
      + d.w₃ * (-(1/2 - y) * spP s y u - (11/27 - s) * spQ s y u) - d.A * (s * fac s y u)
      + (d.D₁ + d.E₁ + d.L₁ * (if l then 0 else u) + d.D₂ + d.L₂ * (if l then u else 0))
      + 2 * d.H₁ * s

theorem piece (d : SD) (l : Bool) (h : Box s y u) (χ₁ χ₂ : ℚ)
    (sg : 0 ≤ d.w₃ ∧ 0 ≤ d.s₁ ∧ 0 ≤ d.s₂ ∧ 0 ≤ d.m₁ ∧ 0 ≤ d.m₂ ∧ 0 ≤ d.A ∧
      26/100 * d.m₁ ≤ d.g₁ ∧ 26/100 * d.m₂ ≤ d.g₂)
    (hr : (χ₁ = 1 ∧ χ₂ = 1 ∧ 1000/408 * (s + 137/1000 * u) ≤ y) ∨
      (χ₁ = 0 ∧ χ₂ = 1 ∧ 63/100 * (5/54 + s) - 74/1000 ≤ y) ∨ (χ₁ = 0 ∧ χ₂ = 0))
    (s₀ s₁ a₀ a₁ b₀ b₁ : ℚ) (h01 : s₀ < s₁) (k1 : (s₀ : ℝ) ≤ s) (k2 : s ≤ s₁)
    (k3 : fac s y u ≤ (P.bil s₀ s₁ a₀ a₁ b₀ b₁).val s y u)
    (hg : good (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 0) (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 1)
      (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 2)) : 0 ≤ dPhi d χ₁ χ₂ l s y u := by
  obtain ⟨w3, g1, g2, g3, g4, -, -, -⟩ := id sg
  have mem : ∀ v ∈ [(0:ℚ), 26/100], ∀ B : E, (fin' d 1 1 Y11 B l, v) ∈ tests d B ∧
      (fin' d 0 1 Y01 B l, v) ∈ tests d B ∧ (fin' d 0 0 Y00 B l, v) ∈ tests d B := by
    intro v hv B
    unfold tests
    refine ⟨?_, ?_, ?_⟩ <;>
      exact List.mem_flatMap.2 ⟨l, by cases l <;> simp, List.mem_flatMap.2 ⟨v, hv, by simp⟩⟩
  rcases hr with ⟨rfl, rfl, hY⟩ | ⟨rfl, rfl, hY⟩ | ⟨rfl, rfl⟩
  · refine deriv_nonneg d 1 1 Y11 _ l h (fin_nn d 1 1 _ _ _ _ _ _ _ s₀ s₁ l s y u h01 k1 k2 h.s1 h.u0 h.u1
      (by norm_num) w3 (by linarith) (by linarith) hg fun v hv => (mem v hv _).1) k3 ?_ (by norm_num) (by norm_num) sg
    simp only [Y11, Yr]; pgoal; push_cast; linarith
  · refine deriv_nonneg d 0 1 Y01 _ l h (fin_nn d 0 1 _ _ _ _ _ _ _ s₀ s₁ l s y u h01 k1 k2 h.s1 h.u0 h.u1
      (by norm_num) w3 (by linarith) (by linarith) hg fun v hv => (mem v hv _).2.1) k3 ?_ (by norm_num) (by norm_num) sg
    simp only [Y01, Yr]; pgoal; push_cast; linarith
  · refine deriv_nonneg d 0 0 Y00 _ l h (fin_nn d 0 0 _ _ _ _ _ _ _ s₀ s₁ l s y u h01 k1 k2 h.s1 h.u0 h.u1
      (by norm_num) w3 (by linarith) (by linarith) hg fun v hv => (mem v hv _).2.2) k3 ?_ (by norm_num) (by norm_num) sg
    simp only [Y00, Yr]; pgoal; push_cast; linarith [h.y0]

/-- The derivative is nonnegative in each row of the clipping table. -/
theorem deriv_rows (a b c : Ch9.Lab) (hf : Ch9.IsFace a b c) (l : Bool) (h : Box s y u) (χ₁ χ₂ : ℚ)
    (hr : (χ₁ = 1 ∧ χ₂ = 1 ∧ 1000/408 * (s + 137/1000 * u) ≤ y) ∨
      (χ₁ = 0 ∧ χ₂ = 1 ∧ 63/100 * (5/54 + s) - 74/1000 ≤ y) ∨ (χ₁ = 0 ∧ χ₂ = 0)) :
    0 ≤ dPhi (sd a b c) χ₁ χ₂ l s y u := by
  obtain ⟨o0, o1⟩ := five_good a b c hf
  have sg := signs a b c
  dsimp only at sg
  rcases le_total s (19/100) with g | g
  · exact piece _ l h χ₁ χ₂ sg hr 0 (19/100) _ _ _ _ (by norm_num) (by simpa using h.s0) (by push_cast; exact g)
      (edge0 h g) (o0 0 rfl)
  · exact piece _ l h χ₁ χ₂ sg hr (19/100) (615/1000) _ _ _ _ (by norm_num) (by push_cast; exact g)
      (by push_cast; exact h.s1) (edge1 h g) (o1 0 rfl)

end KeplerHand.Strip
