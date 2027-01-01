module

public import KeplerHand.Strip.Data

/-! Chapter 16, "A quadratic test", as in the text: concave in `u`, quadratic in `s` on the two
intervals of the edge table, five numbers per order. -/

@[expose] public section

namespace KeplerHand.Strip
open Ch9 StripBern

/-- two positive ends, and a mixed entry that is nonnegative or has square below their product -/
def good (a b c : ℚ) : Prop := 0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b ^ 2 ≤ a * c)
theorem good_fl {a b c : ℚ} {a' b' c' : ℤ} (ha : ⌊10000 * a⌋ = a') (hb : ⌊10000 * b⌋ = b')
    (hc : ⌊10000 * c⌋ = c') (h1 : 0 ≤ a') (h2 : 0 ≤ c') (h3 : b' ^ 2 ≤ a' * c') : good a b c := by
  subst ha hb hc
  have a1 := Int.floor_le (10000 * a)
  have b1 := Int.floor_le (10000 * b)
  have c1 := Int.floor_le (10000 * c)
  have a0 : (0 : ℚ) ≤ ⌊10000 * a⌋ := by exact_mod_cast h1
  have c0 : (0 : ℚ) ≤ ⌊10000 * c⌋ := by exact_mod_cast h2
  have k : (⌊10000 * b⌋ : ℚ) ^ 2 ≤ ⌊10000 * a⌋ * ⌊10000 * c⌋ := by exact_mod_cast h3
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total 0 b with g | g
  · exact Or.inl g
  · right
    have : (⌊10000 * a⌋ : ℚ) * ⌊10000 * c⌋ ≤ (10000 * a) * (10000 * c) := mul_le_mul a1 c1 c0 (by linarith)
    nlinarith
theorem five_good (a b c : Lab) (h : IsFace a b c) :
    (∀ i, i = 0 → good (col (sd a b c) Bt0 0 (19/100) i) (col (sd a b c) Bt0 0 (19/100) 1)
      (col (sd a b c) Bt0 0 (19/100) 2)) ∧
    (∀ i, i = 0 → good (col (sd a b c) Bt1 (19/100) (615/1000) i) (col (sd a b c) Bt1 (19/100) (615/1000) 1)
      (col (sd a b c) Bt1 (19/100) (615/1000) 2)) := by
  have cen := central a b c h
  have S := special
  simp only [five, List.map_cons, List.map_nil, List.cons.injEq, and_true] at S
  obtain ⟨⟨x0, x1, x2, x3, x4⟩, ⟨y0, y1, y2, y3, y4⟩, z0, z1, z2, z3, z4⟩ := S
  by_cases h1 : (a, b, c) = (.B, .C, .A)
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> subst hi
    · exact good_fl x0 x1 x2 (by norm_num) (by norm_num) (by norm_num)
    · rw [cen]; exact good_fl x2 x3 x4 (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : (a, b, c) = (.D, .B, .B)
  · simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> subst hi
    · exact good_fl y0 y1 y2 (by norm_num) (by norm_num) (by norm_num)
    · rw [cen]; exact good_fl y2 y3 y4 (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : (a, b, c) = (.E, .B, .A)
  · simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> subst hi
    · exact good_fl z0 z1 z2 (by norm_num) (by norm_num) (by norm_num)
    · rw [cen]; exact good_fl z2 z3 z4 (by norm_num) (by norm_num) (by norm_num)
  have O := ordinary a b c h h1 h2 h3
  simp only [five, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at O
  obtain ⟨o0, o1, o2, o3, o4⟩ := O
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> subst hi
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · rw [cen]; exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

theorem foldr_min_le : ∀ (L : List ℚ) (x : ℚ), x ∈ L → L.foldr min 10 ≤ x
  | [], _, h => by simp at h
  | y :: L, x, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (foldr_min_le L x h)
theorem col_le {d : SD} {B : E} (s₀ s₁ : ℚ) (i : Fin 3) {t : E × ℚ} (ht : t ∈ tests d B) :
    col d B s₀ s₁ i ≤ co t.1 s₀ s₁ t.2 i :=
  foldr_min_le _ _ (List.mem_map.2 ⟨t, ht, rfl⟩)

/-- a quadratic whose three coefficients are bounded below by a good row -/
theorem quad_nn {a b c : ℚ} {a' b' c' r : ℝ} (h : good a b c) (ha : (a : ℝ) ≤ a') (hb : (b : ℝ) ≤ b')
    (hc : (c : ℝ) ≤ c') (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ a' * (1 - r) ^ 2 + 2 * b' * (r * (1 - r)) + c' * r ^ 2 := by
  have h1 : 0 ≤ 1 - r := by linarith
  have k0 : 0 ≤ r * (1 - r) := mul_nonneg hr h1
  have A := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 - r))
  have B := mul_le_mul_of_nonneg_right hb k0
  have C := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
  obtain ⟨g1, g2, g3⟩ := h
  have G1 : (0:ℝ) ≤ a := by exact_mod_cast g1
  have G2 : (0:ℝ) ≤ c := by exact_mod_cast g2
  suffices 0 ≤ (a:ℝ) * (1 - r) ^ 2 + 2 * b * (r * (1 - r)) + c * r ^ 2 by linarith
  rcases g3 with g | g
  · have G : (0:ℝ) ≤ b := by exact_mod_cast g
    positivity
  · have G : (b:ℝ) ^ 2 ≤ a * c := by exact_mod_cast g
    have hs : -(b:ℝ) ≤ √a * √c := by
      rw [← Real.sqrt_mul G1]; exact Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact G)
    have ea := Real.sq_sqrt G1
    have ec := Real.sq_sqrt G2
    have := mul_le_mul_of_nonneg_right hs k0
    have sq := sq_nonneg (√a * (1 - r) - √c * r)
    have : (√(a:ℝ) * (1 - r) - √c * r) ^ 2 = a * (1 - r) ^ 2 - 2 * (√a * √c) * (r * (1 - r)) + c * r ^ 2 := by
      linear_combination (1 - r) ^ 2 * ea + r ^ 2 * ec
    linarith

/-- concave in `u` -/
theorem fin_u (d : SD) (χ₁ χ₂ y₀ y₁ y₂ s₀ s₁ a₀ a₁ b₀ b₁ : ℚ) (l : Bool) (s y u : ℝ) :
    let f := fin' d χ₁ χ₂ (Yr y₀ y₁ y₂) (P.bil s₀ s₁ a₀ a₁ b₀ b₁) l
    f.val s y u = (1 - u / (26/100)) * f.val s y 0 + u / (26/100) * f.val s y (26/100)
      + u * (26/100 - u) * (d.w₃ * y₂ / 2 + if l then ((d.s₁ : ℝ) + χ₁ * d.m₁) / 2
        else ((d.s₂ : ℝ) + χ₂ * d.m₂) * (531/1000 - 3/4 * (5/54 + s))) := by
  intro f
  cases l <;> simp only [f, fin', Yr] <;> split_ifs <;> first | contradiction | (pgoal; push_cast; ring)
/-- quadratic in `s` -/
theorem fin_s (d : SD) (χ₁ χ₂ y₀ y₁ y₂ a₀ a₁ b₀ b₁ s₀ s₁ v : ℚ) (l : Bool) (y r : ℝ) :
    let f := fin' d χ₁ χ₂ (Yr y₀ y₁ y₂) (P.bil s₀ s₁ a₀ a₁ b₀ b₁) l
    f.val ((1 - r) * s₀ + r * s₁) y v = co f s₀ s₁ v 0 * (1 - r) ^ 2 + 2 * co f s₀ s₁ v 1 * (r * (1 - r))
      + co f s₀ s₁ v 2 * r ^ 2 := by
  intro f
  simp only [co]
  push_cast
  simp only [ev_cast]
  cases l <;> simp only [f, fin', Yr] <;> split_ifs <;> first | contradiction | (pgoal; push_cast; ring)

/-- the quadratic test -/
theorem fin_nn (d : SD) (χ₁ χ₂ y₀ y₁ y₂ a₀ a₁ b₀ b₁ s₀ s₁ : ℚ) (l : Bool) (s y u : ℝ)
    (h01 : s₀ < s₁) (k0 : (s₀ : ℝ) ≤ s) (k1 : s ≤ s₁) (hs : s ≤ 615/1000) (hu : 0 ≤ u) (hu1 : u ≤ 26/100)
    (hy : 0 ≤ y₂) (hw : 0 ≤ d.w₃) (hl1 : 0 ≤ d.s₁ + χ₁ * d.m₁) (hl2 : 0 ≤ d.s₂ + χ₂ * d.m₂)
    (hg : good (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 0) (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 1)
      (col d (P.bil s₀ s₁ a₀ a₁ b₀ b₁) s₀ s₁ 2))
    (hm : ∀ v : ℚ, v ∈ [0, 26/100] →
      (fin' d χ₁ χ₂ (Yr y₀ y₁ y₂) (P.bil s₀ s₁ a₀ a₁ b₀ b₁) l, v) ∈ tests d (P.bil s₀ s₁ a₀ a₁ b₀ b₁)) :
    0 ≤ (fin' d χ₁ χ₂ (Yr y₀ y₁ y₂) (P.bil s₀ s₁ a₀ a₁ b₀ b₁) l).val s y u := by
  have h01' : (0:ℝ) < s₁ - s₀ := by have : (s₀:ℝ) < s₁ := by exact_mod_cast h01
                                    linarith
  obtain ⟨r, hr, hr1, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ s = (1 - r) * s₀ + r * s₁ :=
    ⟨(s - s₀) / (s₁ - s₀), div_nonneg (by linarith) h01'.le, by rw [div_le_one h01']; linarith,
      by field_simp; ring⟩
  have E : ∀ v : ℚ, v ∈ [0, 26/100] → 0 ≤ (fin' d χ₁ χ₂ (Yr y₀ y₁ y₂) (P.bil s₀ s₁ a₀ a₁ b₀ b₁) l).val
      ((1 - r) * s₀ + r * s₁) y v := fun v hv => by
    rw [fin_s]
    exact quad_nn hg (by exact_mod_cast col_le s₀ s₁ 0 (hm v hv)) (by exact_mod_cast col_le s₀ s₁ 1 (hm v hv))
      (by exact_mod_cast col_le s₀ s₁ 2 (hm v hv)) hr hr1
  have E0 := E 0 (by simp)
  have E1 := E (26/100) (by simp)
  push_cast at E0 E1
  rw [fin_u]
  have H1 : (0:ℝ) ≤ y₂ := by exact_mod_cast hy
  have H2 : (0:ℝ) ≤ d.w₃ := by exact_mod_cast hw
  have H3 : (0:ℝ) ≤ d.s₁ + χ₁ * d.m₁ := by exact_mod_cast hl1
  have H4 : (0:ℝ) ≤ d.s₂ + χ₂ * d.m₂ := by exact_mod_cast hl2
  have k2 : 0 ≤ 1 - u / (26/100) := by rw [sub_nonneg, div_le_one (by norm_num)]; exact hu1
  have k3 : 0 ≤ 26/100 - u := by linarith
  have k4 : 0 ≤ 531/1000 - 3/4 * (5/54 + ((1 - r) * s₀ + r * s₁)) := by linarith
  refine add_nonneg (add_nonneg (mul_nonneg k2 E0) (by positivity)) (mul_nonneg (mul_nonneg hu k3) (add_nonneg (by positivity) ?_))
  split_ifs <;> positivity

end KeplerHand.Strip
