module

public import KeplerHand.VolSector.Flat

/-! Chapter 23, section 5, "Three Q and one H": the function
`3G₁(x) + f_ζ(x,z) + j(2π - 3t₁(x) - t(x,z))`, its values at the fifteen points of the paper, and
its sign. The points `ℓ₋ = 2.463`, `P = 2.52`, `2.58`, `u₊ = 2.651` and the bounds
`9·10⁻⁵`, `2·10⁻⁴` are the printed ones. -/

@[expose] public section

namespace KeplerHand.Vol
open Ex

/-- `3G₁(x) + f_ζ(x,z) + j(2π - 3t₁(x) - t(x,z))`, with `f_ζ = f - κ(z-ζ)²` -/
noncomputable def turnF (ζ j x z : ℝ) : ℝ :=
  3 * G₁ x + (fH x z - kap * (z - ζ) ^ 2) + j * (2 * Real.pi - 3 * t₁ x - tt x z)

theorem turn_a_ll : (0.00009:ℝ) < turnF 2.62 0.084 2.463 2.463 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2463) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2463) 1000) (.rat (2463) 1000)))) (.rat (-38995243) 5346450000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2463) 1000) (.rat (2) 1)))) (ttE (.rat (2463) 1000) (.rat (2463) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_lP : (0.00009:ℝ) < turnF 2.62 0.084 2.463 2.52 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2463) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2463) 1000) (.rat (63) 25)))) (.rat (-21182743) 5346450000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2463) 1000) (.rat (2) 1)))) (ttE (.rat (2463) 1000) (.rat (63) 25)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_lu : (0.00009:ℝ) < turnF 2.62 0.084 2.463 2.651 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2463) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2463) 1000) (.rat (2651) 1000)))) (.rat (2194973) 594050000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2463) 1000) (.rat (2) 1)))) (ttE (.rat (2463) 1000) (.rat (2651) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_Pl : (0.00009:ℝ) < turnF 2.62 0.084 2.52 2.463 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (63) 25) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (63) 25) (.rat (2463) 1000)))) (.rat (-67837361) 10692900000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (63) 25) (.rat (2) 1)))) (ttE (.rat (63) 25) (.rat (2463) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_PP : (0.00009:ℝ) < turnF 2.62 0.084 2.52 2.52 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (63) 25) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (63) 25) (.rat (63) 25)))) (.rat (-32212361) 10692900000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (63) 25) (.rat (2) 1)))) (ttE (.rat (63) 25) (.rat (63) 25)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_Pu : (0.00009:ℝ) < turnF 2.62 0.084 2.52 2.651 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (63) 25) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (63) 25) (.rat (2651) 1000)))) (.rat (5518071) 1188100000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (63) 25) (.rat (2) 1)))) (ttE (.rat (63) 25) (.rat (2651) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_ml : (0.00009:ℝ) < turnF 2.62 0.084 2.58 2.463 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (2463) 1000)))) (.rat (-79087361) 10692900000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (2463) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_mP : (0.00009:ℝ) < turnF 2.62 0.084 2.58 2.52 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (63) 25)))) (.rat (-43462361) 10692900000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (63) 25)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_a_mu : (0.00009:ℝ) < turnF 2.62 0.084 2.58 2.651 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (2651) 1000)))) (.rat (4268071) 1188100000)) (.mul (.rat (21) 250) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (2651) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_ml : (0.0002:ℝ) < turnF 2.52 0.032 2.58 2.463 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (2463) 1000)))) (.rat (-74381) 59405000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (2463) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_mP : (0.0002:ℝ) < turnF 2.52 0.032 2.58 2.52 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (63) 25)))) (.rat (-74381) 59405000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (63) 25)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_mu : (0.0002:ℝ) < turnF 2.52 0.032 2.58 2.651 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (129) 50) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (129) 50) (.rat (2651) 1000)))) (.rat (-74381) 59405000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (129) 50) (.rat (2) 1)))) (ttE (.rat (129) 50) (.rat (2651) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_ul : (0.0002:ℝ) < turnF 2.52 0.032 2.651 2.463 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2651) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2651) 1000) (.rat (2463) 1000)))) (.rat (-11153341) 2138580000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2651) 1000) (.rat (2) 1)))) (ttE (.rat (2651) 1000) (.rat (2463) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_uP : (0.0002:ℝ) < turnF 2.52 0.032 2.651 2.52 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2651) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2651) 1000) (.rat (63) 25)))) (.rat (-11153341) 2138580000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2651) 1000) (.rat (2) 1)))) (ttE (.rat (2651) 1000) (.rat (63) 25)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith
theorem turn_b_uu : (0.0002:ℝ) < turnF 2.52 0.032 2.651 2.651 := by
  have := Ex.pos (e := .add (.add (.add (.mul (.rat (3) 1) (GE (.rat (2651) 1000) (.rat (2) 1))) (.mul (.rat (1) 2) (GE (.rat (2651) 1000) (.rat (2651) 1000)))) (.rat (-11153341) 2138580000)) (.mul (.rat (4) 125) (.sub (.sub (.mul (.rat (2) 1) .pi) (.mul (.rat (3) 1) (ttE (.rat (2651) 1000) (.rat (2) 1)))) (ttE (.rat (2651) 1000) (.rat (2651) 1000)))))
    (by decide +kernel)
  simp only [Ex.den, GE_den, ttE_den] at this
  unfold turnF fH G₁ t₁ kap
  norm_num at this ⊢; linarith

theorem kap_pos : 0 < kap := by unfold kap; norm_num

theorem turn_concave_z {ζ j x a b : ℝ} (hj : 0 ≤ j) (x1 : 2 ≤ x) (x2 : x ≤ 2.651)
    (a1 : 2 ≤ a) (b1 : b ≤ 2.651) (h : ConcaveOn ℝ (Set.Icc a b) (G₀ x)) :
    ConcaveOn ℝ (Set.Icc a b) (turnF ζ j x) := by
  have c := ((ttConvex x ⟨x1, x2⟩).1.subset (Set.Icc_subset_Icc a1 b1) (convex_Icc a b)).smul hj
  have g := h.smul (by norm_num : (0:ℝ) ≤ 1 / 2)
  refine ⟨convex_Icc a b, fun y hy z hz s t s0 t0 st => ?_⟩
  have c' := c.2 hy hz s0 t0 st
  have g' := g.2 hy hz s0 t0 st
  simp only [smul_eq_mul] at c' g' ⊢
  unfold turnF fH
  obtain rfl : s = 1 - t := by linarith
  linarith

theorem turn_concave_x {ζ j z a b : ℝ} (hj : 0 ≤ j) (z1 : 2 ≤ z) (z2 : z ≤ 2.651)
    (a1 : 2 ≤ a) (b1 : b ≤ 2.651) (h : ConcaveOn ℝ (Set.Icc a b) (fun x => G₀ x z))
    (h' : ConcaveOn ℝ (Set.Icc a b) (fun x => G₀ x 2)) :
    ConcaveOn ℝ (Set.Icc a b) (fun x => turnF ζ j x z) := by
  have ss := Set.Icc_subset_Icc a1 b1
  have c := ((ttConvex z ⟨z1, z2⟩).2.subset ss (convex_Icc a b)).smul hj
  have d := ((ttConvex 2 ⟨le_rfl, by norm_num⟩).2.subset ss (convex_Icc a b)).smul
    (by linarith : 0 ≤ 3 * j)
  have g := h.smul (by norm_num : (0:ℝ) ≤ 1 / 2)
  have k := h'.smul (by norm_num : (0:ℝ) ≤ 3)
  have q := quad_concave (Set.Icc a b) (convex_Icc a b)
  refine ⟨convex_Icc a b, fun y hy w hw s t s0 t0 st => ?_⟩
  have c' := c.2 hy hw s0 t0 st
  have d' := d.2 hy hw s0 t0 st
  have g' := g.2 hy hw s0 t0 st
  have k' := k.2 hy hw s0 t0 st
  have q' := q.2 hy hw s0 t0 st
  simp only [smul_eq_mul] at c' d' g' k' q' ⊢
  unfold turnF fH G₁ t₁
  obtain rfl : s = 1 - t := by linarith
  linarith

/-- lower bound at the three values of `z` gives it on `[ℓ₋, u₊]` -/
theorem turn_z {ζ j x c : ℝ} (hj : 0 ≤ j) (x1 : 2 ≤ x) (x2 : x ≤ 2.651)
    (h1 : c ≤ turnF ζ j x 2.463) (h2 : c ≤ turnF ζ j x 2.52) (h3 : c ≤ turnF ζ j x 2.651) {z : ℝ}
    (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) : c ≤ turnF ζ j x z := by
  have G := g₀Concave x ⟨x1, x2⟩
  rcases le_total z 2.52 with h | h
  · have := affine_le (p := c) (q := 0) (turn_concave_z (ζ := ζ) hj x1 x2 (by norm_num) (by norm_num)
      (cSub G.1 (by norm_num : (2:ℝ) ≤ 2.463) le_rfl)) (by linarith) (by linarith) ⟨z1, h⟩
    linarith
  · have := affine_le (p := c) (q := 0) (turn_concave_z (ζ := ζ) hj x1 x2 (by norm_num) le_rfl G.2.1)
      (by linarith) (by linarith) ⟨h, z2⟩
    linarith

theorem turn_x {ζ j a b c z : ℝ} (hj : 0 ≤ j) (z1 : 2 ≤ z) (z2 : z ≤ 2.651)
    (hab : (2 ≤ a ∧ b ≤ 2.52) ∨ (2.52 ≤ a ∧ b ≤ 2.651))
    (h1 : c ≤ turnF ζ j a z) (h2 : c ≤ turnF ζ j b z) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    c ≤ turnF ζ j x z := by
  have G := g₀Concave z ⟨z1, z2⟩
  have G' := g₀Concave 2 ⟨le_rfl, by norm_num⟩
  have : ConcaveOn ℝ (Set.Icc a b) (fun x => turnF ζ j x z) := by
    rcases hab with ⟨p, q⟩ | ⟨p, q⟩
    · exact turn_concave_x hj z1 z2 p (by linarith) (cSub G.2.2.1 p q) (cSub G'.2.2.1 p q)
    · exact turn_concave_x hj z1 z2 (by linarith) q (cSub G.2.2.2 p q) (cSub G'.2.2.2 p q)
  have := affine_le (p := c) (q := 0) this (by linarith) (by linarith) hx
  linarith

/-- `x ≤ 2.58`: `ζ = 2.62`, `j = 0.084`. -/
theorem turn_low {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.58) (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) :
    0.00009 ≤ turnF 2.62 0.084 x z := by
  have j0 : (0:ℝ) ≤ 0.084 := by norm_num
  have a := turn_z j0 (by norm_num) (by norm_num) turn_a_ll.le turn_a_lP.le turn_a_lu.le z1 z2
  have b := turn_z j0 (by norm_num) (by norm_num) turn_a_Pl.le turn_a_PP.le turn_a_Pu.le z1 z2
  have c := turn_z j0 (by norm_num) (by norm_num) turn_a_ml.le turn_a_mP.le turn_a_mu.le z1 z2
  rcases le_total x 2.52 with h | h
  · exact turn_x j0 (by linarith) z2 (Or.inl ⟨by norm_num, le_rfl⟩) a b ⟨x1, h⟩
  · exact turn_x j0 (by linarith) z2 (Or.inr ⟨le_rfl, by norm_num⟩) b c ⟨h, x2⟩

/-- `x ≥ 2.58`: `ζ = P`, `j = 0.032`. -/
theorem turn_high {x z : ℝ} (x1 : 2.58 ≤ x) (x2 : x ≤ 2.651) (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) :
    0.0002 ≤ turnF 2.52 0.032 x z := by
  have j0 : (0:ℝ) ≤ 0.032 := by norm_num
  have a := turn_z j0 (by norm_num) (by norm_num) turn_b_ml.le turn_b_mP.le turn_b_mu.le z1 z2
  have b := turn_z j0 (by norm_num) le_rfl turn_b_ul.le turn_b_uP.le turn_b_uu.le z1 z2
  exact turn_x j0 (by linarith) z2 (Or.inr ⟨by norm_num, le_rfl⟩) a b ⟨x1, x2⟩

/-- The configuration of three `Q` and one `H` is positive for a suitable `j ∈ [0, 0.09]`. -/
theorem turn_QQQH {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) :
    ∃ j : ℝ, 0 ≤ j ∧ j ≤ 0.09 ∧
      0 < 3 * G₁ x + fH x z + j * (2 * Real.pi - 3 * t₁ x - tt x z) := by
  rcases le_total x 2.58 with h | h
  · refine ⟨0.084, by norm_num, by norm_num, ?_⟩
    have := turn_low x1 h z1 z2
    have := mul_nonneg kap_pos.le (sq_nonneg (z - 2.62))
    unfold turnF at *; linarith
  · refine ⟨0.032, by norm_num, by norm_num, ?_⟩
    have := turn_high h x2 z1 z2
    have := mul_nonneg kap_pos.le (sq_nonneg (z - 2.52))
    unfold turnF at *; linarith

end KeplerHand.Vol
