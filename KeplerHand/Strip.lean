module

public import KeplerHand.Strip.Edge
public import KeplerHand.Strip.Gap
public import KeplerHand.Trig.Angles

/-! Chapter 16: the diagonal motion across the strip. Exports `stripMotion : Ch9.StripMotion` and
`stripGap : Ch9.StripGap`. -/

@[expose] public section

namespace KeplerHand.Strip
open StripBern Real Ch9

/-! ### Derivatives along the diagonal -/
section path
variable {s y u : ℝ}

noncomputable def A1 (s y u : ℝ) : ℝ := ang (11/27 - s) (1/2 - y) ((1 + u) / 2)
noncomputable def A2 (s y u : ℝ) : ℝ := ang (1/2 - y) ((1 + u) / 2) (11/27 - s)
noncomputable def A3 (s y u : ℝ) : ℝ := ang ((1 + u) / 2) (11/27 - s) (1/2 - y)
noncomputable def Ed (s y u : ℝ) : ℝ := s ^ 2 * fr s y u / √(fX s y u)

theorem hs' (s σ : ℝ) : HasDerivAt (fun σ => 11/27 - (s + σ)) (-1) σ := by
  simpa using ((hasDerivAt_id σ).const_add s).const_sub (11/27)
theorem hy' (y σ : ℝ) : HasDerivAt (fun σ => 1/2 - (y + σ)) (-1) σ := by
  exact ((hasDerivAt_id σ).const_add y).const_sub (1/2)

theorem alg1 {t v T q w : ℝ} (hv : 0 < 1 - v ^ 2) (hq : 0 < q) :
    (- -1 + (T - t * v) / (1 - v ^ 2) * -1 + w * 0) / q = (1 - T - (v - t) * v) / ((1 - v ^ 2) * q) := by
  field_simp; ring
theorem alg2 {t v T q w : ℝ} (hv : 0 < 1 - t ^ 2) (hq : 0 < q) :
    (- -1 + w * 0 + (T - v * t) / (1 - t ^ 2) * -1) / q = (1 - T + (v - t) * t) / ((1 - t ^ 2) * q) := by
  field_simp; ring
theorem alg3 {t v T q : ℝ} (hv : 0 < 1 - v ^ 2) (ht : 0 < 1 - t ^ 2) (hq : 0 < q) :
    (-0 + (v - T * t) / (1 - t ^ 2) * -1 + (t - T * v) / (1 - v ^ 2) * -1) / q =
      -v * ((1 - T - (v - t) * v) / ((1 - v ^ 2) * q)) - t * ((1 - T + (v - t) * t) / ((1 - t ^ 2) * q)) := by
  field_simp; ring

theorem alg4 {S r q B J w : ℝ} (hq : 0 < q) (hB : 0 < B) (hJ : 0 < J) (hw : q ^ 2 = w * B * J) :
    (2 * S * r * q - S ^ 2 * r * (w * (B + J) / (2 * q))) / q ^ 2 =
      S * (r * (4 * B * J - S * (B + J)) / (2 * B * J * q)) := by
  have : w = q ^ 2 / (B * J) := by rw [eq_div_iff (by positivity), hw]; ring
  subst this
  field_simp; ring
theorem dA1 (σ : ℝ) (h : Box (s + σ) (y + σ) u) :
    HasDerivAt (fun σ => A1 (s + σ) (y + σ) u) (spP (s + σ) (y + σ) u) σ := by
  have := angDeriv _ _ _ _ _ _ σ (hs' s σ) (hy' y σ) (hasDerivAt_const σ ((1 + u) / 2)) (triDots h)
  exact this.congr_deriv (alg1 (v_pos h) (sqrt_pos.2 (dD_pos h)))
theorem dA2 (σ : ℝ) (h : Box (s + σ) (y + σ) u) :
    HasDerivAt (fun σ => A2 (s + σ) (y + σ) u) (spQ (s + σ) (y + σ) u) σ := by
  have := angDeriv _ _ _ _ _ _ σ (hy' y σ) (hasDerivAt_const σ ((1 + u) / 2)) (hs' s σ) (triDots h).rot
  rw [gramD_rot] at this
  exact this.congr_deriv (alg2 (t_pos h) (sqrt_pos.2 (dD_pos h)))
theorem dA3 (σ : ℝ) (h : Box (s + σ) (y + σ) u) :
    HasDerivAt (fun σ => A3 (s + σ) (y + σ) u)
      (-(1/2 - (y + σ)) * spP (s + σ) (y + σ) u - (11/27 - (s + σ)) * spQ (s + σ) (y + σ) u) σ := by
  have := angDeriv _ _ _ _ _ _ σ (hasDerivAt_const σ ((1 + u) / 2)) (hs' s σ) (hy' y σ) (triDots h).rot.rot
  rw [gramD_rot, gramD_rot] at this
  exact this.congr_deriv (alg3 (v_pos h) (t_pos h) (sqrt_pos.2 (dD_pos h)))
theorem dEd (σ : ℝ) (h : Box (s + σ) (y + σ) u) :
    HasDerivAt (fun σ => Ed (s + σ) (y + σ) u) ((s + σ) * fac (s + σ) (y + σ) u) σ := by
  have hX := fX_pos h
  have hq := sqrt_pos.2 hX
  have e1 : HasDerivAt (fun σ => s + σ) 1 σ := by simpa using (hasDerivAt_id σ).const_add s
  have e2 : HasDerivAt (fun σ => y + σ) 1 σ := by simpa using (hasDerivAt_id σ).const_add y
  have d1 : HasDerivAt (fun σ => fX (s + σ) (y + σ) u)
      ((1 - u) * ((1/2 + (y + σ)) + (1/2 + (5/54 + (s + σ))))) σ := by
    unfold fX
    refine (((e2.const_add (1/2)).const_mul (1 - u)).mul ((e1.const_add (5/54)).const_add (1/2))).congr_deriv ?_
    ring
  have d2 : HasDerivAt (fun σ => fr (s + σ) (y + σ) u) 0 σ := by
    unfold fr
    refine (((e1.const_add (5/54)).const_sub (1/2 * (1 - u))).add e2).congr_deriv ?_
    ring
  have d3 : HasDerivAt (fun σ => (s + σ) ^ 2 * fr (s + σ) (y + σ) u) (2 * (s + σ) * fr (s + σ) (y + σ) u) σ := by
    refine ((e1.pow 2).mul d2).congr_deriv ?_
    simp
  refine (d3.div (d1.sqrt hX.ne') hq.ne').congr_deriv ?_
  have hb : 0 < 1/2 + (y + σ) := by linarith [h.y0]
  have hj : 0 < 1/2 + (5/54 + (s + σ)) := by linarith [h.s0]
  exact alg4 hq hb hj (sq_sqrt hX.le)

/-- the part of the score that varies, with the clipped angles charged by `χ` -/
noncomputable def PhiF (d : SD) (χ₁ χ₂ : ℚ) (l : Bool) (s y u : ℝ) : ℝ :=
  (d.w₁ + d.s₁ * (if l then u else 0) - χ₁ * (d.g₁ - d.m₁ * (if l then u else 0))) * A1 s y u
    + (d.w₂ + d.s₂ * (if l then 0 else u) - χ₂ * (d.g₂ - d.m₂ * (if l then 0 else u))) * A2 s y u
    + d.w₃ * A3 s y u - d.A * Ed s y u
    + ((d.D₁ + d.E₁ + d.L₁ * (if l then 0 else u)) * s + (d.D₂ + d.L₂ * (if l then u else 0)) * y)
    + d.H₁ * s ^ 2

theorem dPhi_eq (d : SD) (χ₁ χ₂ : ℚ) (l : Bool) (σ : ℝ) (h : Box (s + σ) (y + σ) u) :
    HasDerivAt (fun σ => PhiF d χ₁ χ₂ l (s + σ) (y + σ) u) (dPhi d χ₁ χ₂ l (s + σ) (y + σ) u) σ := by
  have e1 : HasDerivAt (fun σ => s + σ) 1 σ := by simpa using (hasDerivAt_id σ).const_add s
  have e2 : HasDerivAt (fun σ => y + σ) 1 σ := by simpa using (hasDerivAt_id σ).const_add y
  unfold PhiF
  refine ((((((dA1 σ h).const_mul _).add ((dA2 σ h).const_mul _)).add ((dA3 σ h).const_mul _)).sub
    ((dEd σ h).const_mul _)).add ((e1.const_mul _).add (e2.const_mul _))).add
      ((e1.pow 2).const_mul _) |>.congr_deriv ?_
  unfold dPhi
  push_cast
  ring

noncomputable def clip (α : ℝ) : ℝ := min Ggap (pos (α - Astar))
theorem clip_lip {α β : ℝ} (h : α ≤ β) : clip β - clip α ≤ β - α := by
  unfold clip pos
  rcases min_cases Ggap (max (β - Astar) 0) with ⟨a, _⟩ | ⟨a, _⟩ <;>
  rcases min_cases Ggap (max (α - Astar) 0) with ⟨b, _⟩ | ⟨b, _⟩ <;>
  rcases max_cases (β - Astar) 0 with ⟨c, _⟩ | ⟨c, _⟩ <;>
  rcases max_cases (α - Astar) 0 with ⟨d, _⟩ | ⟨d, _⟩ <;> linarith
theorem clip_hi {α : ℝ} (h : Astar + Ggap ≤ α) : clip α = Ggap := by
  unfold clip pos; exact min_eq_left (le_max_of_le_left (by linarith))
theorem clip_lo {α : ℝ} (h : α ≤ Astar) : clip α = 0 := by
  unfold clip pos; rw [max_eq_right (by linarith), min_eq_right Ggap_pos.le]

variable (a b c : Lab) (hf : IsFace a b c) (l : Bool)
include hf

/-- the score, up to a constant -/
noncomputable def Psi (d : SD) (l : Bool) (s y u : ℝ) : ℝ :=
  PhiF d 0 0 l s y u - (d.g₁ - d.m₁ * (if l then u else 0)) * clip (A1 s y u)
    - (d.g₂ - d.m₂ * (if l then 0 else u)) * clip (A2 s y u)

theorem psi_mono {p q : ℝ} (hpq : p ≤ q) (hB : ∀ σ, p ≤ σ → σ ≤ q → Box (s + σ) (y + σ) u) :
    Psi (sd a b c) l (s + p) (y + p) u ≤ Psi (sd a b c) l (s + q) (y + q) u := by
  -- monotone angles
  have m1 : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → A1 (s + p') (y + p') u ≤ A1 (s + q') (y + q') u :=
    fun p' q' h1 h2 h3 => mono_of (f := fun σ => A1 (s + σ) (y + σ) u) h2
      (fun σ a b => dA1 σ (hB σ (by linarith) (by linarith)))
      (fun σ a b => have k := hB σ (by linarith) (by linarith); (lowP_nn k).trans (P_lo k))
  have m2 : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → A2 (s + p') (y + p') u ≤ A2 (s + q') (y + q') u :=
    fun p' q' h1 h2 h3 => mono_of (f := fun σ => A2 (s + σ) (y + σ) u) h2
      (fun σ a b => dA2 σ (hB σ (by linarith) (by linarith)))
      (fun σ a b => have k := hB σ (by linarith) (by linarith); (lowQ_nn k).trans (Q_lo k))
  have sg := signs a b c
  dsimp only at sg
  have R := fun (l : Bool) (s y : ℝ) (h : Box s y u) => deriv_rows a b c hf l h
  generalize sd a b c = d at *
  obtain ⟨-, -, -, g4, g5, -, g7, g8⟩ := sg
  have ub := hB p le_rfl hpq
  have G4 : (0:ℝ) ≤ d.m₁ := by exact_mod_cast g4
  have G5 : (0:ℝ) ≤ d.m₂ := by exact_mod_cast g5
  have G7 : (26/100 * d.m₁ : ℝ) ≤ d.g₁ := by
    have : ((26/100 * d.m₁ : ℚ) : ℝ) ≤ d.g₁ := by exact_mod_cast g7
    push_cast at this; exact this
  have G8 : (26/100 * d.m₂ : ℝ) ≤ d.g₂ := by
    have : ((26/100 * d.m₂ : ℚ) : ℝ) ≤ d.g₂ := by exact_mod_cast g8
    push_cast at this; exact this
  have c1 : 0 ≤ (d.g₁ - d.m₁ * (if l then u else 0) : ℝ) := by
    split_ifs <;> nlinarith [ub.u0, ub.u1]
  have c2 : 0 ≤ (d.g₂ - d.m₂ * (if l then 0 else u) : ℝ) := by
    split_ifs <;> nlinarith [ub.u0, ub.u1]
  -- the three charges on a subinterval
  have row : ∀ (χ₁ χ₂ : ℚ) p' q', p ≤ p' → p' ≤ q' → q' ≤ q →
      (∀ σ, p' ≤ σ → σ ≤ q' → (χ₁ = 1 ∧ χ₂ = 1 ∧ 1000/408 * ((s + σ) + 137/1000 * u) ≤ y + σ) ∨
        (χ₁ = 0 ∧ χ₂ = 1 ∧ 63/100 * (5/54 + (s + σ)) - 74/1000 ≤ y + σ) ∨ (χ₁ = 0 ∧ χ₂ = 0)) →
      PhiF d χ₁ χ₂ l (s + p') (y + p') u ≤ PhiF d χ₁ χ₂ l (s + q') (y + q') u :=
    fun χ₁ χ₂ p' q' h1 h2 h3 hr => mono_of (f := fun σ => PhiF d χ₁ χ₂ l (s + σ) (y + σ) u) h2
      (fun σ a b => dPhi_eq d χ₁ χ₂ l σ (hB σ (by linarith) (by linarith)))
      (fun σ a b => R l _ _ (hB σ (by linarith) (by linarith)) χ₁ χ₂ (hr σ a b))
  have split : ∀ (χ₁ χ₂ : ℚ) (S Z : ℝ), PhiF d χ₁ χ₂ l S Z u = PhiF d 0 0 l S Z u
      - χ₁ * ((d.g₁ - d.m₁ * (if l then u else 0)) * A1 S Z u)
      - χ₂ * ((d.g₂ - d.m₂ * (if l then 0 else u)) * A2 S Z u) := by
    intro χ₁ χ₂ S Z; unfold PhiF; push_cast; ring
  -- (A) both charged
  have sA : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → A1 (s + q') (y + q') u ≤ Astar + Ggap →
      Psi d l (s + p') (y + p') u ≤ Psi d l (s + q') (y + q') u := by
    intro p' q' h1 h2 h3 h4
    have := row 1 1 p' q' h1 h2 h3 fun σ a b => Or.inl ⟨rfl, rfl,
      row1 (hB σ (by linarith) (by linarith)) ((m1 σ q' (by linarith) b h3).trans h4)⟩
    rw [split 1 1, split 1 1] at this
    have k1 := mul_le_mul_of_nonneg_left (clip_lip (m1 p' q' h1 h2 h3)) c1
    have k2 := mul_le_mul_of_nonneg_left (clip_lip (m2 p' q' h1 h2 h3)) c2
    push_cast at this
    unfold Psi; linarith
  -- (B1) only the second
  have sB1 : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → Astar + Ggap ≤ A1 (s + p') (y + p') u →
      Astar ≤ A2 (s + p') (y + p') u →
      Psi d l (s + p') (y + p') u ≤ Psi d l (s + q') (y + q') u := by
    intro p' q' h1 h2 h3 h4 h5
    have := row 0 1 p' q' h1 h2 h3 fun σ a b => Or.inr (Or.inl ⟨rfl, rfl,
      row2 (hB σ (by linarith) (by linarith)) (h5.trans (m2 p' σ h1 a (by linarith)))⟩)
    rw [split 0 1, split 0 1] at this
    have k2 := mul_le_mul_of_nonneg_left (clip_lip (m2 p' q' h1 h2 h3)) c2
    push_cast at this
    unfold Psi
    rw [clip_hi h4, clip_hi (h4.trans (m1 p' q' h1 h2 h3))]; linarith
  -- (B2) neither
  have sB2 : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → Astar + Ggap ≤ A1 (s + p') (y + p') u →
      A2 (s + q') (y + q') u ≤ Astar →
      Psi d l (s + p') (y + p') u ≤ Psi d l (s + q') (y + q') u := by
    intro p' q' h1 h2 h3 h4 h5
    have := row 0 0 p' q' h1 h2 h3 fun σ a b => Or.inr (Or.inr ⟨rfl, rfl⟩)
    unfold Psi
    rw [clip_hi h4, clip_hi (h4.trans (m1 p' q' h1 h2 h3)), clip_lo h5,
      clip_lo ((m2 p' q' h1 h2 h3).trans h5)]; linarith
  have sB : ∀ p' q', p ≤ p' → p' ≤ q' → q' ≤ q → Astar + Ggap ≤ A1 (s + p') (y + p') u →
      Psi d l (s + p') (y + p') u ≤ Psi d l (s + q') (y + q') u := by
    intro p' q' h1 h2 h3 h4
    rcases le_total Astar (A2 (s + p') (y + p') u) with g | g
    · exact sB1 p' q' h1 h2 h3 h4 g
    rcases le_total (A2 (s + q') (y + q') u) Astar with g' | g'
    · exact sB2 p' q' h1 h2 h3 h4 g'
    obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Icc h2
      (f := fun σ => A2 (s + σ) (y + σ) u) (fun σ hσ => (dA2 σ (hB σ (by linarith [hσ.1])
        (by linarith [hσ.2]))).continuousAt.continuousWithinAt) ⟨g, g'⟩
    dsimp only at hr
    exact (sB2 p' r h1 r1 (by linarith) h4 hr.le).trans
      (sB1 r q' (by linarith) r2 h3 (h4.trans (m1 p' r h1 r1 (by linarith))) hr.ge)
  rcases le_total (A1 (s + q) (y + q) u) (Astar + Ggap) with g | g
  · exact sA p q le_rfl hpq le_rfl g
  rcases le_total (Astar + Ggap) (A1 (s + p) (y + p) u) with g' | g'
  · exact sB p q le_rfl hpq le_rfl g'
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Icc hpq
    (f := fun σ => A1 (s + σ) (y + σ) u) (fun σ hσ => (dA1 σ (hB σ hσ.1 hσ.2)).continuousAt.continuousWithinAt)
    ⟨g', g⟩
  dsimp only at hr
  exact (sA p r le_rfl r1 r2 hr.le).trans (sB r q r1 r2 le_rfl hr.ge)
end path

/-! ### The score of formula (3) -/

theorem score_form (a b c : Lab) (l : Bool) (u : ℝ) : ∃ C : ℝ, ∀ s y : ℝ, Box s y u →
    score (face a b c) (sqDots (5/54 + s) y u) (if l then sqLift u else sqLift' u) =
      C + Psi (sd a b c) l s y u := by
  have M := face_matches a b c
  generalize face a b c = F at *
  generalize sd a b c = d at *
  refine ⟨F.c - (d.w₁ + d.s₁ * (if l then u else 0) + (d.w₂ + d.s₂ * (if l then 0 else u)) + d.w₃) * Astar
    + (F.P 0 * (if l then u else 0) + F.P 1 * (if l then 0 else u))
    + 5/54 * (d.D₁ + d.L₁ * (if l then 0 else u))
    + trans F (sqDots 0 0 u) (if l then sqLift u else sqLift' u) 2, fun s y h => ?_⟩
  have p1 : pos (0.5 - (0.5 - (5/54 + s)) - 5/54) = s := by
    unfold pos; rw [max_eq_left] <;> linarith [h.s0]
  have p1' : pos (0.5 - (0.5 - (5/54 + s))) = 5/54 + s := by
    unfold pos; rw [max_eq_left] <;> linarith [h.s0]
  have p1'' : pos (0.5 - (5/54 + s) - 0.5) = 0 := by
    unfold pos; rw [max_eq_right]; linarith [h.s0]
  have p2 : pos (0.5 - (0.5 - y) - 5/54) = 0 := by
    unfold pos; rw [max_eq_right]; linarith [h.y1]
  have p2' : pos (0.5 - (0.5 - y)) = y := by
    unfold pos; rw [max_eq_left] <;> linarith [h.y0]
  have p2'' : pos (0.5 - y - 0.5) = 0 := by
    unfold pos; rw [max_eq_right]; linarith [h.y0]
  have p3 : pos (0.5 - (1 + u) / 2 - 5/54) = 0 := by
    unfold pos; rw [max_eq_right]; linarith [h.u0]
  have a1 : ang (0.5 - (5/54 + s)) (0.5 - y) ((1 + u) / 2) = A1 s y u := by
    unfold A1; congr 1 <;> norm_num <;> ring
  have a2 : ang (0.5 - y) ((1 + u) / 2) (0.5 - (5/54 + s)) = A2 s y u := by
    unfold A2; congr 1 <;> norm_num <;> ring
  have a3 : ang ((1 + u) / 2) (0.5 - (5/54 + s)) (0.5 - y) = A3 s y u := by
    unfold A3; congr 1 <;> norm_num <;> ring
  have ed : s ^ 2 * (1 + (0.5 - (5/54 + s)) - (0.5 - y) - (1 + u) / 2) /
      √(2 * ((1 - (0.5 - (5/54 + s))) * (1 - (0.5 - y)) * (1 - (1 + u) / 2))) = Ed s y u := by
    unfold Ed fr fX; congr 2 <;> norm_num <;> ring
  have k3 : min Ggap (pos (A3 s y u - Astar)) = 0 := clip_lo (ang3_le h)
  have e10 : (1 : Fin 3) + 1 = 2 := rfl
  have e11 : (1 : Fin 3) + 2 = 0 := rfl
  have e20 : (2 : Fin 3) + 1 = 0 := rfl
  have e21 : (2 : Fin 3) + 2 = 1 := rfl
  cases l <;>
  · simp only [score, scoreWith, Fin.sum_univ_three, del, edgeT, Ch9.trans, sqDots, sqLift, sqLift', zero_add,
      e10, e11, e20, e21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true,
      ite_false, ite_true, a1, a2, a3, p1, p1', p1'', p2, p2', p2'', p3, ed, k3, M.w₁, M.w₂, M.w₃, M.s₁, M.s₂, M.g₁,
      M.g₂, M.m₁, M.m₂, M.A, M.D₁, M.E₁, M.H₁, M.L₁, M.D₂, M.L₂, Psi, PhiF, clip]
    push_cast
    ring

theorem motion (a b c : Lab) (l : Bool) (x y u e : ℝ) (hf : IsFace a b c) (hu : 0 ≤ u) (hu' : u ≤ 0.26)
    (hx : x ≤ 0.707) (hy : y ≤ 5/54) (he : 0 ≤ e) (hex : e ≤ x - 5/54) (hey : e ≤ y) :
    score (face a b c) (sqDots (x - e) (y - e) u) (if l then sqLift u else sqLift' u) ≤
      score (face a b c) (sqDots x y u) (if l then sqLift u else sqLift' u) := by
  obtain ⟨C, hC⟩ := score_form a b c l u
  have hB : ∀ σ, 0 ≤ σ → σ ≤ e → Box (x - e - 5/54 + σ) (y - e + σ) u := fun σ h1 h2 =>
    ⟨by linarith, by norm_num at hx ⊢; linarith, by linarith, by linarith, hu, by norm_num at hu' ⊢; linarith⟩
  have h0 := hB 0 le_rfl he
  have h1 := hB e he le_rfl
  have := psi_mono a b c hf l he hB
  have r0 := hC _ _ h0
  have r1 := hC _ _ h1
  rw [show 5/54 + (x - e - 5/54 + 0) = x - e by ring, show y - e + 0 = y - e by ring] at r0
  rw [show 5/54 + (x - e - 5/54 + e) = x by ring, show y - e + e = y by ring] at r1
  rw [r0, r1]
  simp only [add_zero, sub_add_cancel] at this ⊢
  linarith

theorem stripMotion : StripMotion := fun a b c x y u e hf hu hu' hx hy he hex hey =>
  ⟨motion a b c true x y u e hf hu hu' hx hy he hex hey, motion a b c false x y u e hf hu hu' hx hy he hex hey⟩

end KeplerHand.Strip
