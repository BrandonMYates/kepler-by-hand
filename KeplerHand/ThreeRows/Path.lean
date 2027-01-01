module

public import KeplerHand.ThreeRows.Table

/-! Chapter 10: the lower bound for `-ρ r`, and the derivative along the motion `p ↦ x p`. -/

@[expose] public section

open Real Set
namespace KeplerHand.ThreeRows

/-- Chapter 10, Section 2, second lemma, multiplied by `Q - 1`. -/
theorem slope_bound {p b c ρ : ℝ} (hb : 1 / 2 ≤ b) (hc : 1 / 2 ≤ c) (hp : 16 / 27 ≤ p)
    (hp' : p ≤ 1.207) (hq : b + c ≤ 2.714 - p) (hρ : 0 ≤ ρ)
    (h : ρ ^ 2 * (2 * (p * b * c)) + (b + c - p) ^ 2 = 2 * (2 - p) * (b * c)) :
    LL p (b + c) ≤ (1.714 - p) * (ρ * (p - (b + c))) := by
  have hbc : 1 / 4 ≤ b * c := by nlinarith
  have h1 : p * ρ ^ 2 ≤ 2 - p := by
    by_contra hh; push Not at hh
    nlinarith [mul_pos (sub_pos.2 hh) (by linarith : 0 < b * c), sq_nonneg (b + c - p)]
  have hp0 : 0 < p := by linarith
  have hH2 : ρ ≤ 2.25 - 1.19 * p := by
    refine le_of_sq_le_sq ?_ (by linarith)
    refine le_of_mul_le_mul_left (h1.trans ?_) hp0
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp'),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp')) (sub_nonneg.2 hp')]
  set q := b + c with hqdef
  have hq1 : 1 ≤ q := by linarith
  have hQp : 0 < 2.714 - 2 * p := by linarith
  unfold LL
  rcases le_total p 1 with h1p | h1p
  · have hH1 : ρ ≤ 2.35 - 1.35 * p := by
      refine le_of_sq_le_sq ?_ (by linarith)
      refine le_of_mul_le_mul_left (h1.trans ?_) hp0
      nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h1p),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h1p)) (sub_nonneg.2 h1p)]
    have a1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 h1p)) (sub_nonneg.2 hH1)
    have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hQp.le) (sub_nonneg.2 hH2)
    nlinarith
  · rcases le_total p q with hpq | hpq
    · have a1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1.714 - p) (sub_nonneg.2 hpq))
        (sub_nonneg.2 hH2)
      have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 h1p))
        (by linarith : (0:ℝ) ≤ 0.16 * p - 0.1)
      nlinarith
    · have hlow : 3 - 2 * p ≤ ρ ^ 2 := by
        have e1 : (q - p) ^ 2 ≤ (p - 1) ^ 2 := by nlinarith
        have e2 : (p - 1) ^ 2 ≤ 4 * (b * c) * (p - 1) ^ 2 := by nlinarith [sq_nonneg (p - 1)]
        by_contra hh; push Not at hh
        have : 0 < (2 * (p * b * c)) * (3 - 2 * p - ρ ^ 2) :=
          mul_pos (by nlinarith) (by linarith)
        nlinarith
      have hH1 : 2.35 - 1.35 * p ≤ ρ := by
        refine le_of_sq_le_sq ?_ hρ
        refine le_trans ?_ hlow
        nlinarith
      have a1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1.714 - p) (sub_nonneg.2 hpq))
        (sub_nonneg.2 hH1)
      have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hQp.le)
        (by linarith : (0:ℝ) ≤ 0.16 * p - 0.1)
      nlinarith

/-- One corner along the motion, with the clipped angle already compared. -/
noncomputable def Psi (K a d e f P r N m x : ℝ) : ℝ :=
  K * arctan (r / √(N - x * m)) - a * max (x * P - 16/27) 0 ^ 2 * (r / √(x * m))
    + (d * (x * P - 1/2) + e * max (x * P - 16/27) 0 + f * max (x * P - 16/27) 0 ^ 2)

noncomputable def Psi' (K a d e f P r N m x : ℝ) : ℝ :=
  K * (r * m / (2 * √(N - x * m) * (N - x * m + r ^ 2)))
    - a * (2 * max (x * P - 16/27) 0 * P * r / √(x * m)
        - max (x * P - 16/27) 0 ^ 2 * r / (2 * x * √(x * m)))
    + (d * P + (if 16/27 < x * P then e else 0) * P + f * (2 * max (x * P - 16/27) 0 * P))

theorem hasDeriv_y {P x : ℝ} (hP : 0 < P) :
    HasDerivWithinAt (fun x => max (x * P - 16/27) 0) (if 16/27 < x * P then P else 0) (Iic x) x := by
  have hl : HasDerivAt (fun x : ℝ => x * P - 16/27) P x := by
    simpa using ((hasDerivAt_id x).mul_const P).sub_const (16/27)
  split_ifs with h
  · refine (hl.congr_of_eventuallyEq ?_).hasDerivWithinAt
    have : ∀ᶠ y in nhds x, 16/27 < y * P :=
      (continuous_id.mul continuous_const).continuousAt.eventually_const_lt h
    filter_upwards [this] with y hy
    exact max_eq_left (by linarith)
  · push Not at h
    refine (hasDerivWithinAt_const x (Iic x) (0:ℝ)).congr ?_ ?_
    · intro y hy
      have : y * P ≤ x * P := mul_le_mul_of_nonneg_right hy hP.le
      exact max_eq_right (by linarith)
    · exact max_eq_right (by linarith)

theorem hasDeriv_Psi {K a d e f P r N m x : ℝ} (hP : 0 < P) (hm : 0 < m) (hx : 0 < x)
    (hN : 0 < N - x * m) :
    HasDerivWithinAt (Psi K a d e f P r N m) (Psi' K a d e f P r N m x) (Iic x) x := by
  have hy := hasDeriv_y (x := x) hP
  have hφ : 0 < √(N - x * m) := sqrt_pos.2 hN
  have hxm : 0 < x * m := by positivity
  have hS : 0 < √(x * m) := sqrt_pos.2 hxm
  have h1 : HasDerivAt (fun x : ℝ => N - x * m) (-m) x := by
    simpa using ((hasDerivAt_id x).mul_const m).const_sub N
  have h2 : HasDerivAt (fun x : ℝ => x * m) m x := by
    simpa using (hasDerivAt_id x).mul_const m
  have h3 := ((((h1.sqrt hN.ne').inv hφ.ne').const_mul r).arctan).const_mul K
  have h4 := ((h2.sqrt hxm.ne').inv hS.ne').const_mul r
  have h5 := ((hy.pow 2).const_mul a).mul h4.hasDerivWithinAt
  have hl : HasDerivAt (fun x : ℝ => d * (x * P - 1/2)) (d * P) x := by
    simpa only [id, one_mul] using (((hasDerivAt_id x).mul_const P).sub_const (1/2)).const_mul d
  have h6 := (hl.hasDerivWithinAt (s := Iic x)).add (hy.const_mul e) |>.add ((hy.pow 2).const_mul f)
  have h7 := (h3.hasDerivWithinAt (s := Iic x)).sub h5 |>.add h6
  refine (h7.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
  · have q1 : √(N - x * m) ^ 2 = N - x * m := sq_sqrt hN.le
    have q2 : √(x * m) ^ 2 = x * m := sq_sqrt hxm.le
    have hz : max (x * P - 16/27) 0 * (if 16/27 < x * P then P else 0)
        = max (x * P - 16/27) 0 * P := by
      split_ifs with h
      · rfl
      · rw [max_eq_right (by linarith)]; ring
    have hz2 : e * (if 16/27 < x * P then P else 0) = (if 16/27 < x * P then e else 0) * P := by
      split_ifs <;> ring
    have t1 : 1 / (1 + (r * (√(N - x * m))⁻¹) ^ 2) * (r * (-(-m / (2 * √(N - x * m))) / √(N - x * m) ^ 2))
        = r * m / (2 * √(N - x * m) * (N - x * m + r ^ 2)) := by
      have : 0 < N - x * m + r ^ 2 := by positivity
      rw [← q1] at this ⊢
      rw [sqrt_sq hφ.le]
      field_simp
    have t2 : r * (-(m / (2 * √(x * m))) / √(x * m) ^ 2) = - r / (2 * x * √(x * m)) := by
      rw [q2]; field_simp
    unfold Psi'
    simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at *
    rw [t1, t2, hz2]
    generalize max (x * P - 16/27) 0 = y at *
    generalize (if 16/27 < x * P then P else 0) = y' at *
    linear_combination (-2 * a * r * (√(x * m))⁻¹ + 2 * f) * hz
  · exact Filter.Eventually.of_forall fun y => by simp [Psi, div_eq_mul_inv]
  · simp [Psi, div_eq_mul_inv]

theorem cont_Psi {K a d e f P r N m : ℝ} {s : Set ℝ} (hm : 0 < m)
    (hs : ∀ x ∈ s, 0 < x ∧ 0 < N - x * m) : ContinuousOn (Psi K a d e f P r N m) s := by
  unfold Psi
  have h1 : ∀ x ∈ s, √(N - x * m) ≠ 0 := fun x hx => (sqrt_pos.2 (hs x hx).2).ne'
  have h2 : ∀ x ∈ s, √(x * m) ≠ 0 := fun x hx => (sqrt_pos.2 (mul_pos (hs x hx).1 hm)).ne'
  have c1 : ContinuousOn (fun x => arctan (r / √(N - x * m))) s :=
    continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) h1)
  have c2 : ContinuousOn (fun x => r / √(x * m)) s :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h2
  have c0 : ContinuousOn (fun x : ℝ => max (x * P - 16/27) 0) s :=
    (((continuous_id.mul continuous_const).sub continuous_const).max continuous_const).continuousOn
  have c5 : ContinuousOn (fun x : ℝ => x * P - 1/2) s :=
    ((continuous_id.mul continuous_const).sub continuous_const).continuousOn
  exact ((continuousOn_const.mul c1).sub ((continuousOn_const.mul (c0.pow 2)).mul c2)).add
    (((continuousOn_const.mul c5).add (continuousOn_const.mul c0)).add
      (continuousOn_const.mul (c0.pow 2)))

/-- Monotonicity from left derivatives. -/
theorem mono_of_left {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Iic x) x) (h0 : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have hneg : ContinuousOn (fun s => -f (-s)) (Icc (-b) (-a)) := by
    refine (hf.comp (by fun_prop : ContinuousOn (fun s : ℝ => -s) _) ?_).neg
    intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun s => f (-s))
    (f' := fun s => -f' (-s)) (B := fun _ => f b) (B' := fun _ => 0) (a := -b) (b := -a)
    (by simpa using hneg.neg) ?_ (by simp) continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) ?_ (x := -a) ⟨by linarith, le_rfl⟩
  · simpa using this
  · intro s hs
    have h1 := hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici s) s :=
      (hasDerivAt_neg s).hasDerivWithinAt
    have h3 := HasDerivWithinAt.comp s h1 h2 (fun y hy => neg_le_neg (mem_Ici.1 hy))
    simpa [Function.comp_def] using h3
  · intro s hs
    have := h0 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith

/-- The derivative in the notation of Chapter 10: `x² φ Ψ' = T(F)` up to the `λ` terms. -/
theorem Psi'_ge {K a l L d e f P b c x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hP : 1/2 ≤ x * P) (hb : 1/2 ≤ x * b) (hc : 1/2 ≤ x * c)
    (hP' : x * P ≤ 1.207) (hs : x * b + x * c ≤ 2.714 - x * P)
    (hN : 0 < 2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) :
    TT K a l L d (if 16/27 < x * P then e else 0) f
        (x * √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))))
        (x * P) (x * b + x * c) (x * P * (x * b + x * c - x * P) / (2 * (2 - x * P)))
        (max (x * P-16/27) 0 * (2*(x * P) - max (x * P-16/27) 0/2) *
          (LL (x * P) (x * b + x * c) / (1.714 - x * P)))
      + l * (x * b + x * c - 1) - L * (x * P - 1/2) ≤
    x ^ 2 * √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) *
      Psi' K a d e f P (b + c - P) (2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2)
        (2 * (P * b * c)) x := by
  have P0 : 0 < P := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have b0 : 0 < b := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have c0 : 0 < c := (mul_pos_iff_of_pos_left hx).1 (by linarith)
  have hm : 0 < 2 * (P * b * c) := by positivity
  have hxm : 0 < x * (2 * (P * b * c)) := by positivity
  have hS := sqrt_pos.2 hxm
  have qS := sq_sqrt hxm.le
  have hφ := sqrt_pos.2 hN
  have qφ := sq_sqrt hN.le
  have hsl : 0 < max (x * P-16/27) 0 → LL (x * P) (x * b + x * c) / (1.714 - x * P) ≤
      √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) /
        √(x * (2 * (P * b * c))) * (x * P - (x * b + x * c)) := by
    intro h
    have h' : 16/27 ≤ x * P := by
      by_contra hh; push Not at hh
      rw [max_eq_right (by linarith)] at h; exact lt_irrefl _ h
    rw [div_le_iff₀ (by linarith), mul_comm _ (1.714 - x * P)]
    refine slope_bound hb hc h' hP' hs (by positivity) ?_
    rw [div_pow, qφ, qS]
    field_simp
    ring
  have key : x ^ 2 * √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) *
      ((b + c - P) * (2 * (P * b * c)) / (2 * √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) *
        (2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c)) + (b + c - P)^2)))
      = x * P * (x * b + x * c - x * P) / (2 * (2 - x * P)) := by
    have e1 : 2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c)) + (b + c - P)^2
        = 2 * (2 - x * P) * (b * c) := by ring
    have : 0 < 2 - x * P := by linarith
    rw [e1]
    generalize √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) = φ at *
    have hbc : 0 < b * c := by positivity
    field_simp
  have key2 : ∀ y : ℝ, x ^ 2 * √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) *
      (2 * y * P * (b + c - P) / √(x * (2 * (P * b * c))) - y ^ 2 * (b + c - P) / (2 * x * √(x * (2 * (P * b * c)))))
      = - (y * (2 * (x * P) - y / 2) * (√(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) /
        √(x * (2 * (P * b * c))) * (x * P - (x * b + x * c)))) := by
    intro y
    generalize √(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) = φ at *
    generalize √(x * (2 * (P * b * c))) = S at *
    field_simp; ring
  have hy0 : 0 ≤ max (x * P-16/27) 0 := le_max_right _ _
  have hyp : max (x * P-16/27) 0 ≤ x * P := max_le (by linarith) (by linarith)
  have hE : max (x * P-16/27) 0 * (2*(x * P) - max (x * P-16/27) 0/2) *
          (LL (x * P) (x * b + x * c) / (1.714 - x * P)) ≤
      max (x * P-16/27) 0 * (2*(x * P) - max (x * P-16/27) 0/2) *
      (√(2 * (P * b + b * c + c * P) - P^2 - b^2 - c^2 - x * (2 * (P * b * c))) /
        √(x * (2 * (P * b * c))) * (x * P - (x * b + x * c))) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (hsl h) (mul_nonneg hy0 (by linarith))
  have hE' := mul_le_mul_of_nonneg_left hE ha
  have k2 := key2 (max (x * P-16/27) 0)
  unfold TT Psi'
  generalize max (x * P-16/27) 0 = y at *
  generalize (if 16/27 < x * P then e else 0) = e' at *
  linarith [congrArg (K * ·) key, congrArg (a * ·) k2]

end KeplerHand.ThreeRows
