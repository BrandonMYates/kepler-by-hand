module

public import KeplerHand.VolGap.Star

/-! Chapter 23, Section 2, Lemma "gap": the pyramids (type 3), and the lemma. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

theorem gapLfun_one {x : ℝ} (hx : x ≤ 1.26) : Lfun x = 1 * ((1.26 - x) / 0.26) := by
  unfold Lfun; rw [max_eq_left (div_nonneg (by linarith) (by norm_num))]; ring
theorem Lfun_zero {x : ℝ} (hx : 1.26 ≤ x) : Lfun x = 0 * ((1.26 - x) / 0.26) := by
  unfold Lfun; rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]; ring

theorem sideP_eq_sideA {r α : ℝ} (m : ℝ) (hr : 0 < r) (hc : 0 < cos α) :
    sideP (m * ((1.26 - r * sin α) / 0.26)) r (r * sin α) = sideA m r (√(2 - r ^ 2)) α := by
  have h : √(r ^ 2 - (r * sin α) ^ 2) = r * cos α := by
    rw [show r ^ 2 - (r * sin α) ^ 2 = (r * cos α) ^ 2 by rw [mul_pow, mul_pow, cos_sq']; ring]
    exact sqrt_sq (by positivity)
  unfold sideP gapOmega gapAng sideA
  rw [h]; ring

theorem two_sub_pos {r : ℝ} (h0 : 0 < r) (hr : r < √2) : r ^ 2 < 2 := by
  rw [← sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; gcongr

/-- Concavity in the angle: `p_x` lies above the smaller of its values at two sides. -/
theorem sideP_ge_min {r a b x m v : ℝ} (h0 : 0 < r) (hr : r < √2) (ha : 1 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hbr : b < r) (hb : 4 ≤ r ^ 2 * (4 - b ^ 2)) (hm : m = 0 ∨ m = 1 ∧ b ≤ 1.26)
    (va : v ≤ sideP (m * ((1.26 - a) / 0.26)) r a) (vb : v ≤ sideP (m * ((1.26 - b) / 0.26)) r b) :
    v ≤ sideP (m * ((1.26 - x) / 0.26)) r x := by
  have h2 := two_sub_pos h0 hr
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have key : ∀ y, a ≤ y → y ≤ b → r * sin (arcsin (y / r)) = y ∧ 0 < cos (arcsin (y / r)) := by
    intro y h1 h3
    have h4 : y / r < 1 := by rw [div_lt_one h0]; linarith
    have h5 : 0 < y / r := div_pos (by linarith) h0
    refine ⟨by rw [sin_arcsin (by linarith) h4.le]; field_simp, ?_⟩
    rw [cos_arcsin]; exact sqrt_pos.2 (by nlinarith)
  have hD : ConcaveOn ℝ (Set.Icc (arcsin (a / r)) (arcsin (b / r))) (sideA m r (√(2 - r ^ 2))) := by
    refine sideA_concave kb h0 H0 (sq_sqrt (by linarith)) (convex_Icc _ _) ?_
    intro α hα
    have k1 := key a le_rfl (hax.trans hxb)
    have k2 := key b (hax.trans hxb) le_rfl
    have l1 : -(π / 2) ≤ α := (neg_pi_div_two_le_arcsin _).trans hα.1
    have l2 : α < π / 2 := by
      refine lt_of_le_of_lt hα.2 (arcsin_lt_pi_div_two.2 ?_)
      rw [div_lt_one h0]; exact hbr
    have s1 : a ≤ r * sin α := by
      rw [← k1.1]; gcongr
      exact sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) l2.le hα.1
    have s2 : r * sin α ≤ b := by
      rw [← k2.1]; gcongr
      exact sin_le_sin_of_le_of_le_pi_div_two l1 (arcsin_le_pi_div_two _) hα.2
    refine ⟨ha.trans s1, cos_pos_of_mem_Ioo ⟨?_, l2⟩, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ hα.1
      have : 0 < arcsin (a / r) := arcsin_pos.2 (div_pos (by linarith) h0)
      linarith [pi_pos]
    · refine hb.trans ?_
      gcongr
      linarith
    · exact hm.imp id fun h => ⟨h.1, s2.trans h.2⟩
  have e : ∀ y, a ≤ y → y ≤ b →
      sideP (m * ((1.26 - y) / 0.26)) r y = sideA m r (√(2 - r ^ 2)) (arcsin (y / r)) := by
    intro y h1 h3
    have := key y h1 h3
    rw [← sideP_eq_sideA m h0 this.2, this.1]
  have mono : ∀ y z : ℝ, y ≤ z → arcsin (y / r) ≤ arcsin (z / r) := fun y z h =>
    monotone_arcsin (by gcongr)
  rw [e x hax hxb]
  rw [e a le_rfl (hax.trans hxb)] at va
  rw [e b (hax.trans hxb) le_rfl] at vb
  have hab := mono _ _ (hax.trans hxb)
  exact (le_min va vb).trans (hD.min_le_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ⟨mono _ _ hax, mono _ _ hxb⟩)

/-! ### Angles of the base -/

theorem angle_aux {r α β γ c : ℝ} (h0 : 0 < r) (hc0 : 0 < c)
    (hα : 0 < α) (hα' : α < π / 2) (hβ : 0 < β) (hβ' : β < π / 2) (hγ : 0 < γ)
    (hs : α + β + γ = π) (h2 : r ^ 2 ≤ 2 * c ^ 2) (h1 : c ≤ r * sin α) (h3 : c ≤ r * sin β) :
    (r * sin γ) ^ 2 * r ^ 2 ≤ 4 * c ^ 2 * (r ^ 2 - c ^ 2) := by
  have hcr : c ≤ r := h1.trans (by nlinarith [sin_le_one α])
  have hq1 : c / r ≤ 1 := by rwa [div_le_one h0]
  have hq0 : 0 < c / r := by positivity
  set b := arcsin (c / r) with hb
  have b0 : 0 < b := arcsin_pos.2 hq0
  have b1 : b ≤ π / 2 := arcsin_le_pi_div_two _
  have hsb : sin b = c / r := sin_arcsin (by linarith) hq1
  have ba : b ≤ α := by
    rw [hb]; refine arcsin_le_iff_le_sin' ⟨by linarith, hα'⟩ |>.2 ?_
    rw [div_le_iff₀ h0]; linarith
  have bb : b ≤ β := by
    rw [hb]; refine arcsin_le_iff_le_sin' ⟨by linarith, hβ'⟩ |>.2 ?_
    rw [div_le_iff₀ h0]; linarith
  have hsq : 1 / 2 ≤ sin b ^ 2 := by
    rw [hsb, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have b4 : π / 4 ≤ b := by
    by_contra h
    push Not at h
    have : sin b < sin (π / 4) := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h
    rw [sin_pi_div_four] at this
    have h5 : √2 ^ 2 = 2 := by norm_num
    have : 0 < sin b := by rw [hsb]; positivity
    nlinarith
  have hγ2 : sin γ ≤ sin (π - 2 * b) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hγ0 : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  rw [sin_pi_sub, sin_two_mul] at hγ2
  have hcos : cos b ^ 2 = 1 - (c / r) ^ 2 := by rw [cos_sq', hsb]
  have h6 : sin γ ^ 2 ≤ (2 * sin b * cos b) ^ 2 := by gcongr
  have h7 : (2 * sin b * cos b) ^ 2 = 4 * c ^ 2 * (r ^ 2 - c ^ 2) / r ^ 4 := by
    rw [mul_pow, mul_pow, hcos, hsb]; field_simp; ring
  rw [h7, le_div_iff₀ (by positivity)] at h6
  nlinarith

/-- `r ≥ r_x` -/
theorem rx_le {r α β γ : ℝ} (h0 : 0 < r) (hr : r < √2)
    (hα : 0 < α) (hα' : α < π / 2) (hβ : 0 < β) (hβ' : β < π / 2) (hγ : 0 < γ)
    (hs : α + β + γ = π) (h1 : 1 ≤ r * sin α) (h3 : 1 ≤ r * sin β) :
    4 ≤ r ^ 2 * (4 - (r * sin γ) ^ 2) := by
  have := angle_aux h0 one_pos hα hα' hβ hβ' hγ hs (by linarith [two_sub_pos h0 hr]) h1 h3
  nlinarith

/-! ### Two contacts -/

theorem rx_sqrt {x : ℝ} (h1 : 1 ≤ x) (hx : x ^ 2 < 2) :
    √((2 / √(4 - x ^ 2)) ^ 2 - 1 ^ 2) = x / √(4 - x ^ 2) ∧
    √(2 - (2 / √(4 - x ^ 2)) ^ 2) = √2 * √(2 - x ^ 2) / √(4 - x ^ 2) ∧
    √((2 / √(4 - x ^ 2)) ^ 2 - x ^ 2) = √(2 - x ^ 2) ^ 2 / √(4 - x ^ 2) := by
  have hp : 0 < 4 - x ^ 2 := by linarith
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have w2 : √2 ^ 2 = 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← sqrt_sq (show 0 ≤ x / √(4 - x ^ 2) by positivity)]
    congr 1; rw [div_pow, div_pow, s2]; field_simp; ring
  · rw [← sqrt_sq (show 0 ≤ √2 * √(2 - x ^ 2) / √(4 - x ^ 2) by positivity)]
    congr 1; rw [div_pow, div_pow, mul_pow, s2, h2, w2]; field_simp; ring
  · rw [← sqrt_sq (show 0 ≤ √(2 - x ^ 2) ^ 2 / √(4 - x ^ 2) by positivity)]
    congr 1; rw [div_pow, div_pow, s2, h2]; field_simp; ring

theorem star_eq {x : ℝ} (h1 : 1 ≤ x) (hx : x ^ 2 < 2) :
    star (Lfun x) x = 2 * scoreSide (2 / √(4 - x ^ 2)) 1 + scoreSide (2 / √(4 - x ^ 2)) x ∧
      psi x = gapAng (2 / √(4 - x ^ 2)) x := by
  obtain ⟨e1, e2, e3⟩ := rx_sqrt h1 hx
  have hp : 0 < 4 - x ^ 2 := by linarith
  have s1 : 0 < √(4 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h1' : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have h2 : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := sq_sqrt (by linarith)
  have w1 : 0 < √2 := by positivity
  have hx0 : 0 < x := by linarith
  have L1 : Lfun 1 = 1 := by rw [gapLfun_one (by norm_num)]; norm_num
  have o1 : gapOmega (2 / √(4 - x ^ 2)) 1 = omS x := by
    unfold gapOmega omS; rw [e1, e2]; congr 2; field_simp
  have o2 : gapOmega (2 / √(4 - x ^ 2)) x = omL x := by
    unfold gapOmega omL; rw [e3, e2]; congr 2; field_simp
  have t1 : gapAng (2 / √(4 - x ^ 2)) 1 = thS x := by
    unfold gapAng thS; rw [e1, e2]; congr 1; field_simp
  have t2 : gapAng (2 / √(4 - x ^ 2)) x = psi x := by
    unfold gapAng psi; rw [e3, e2]; congr 1; field_simp
  refine ⟨?_, t2.symm⟩
  unfold scoreSide star
  rw [o1, o2, t1, t2, L1, e1, e2, e3]
  generalize omS x = a; generalize omL x = b; generalize thS x = c; generalize psi x = d
  generalize Lfun x = l
  have e : 2 * (1 * (x / √(4 - x ^ 2)) * (√2 * √(2 - x ^ 2) / √(4 - x ^ 2)) / 3)
      + x * (√(2 - x ^ 2) ^ 2 / √(4 - x ^ 2)) * (√2 * √(2 - x ^ 2) / √(4 - x ^ 2)) / 3
      = √2 * x * √(2 - x ^ 2) / 3 := by
    have : 2 + √(2 - x ^ 2) ^ 2 = √(4 - x ^ 2) ^ 2 := by rw [s2, h2]; ring
    have h : (2 * x + x * √(2 - x ^ 2) ^ 2) = x * √(4 - x ^ 2) ^ 2 := by rw [← this]; ring
    field_simp
    linear_combination this
  linear_combination -e

/-! ### One side at `r ≥ r_ℓ` -/

/-- `r_ℓ` -/
noncomputable def rl : ℝ := 2 / √(4 - 1.2315 ^ 2)
/-- circumradius for `ℓ, ℓ, 1` -/
noncomputable def r2 : ℝ := 2 * 1.2315 ^ 2 / √(4 * 1.2315 ^ 2 - 1)

theorem rl_le {r : ℝ} (h0 : 0 < r) (h : 4 ≤ r ^ 2 * (4 - 1.2315 ^ 2)) : rl ≤ r := by
  unfold rl
  have hp : (0:ℝ) < 4 - 1.2315 ^ 2 := by norm_num
  rw [div_le_iff₀ (sqrt_pos.2 hp)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt hp.le]; linarith
theorem r2_le {r : ℝ} (h0 : 0 < r) (h : 4 * (1.2315 ^ 2) ^ 2 ≤ r ^ 2 * (4 * 1.2315 ^ 2 - 1)) : r2 ≤ r := by
  unfold r2
  have hp : (0:ℝ) < 4 * 1.2315 ^ 2 - 1 := by norm_num
  rw [div_le_iff₀ (sqrt_pos.2 hp)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow r, sq_sqrt hp.le]; linarith
theorem rl_sq : rl ^ 2 * (4 - 1.2315 ^ 2) = 4 := by
  unfold rl
  have hp : (0:ℝ) < 4 - 1.2315 ^ 2 := by norm_num
  rw [div_pow, sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']; norm_num
theorem rl_num : 1.2691 < rl ∧ rl < 1.27 := by constructor <;> num_bound
theorem r2_num : 1.3475 < r2 ∧ r2 < 1.3476 := by constructor <;> num_bound
theorem w_num : 1.41421356 < √2 := by num_bound

theorem sideP_le {x r r' : ℝ} (hx : 1 ≤ x) (h1 : 1.269 ≤ r) (h2 : x < r) (h : r ≤ r') (h3 : r' < √2) :
    sideP (Lfun x) r x ≤ sideP (Lfun x) r' x :=
  sideP_mono hx ⟨h1, h2, h.trans_lt h3⟩ ⟨h1.trans h, h2.trans_le h, h3⟩ h

/-- `p_1(r) < .02063`: compare with `r` close to `√2`. -/
theorem sideP_one_le {r : ℝ} (h1 : 1.269 ≤ r) (h2 : r < √2) : sideP (Lfun 1) r 1 ≤ 0.0207 := by
  have hw := w_num
  refine (sideP_le le_rfl h1 (by linarith) (le_max_left r 1.4142) (max_lt h2 (by linarith))).trans ?_
  set t := max r 1.4142 with ht
  have t1 : 1.4142 ≤ t := le_max_right _ _
  have t2 : t < √2 := max_lt h2 (by linarith)
  have t3 := two_sub_pos (by linarith) t2
  have t4 : t ≤ 1.41422 := by nlinarith
  have hk := kb
  have H0 : 0 < √(2 - t ^ 2) := sqrt_pos.2 (by linarith)
  have H2 : √(2 - t ^ 2) ^ 2 = 2 - t ^ 2 := sq_sqrt (by linarith)
  have y0 : 0 < √(t ^ 2 - 1 ^ 2) := sqrt_pos.2 (by nlinarith)
  have L1 : Lfun 1 = 1 := by rw [gapLfun_one (by norm_num)]; norm_num
  have a1 : gapAng t 1 / √(2 - t ^ 2) ≤ 1 / √(t ^ 2 - 1 ^ 2) := by
    rw [div_le_iff₀ H0]
    refine ((arctan_lt_self (by positivity)).le).trans (le_of_eq ?_)
    ring
  have a2 : 2 * (√(t ^ 2 - 1 ^ 2) / ((t + 1) * (√2 + t))) /
      (1 + (√(t ^ 2 - 1 ^ 2) / ((t + 1) * (√2 + t))) ^ 2 * (2 - t ^ 2)) ≤
      gapOmega t 1 / √(2 - t ^ 2) := by
    rw [le_div_iff₀ H0]
    have := le_arctan_aux (z := √(t ^ 2 - 1 ^ 2) * √(2 - t ^ 2) / ((t + 1) * (√2 + t))) (by positivity)
    unfold gapOmega
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 2))
    have : (√(t ^ 2 - 1 ^ 2) * √(2 - t ^ 2) / ((t + 1) * (√2 + t))) ^ 2 =
        (√(t ^ 2 - 1 ^ 2) / ((t + 1) * (√2 + t))) ^ 2 * (2 - t ^ 2) := by
      rw [div_pow, mul_pow, H2, div_pow]; ring
    rw [this]; ring
  have k1 : 0 < k₁ := by linarith [hk.k1l]
  have k2 : 0 < k₂ := by linarith [hk.k2l]
  have b1 := mul_le_mul_of_nonneg_left a1 k2.le
  have b2 := mul_le_mul_of_nonneg_left a2 k1.le
  have fin : 1 * √(t ^ 2 - 1 ^ 2) / 3 - k₁ * (2 * (√(t ^ 2 - 1 ^ 2) / ((t + 1) * (√2 + t))) /
      (1 + (√(t ^ 2 - 1 ^ 2) / ((t + 1) * (√2 + t))) ^ 2 * (2 - t ^ 2))) +
      k₂ * (1 / √(t ^ 2 - 1 ^ 2)) ≤ 0.0207 := by
    clear_value t
    num_bound
  unfold sideP
  rw [L1, mul_one]
  linarith

theorem sideP_one_pos {r : ℝ} (h1 : rl ≤ r) (h2 : r < √2) : 0 < sideP (Lfun 1) r 1 := by
  have h := rl_num
  have : 0 < sideP (Lfun 1) rl 1 := by num_bound
  exact this.trans_le (sideP_le le_rfl (by linarith) (by linarith) h1 h2)

/-- `p_x ≥ p_1` for `1 ≤ x ≤ ℓ` -/
theorem sideP_ge_one {r x : ℝ} (h1 : rl ≤ r) (h2 : r < √2) (hx : 1 ≤ x) (hx' : x ≤ 1.2315) :
    sideP (Lfun 1) r 1 ≤ sideP (Lfun x) r x := by
  have h := rl_num
  have e : (0.0207:ℝ) ≤ sideP (Lfun 1.2315) rl 1.2315 := by num_bound
  have e2 := e.trans (sideP_le (x := 1.2315) (by norm_num) (by linarith) (by linarith) h1 h2)
  have e3 := (sideP_one_le (by linarith) h2).trans e2
  rw [gapLfun_one (x := x) (by linarith)]
  refine sideP_ge_min (a := 1) (b := 1.2315) (by linarith) h2 le_rfl hx hx' (by linarith) ?_
    (Or.inr ⟨rfl, by norm_num⟩) ?_ ?_
  · have h3 : rl ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have := rl_sq
    linarith
  · rw [← gapLfun_one (by norm_num)]
  · rw [← gapLfun_one (by norm_num)]; exact e3

theorem sideP_nonneg {r x : ℝ} (h1 : rl ≤ r) (h2 : r < √2) (hx : 1 ≤ x) (hx' : x < r) :
    0 ≤ sideP (Lfun x) r x := by
  rcases le_total x 1.2315 with h | h
  · exact (sideP_one_pos h1 h2).le.trans (sideP_ge_one h1 h2 hx h)
  · have hr0 : 0 < r := by linarith
    have h3 := two_sub_pos hr0 h2
    have hk := kb
    have k1 : 0 < k₁ := by linarith [hk.k1l]
    have k2 : 0 < k₂ := by linarith [hk.k2l]
    have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
    have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
    have hw := w_num
    have hx0 : 0 < x := by linarith
    have a : gapOmega r x / √(2 - r ^ 2) ≤ √(r ^ 2 - x ^ 2) / (x * (√2 + x)) := by
      have := (arctan_lt_self (x := √(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r)))
        (by positivity)).le
      calc gapOmega r x / √(2 - r ^ 2)
          ≤ 2 * (√(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r))) / √(2 - r ^ 2) := by
            unfold gapOmega; gcongr
        _ = √(r ^ 2 - x ^ 2) / ((r + x) * (√2 + r) / 2) := by field_simp
        _ ≤ _ := by gcongr; nlinarith
    have b : k₁ * (√(r ^ 2 - x ^ 2) / (x * (√2 + x))) ≤ x * √(r ^ 2 - x ^ 2) / 3 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : k₁ * 3 ≤ x * (x * (√2 + x)) := by
        have : (1.2315:ℝ) * (1.2315 * (1.41421356 + 1.2315)) ≤ x * (x * (√2 + x)) := by gcongr
        linarith [hk.k1u]
      nlinarith
    have c := mul_le_mul_of_nonneg_left a k1.le
    have d : 0 ≤ k₂ * Lfun x * (gapAng r x / √(2 - r ^ 2)) := by
      have : 0 ≤ Lfun x := le_max_right _ _
      have : 0 ≤ gapAng r x := arctan_nonneg.2 (by positivity)
      positivity
    unfold sideP; linarith

/-- the values at `r ≥ r₂` -/
theorem sideP_big {r x : ℝ} (h1 : r2 ≤ r) (h2 : r < √2) (hx : 1.2315 ≤ x) (hx' : x ≤ 1.3254) :
    0.0225 ≤ sideP (Lfun x) r x := by
  have h := r2_num
  have hw := w_num
  refine le_trans ?_ (sideP_le (by linarith) (by linarith) (by linarith) h1 h2)
  have hlt : r2 < √2 := by linarith
  have hsq : 1.3475 ^ 2 ≤ r2 ^ 2 := by have := h.1.le; gcongr
  rcases le_total x 1.26 with h' | h'
  · rw [gapLfun_one (x := x) h']
    refine sideP_ge_min (a := 1.2315) (b := 1.26) (by linarith) hlt (by norm_num) hx h' (by linarith)
      (by nlinarith) (Or.inr ⟨rfl, le_rfl⟩) (by num_bound) (by num_bound)
  · rw [Lfun_zero (x := x) h']
    refine sideP_ge_min (a := 1.26) (b := 1.3254) (by linarith) hlt (by norm_num) h' hx' (by linarith)
      (by nlinarith) (Or.inl rfl) (by num_bound) (by num_bound)
theorem sideP_one_big {r : ℝ} (h1 : r2 ≤ r) (h2 : r < √2) : 0.0093 ≤ sideP (Lfun 1) r 1 := by
  have h := r2_num
  have : 0.0093 ≤ sideP (Lfun 1) r2 1 := by num_bound
  exact this.trans (sideP_le le_rfl (by linarith) (by linarith) h1 h2)

/-! ### The angle at the side -/

theorem sin_gapAng {r x : ℝ} (hx : 0 < x) (hr : x < r) (h2 : r ^ 2 < 2) :
    √(2 - r ^ 2) = √(2 - x ^ 2) * sin (gapAng r x) ∧ 0 < gapAng r x ∧ gapAng r x < π / 2 := by
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hxr : 0 < r ^ 2 - x ^ 2 := by nlinarith
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 hxr
  have q0 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  refine ⟨?_, arctan_pos.2 (by positivity), arctan_lt_pi_div_two _⟩
  have e : √(1 + (√(2 - r ^ 2) / √(r ^ 2 - x ^ 2)) ^ 2) = √(2 - x ^ 2) / √(r ^ 2 - x ^ 2) := by
    rw [← sqrt_div (show 0 ≤ 2 - x ^ 2 by linarith) (r ^ 2 - x ^ 2)]
    congr 1
    rw [div_pow, sq_sqrt (by linarith), sq_sqrt hxr.le]; field_simp; ring
  unfold gapAng
  rw [sin_arctan, e]; field_simp

theorem gapAng_ratio {r r' x : ℝ} (hx : 0 < x) (hr : x < r) (hrr : r ≤ r') (h2 : r' ^ 2 < 2) :
    gapAng r' x * √(2 - r ^ 2) ≤ gapAng r x * √(2 - r' ^ 2) := by
  have hr0 : 0 ≤ r := by linarith
  have h2' : r ^ 2 < 2 := lt_of_le_of_lt (by gcongr) h2
  obtain ⟨a1, a2, a3⟩ := sin_gapAng hx hr h2'
  obtain ⟨b1, b2, b3⟩ := sin_gapAng hx (hr.trans_le hrr) h2
  have hxr : 0 < r ^ 2 - x ^ 2 := by nlinarith
  have hle : gapAng r' x ≤ gapAng r x := by
    unfold gapAng
    refine arctan_mono ?_
    have : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 hxr
    gcongr
  set θ := gapAng r x; set θ' := gapAng r' x
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show θ ∈ Set.Icc 0 π from ⟨a2.le, by linarith [pi_pos]⟩)
    (show 0 ≤ 1 - θ' / θ from sub_nonneg.2 ((div_le_one a2).2 hle))
    (show 0 ≤ θ' / θ by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at hc
  rw [div_mul_cancel₀ _ a2.ne', div_mul_eq_mul_div, div_le_iff₀ a2] at hc
  rw [a1, b1]
  have q0 := sqrt_nonneg (2 - x ^ 2)
  nlinarith

theorem gapAng_le {r x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 1.3254) (hr : x < r) (h2 : r ^ 2 < 2) :
    0.313 * gapAng r x ≤ √(2 - r ^ 2) := by
  obtain ⟨a1, a2, a3⟩ := sin_gapAng (by linarith) hr h2
  have h := mul_le_sin a2.le a3.le
  have q : 0.493 ≤ √(2 - x ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hp : 0.6366 ≤ 2 / π := by num_bound
  rw [a1]
  have h1 : 0.6366 * gapAng r x ≤ sin (gapAng r x) := le_trans (by gcongr) h
  calc 0.313 * gapAng r x ≤ 0.493 * (0.6366 * gapAng r x) := by nlinarith
    _ ≤ _ := by gcongr

/-! ### Type 3 -/

theorem gapThree_zero {r α β γ : ℝ} (h0 : 0 < r) (hr : r < √2)
    (a0 : 0 < α) (a1 : α < π / 2) (b0 : 0 < β) (b1 : β < π / 2) (c0 : 0 < γ) (c1 : γ < π / 2)
    (hs : α + β + γ = π) (ha : 1 ≤ r * sin α) (hb : 1 ≤ r * sin β) (hc : 1 ≤ r * sin γ) :
    0 ≤ scoreSide r (r * sin α) + scoreSide r (r * sin β) + scoreSide r (r * sin γ) := by
  have h2 := two_sub_pos h0 hr
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have lt : ∀ a, 0 < a → a < π / 2 → r * sin a < r := fun a h1 h3 => by
    have : sin a < 1 := by
      rw [← sin_pi_div_two]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h3
    nlinarith
  have hr1 : 1 < r := ha.trans_lt (lt α a0 a1)
  rcases le_total 4 (r ^ 2 * (4 - 1.2315 ^ 2)) with h | h
  · have hl := rl_le h0 h
    rw [scoreSide_eq h2, scoreSide_eq h2, scoreSide_eq h2]
    have := sideP_nonneg hl hr ha (lt α a0 a1)
    have := sideP_nonneg hl hr hb (lt β b0 b1)
    have := sideP_nonneg hl hr hc (lt γ c0 c1)
    positivity
  · -- small base circle
    have hq1 : 1 / r < 1 := by rwa [div_lt_one h0]
    have hq0 : 0 < 1 / r := by positivity
    set a := arcsin (1 / r) with haa
    have hsa : sin a = 1 / r := sin_arcsin (by linarith) hq1.le
    have a4 : π / 4 ≤ a := by
      rw [haa]
      refine (le_arcsin_iff_sin_le' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2 ?_
      rw [sin_pi_div_four, le_div_iff₀ h0]
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have a2 : a < π / 2 := arcsin_lt_pi_div_two.2 hq1
    have lea : ∀ b, 0 < b → b < π / 2 → 1 ≤ r * sin b → a ≤ b := fun b h1 h3 h4 => by
      rw [haa]; refine (arcsin_le_iff_le_sin' ⟨by linarith, h3⟩).2 ?_
      rw [div_le_iff₀ h0]; linarith
    have la := lea α a0 a1 ha
    have lb := lea β b0 b1 hb
    have lc := lea γ c0 c1 hc
    set t := r * sin (π - 2 * a) with ht
    have ht2 : r ^ 2 * (4 - t ^ 2) = 4 := by
      rw [ht, sin_pi_sub, sin_two_mul, mul_pow, mul_pow, mul_pow, cos_sq', hsa]
      field_simp; ring
    have b2 : 0 < π - 2 * a := by linarith
    have hmono : ∀ b, a ≤ b → b ≤ π - 2 * a → 1 ≤ r * sin b ∧ r * sin b ≤ t := fun b h1 h3 => by
      constructor
      · have : sin a ≤ sin b := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
        rw [hsa, div_le_iff₀ h0] at this; linarith
      · rw [ht]; gcongr
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h3
    have ht1 : 1 ≤ t := (hmono (π - 2 * a) (by linarith) le_rfl).1
    have htl : t ≤ 1.2315 := by
      by_contra hh
      push Not at hh
      have : (1.2315:ℝ) ^ 2 < t ^ 2 := by gcongr
      nlinarith [mul_pos h0 h0]
    have hcos : ∀ b, 0 < b → b < π / 2 → 0 < cos b := fun b h1 h3 =>
      cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
    have hdeg : π - 2 * a < π / 2 := by
      have : a ≠ π / 4 := by
        intro h5
        rw [h5, sin_pi_div_four, div_eq_div_iff (by norm_num) h0.ne'] at hsa
        nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      have : π / 4 < a := lt_of_le_of_ne a4 this.symm
      linarith
    have hD : ConcaveOn ℝ (Set.Icc a (π - 2 * a)) (sideA 1 r (√(2 - r ^ 2))) := by
      refine sideA_concave kb h0 H0 (sq_sqrt (by linarith)) (convex_Icc _ _) fun b hb => ?_
      have := hmono b hb.1 hb.2
      refine ⟨this.1, hcos b (by linarith [hb.1]) (by linarith [hb.2]), ?_, Or.inr ⟨rfl, by linarith⟩⟩
      have h5 : (r * sin b) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) this.2 2
      rw [← ht2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have chord : ∀ b ∈ Set.Icc a (π - 2 * a), (π - 2 * a - b) * sideA 1 r (√(2 - r ^ 2)) a +
        (b - a) * sideA 1 r (√(2 - r ^ 2)) (π - 2 * a) ≤
        (π - 3 * a) * sideA 1 r (√(2 - r ^ 2)) b := by
      intro b hb
      rcases eq_or_lt_of_le (show a ≤ π - 2 * a by linarith) with h5 | h5
      · have : b = a := le_antisymm (by linarith [hb.2]) hb.1
        rw [← h5, this]; have : π - 3 * a = 0 := by linarith
        rw [this]; linarith
      · have hd : 0 < π - 3 * a := by linarith
        have := hD.2 (show a ∈ Set.Icc a (π - 2 * a) from ⟨le_rfl, h5.le⟩)
          (show π - 2 * a ∈ Set.Icc a (π - 2 * a) from ⟨h5.le, le_rfl⟩)
          (show 0 ≤ (π - 2 * a - b) / (π - 3 * a) from div_nonneg (by linarith [hb.2]) hd.le)
          (show 0 ≤ (b - a) / (π - 3 * a) from div_nonneg (by linarith [hb.1]) hd.le)
          (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
        simp only [smul_eq_mul] at this
        have e : (π - 2 * a - b) / (π - 3 * a) * a + (b - a) / (π - 3 * a) * (π - 2 * a) = b := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
        rw [e] at this
        have h6 := mul_le_mul_of_nonneg_left this hd.le
        have k : ∀ u : ℝ, (π - 3 * a) * (u / (π - 3 * a)) = u := fun u => by
          rw [mul_comm, div_mul_cancel₀ _ hd.ne']
        rw [mul_add, ← mul_assoc, ← mul_assoc, k, k] at h6
        exact h6
    -- translate
    have tr : ∀ b, 0 < b → b < π / 2 → r * sin b ≤ 1.26 →
        scoreSide r (r * sin b) = √(2 - r ^ 2) * sideA 1 r (√(2 - r ^ 2)) b := fun b h1 h3 h4 => by
      rw [scoreSide_eq h2, gapLfun_one h4, sideP_eq_sideA 1 h0 (hcos b h1 h3)]
    have la' : α ≤ π - 2 * a := by linarith
    have lb' : β ≤ π - 2 * a := by linarith
    have lc' : γ ≤ π - 2 * a := by linarith
    have hstar := (star_bounds ht1 (by linarith)).1 htl
    have hrt : 2 / √(4 - t ^ 2) = r := by
      have : 4 - t ^ 2 = (2 / r) ^ 2 := by field_simp; linarith
      rw [this, sqrt_sq (by positivity)]; field_simp
    rw [(star_eq ht1 (by nlinarith)).1, hrt] at hstar
    have e1 : (1:ℝ) = r * sin a := by rw [hsa]; field_simp
    have hsum : 0 ≤ 2 * sideA 1 r (√(2 - r ^ 2)) a + sideA 1 r (√(2 - r ^ 2)) (π - 2 * a) := by
      rw [e1, tr a (by linarith) a2 (by rw [← e1]; norm_num), ht,
        tr (π - 2 * a) b2 hdeg (by rw [← ht]; linarith)] at hstar
      have : 0 ≤ √(2 - r ^ 2) * (2 * sideA 1 r (√(2 - r ^ 2)) a
        + sideA 1 r (√(2 - r ^ 2)) (π - 2 * a)) := by linarith
      exact nonneg_of_mul_nonneg_right this H0
    rw [tr α a0 a1 (by linarith [(hmono α la la').2]), tr β b0 b1 (by linarith [(hmono β lb lb').2]),
      tr γ c0 c1 (by linarith [(hmono γ lc lc').2])]
    have hs3 : 0 ≤ sideA 1 r (√(2 - r ^ 2)) α + sideA 1 r (√(2 - r ^ 2)) β
        + sideA 1 r (√(2 - r ^ 2)) γ := by
      rcases eq_or_lt_of_le (show 0 ≤ π - 3 * a by linarith) with h5 | h5
      · have e1 : α = a := by linarith
        have e2 : β = a := by linarith
        have e3 : γ = a := by linarith
        have e4 : π - 2 * a = a := by linarith
        rw [e4] at hsum; rw [e1, e2, e3]; linarith
      · have k1 := chord α ⟨la, la'⟩
        have k2 := chord β ⟨lb, lb'⟩
        have k3 := chord γ ⟨lc, lc'⟩
        have hp := mul_nonneg h5.le hsum
        have : 0 ≤ (π - 3 * a) * (sideA 1 r (√(2 - r ^ 2)) α + sideA 1 r (√(2 - r ^ 2)) β
          + sideA 1 r (√(2 - r ^ 2)) γ) := by
          have e : γ = π - α - β := by linarith
          rw [e] at k3 ⊢
          linarith
        exact nonneg_of_mul_nonneg_right this h5
    nlinarith

/-- critical side `x = r sin α`, the other two below `ℓ` -/
theorem gapThree_one {r x y z : ℝ} (h0 : 0 < r) (hr : r < √2) (hx : HCrit x) (hxr : x < r)
    (hrx : 4 ≤ r ^ 2 * (4 - x ^ 2)) (hy : 1 ≤ y) (hy' : y ≤ 1.2315) (hz : 1 ≤ z) (hz' : z ≤ 1.2315) :
    0.00815 * gapAng r x ≤ scoreSide r x + scoreSide r y + scoreSide r z := by
  obtain ⟨x1, x2⟩ := hx
  have h2 := two_sub_pos h0 hr
  have hx2 : x ^ 2 < 2 := by nlinarith
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hl : rl ≤ r := rl_le h0 (hrx.trans (by gcongr; linarith))
  have hs : 0 < √(4 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  set r0 := 2 / √(4 - x ^ 2) with hr0
  have r00 : 0 < r0 := by positivity
  have r0sq : r0 ^ 2 * (4 - x ^ 2) = 4 := by rw [hr0, div_pow, s2, div_mul_cancel₀ _ (by linarith)]; norm_num
  have hle : r0 ≤ r := by
    rw [hr0, div_le_iff₀ hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, s2]; linarith
  have r0x : x < r0 := by
    refine lt_of_pow_lt_pow_left₀ 2 r00.le ?_
    have : x ^ 2 * (4 - x ^ 2) < r0 ^ 2 * (4 - x ^ 2) := by rw [r0sq]; nlinarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have r01 : 1.269 ≤ r0 := by
    refine le_of_sq_le_sq ?_ r00.le
    have h4 : (0:ℝ) < 4 - x ^ 2 := by linarith
    refine le_of_mul_le_mul_right ?_ h4
    rw [r0sq]; nlinarith
  have h20 : r0 ^ 2 < 2 := lt_of_le_of_lt (by gcongr) h2
  have H00 : 0 < √(2 - r0 ^ 2) := sqrt_pos.2 (by linarith)
  have m1 := sideP_le (x := x) (by linarith) r01 r0x hle hr
  have m2 := sideP_le (x := 1) le_rfl r01 (by linarith) hle hr
  have m3 := sideP_ge_one hl hr hy hy'
  have m4 := sideP_ge_one hl hr hz hz'
  have hst := (star_bounds (by linarith) x2).2 (by linarith)
  obtain ⟨e1, e2⟩ := star_eq (by linarith) hx2
  rw [e1, e2, ← hr0, scoreSide_eq h20, scoreSide_eq h20] at hst
  have hrat := gapAng_ratio (by linarith) r0x hle h2
  rw [scoreSide_eq h2, scoreSide_eq h2, scoreSide_eq h2]
  set P0 := 2 * sideP (Lfun 1) r0 1 + sideP (Lfun x) r0 x with hP0
  have hst' : 0.00815 * gapAng r0 x ≤ √(2 - r0 ^ 2) * P0 := by rw [hP0]; linarith
  have g1 : √(2 - r ^ 2) * P0 ≤ √(2 - r ^ 2) * sideP (Lfun x) r x + √(2 - r ^ 2) * sideP (Lfun y) r y
      + √(2 - r ^ 2) * sideP (Lfun z) r z := by
    rw [← mul_add, ← mul_add]; gcongr; linarith
  refine le_trans ?_ g1
  refine le_of_mul_le_mul_right ?_ H00
  calc 0.00815 * gapAng r x * √(2 - r0 ^ 2) = 0.00815 * (gapAng r x * √(2 - r0 ^ 2)) := by ring
    _ ≤ 0.00815 * (gapAng r0 x * √(2 - r ^ 2)) := by gcongr
    _ = (0.00815 * gapAng r0 x) * √(2 - r ^ 2) := by ring
    _ ≤ (√(2 - r0 ^ 2) * P0) * √(2 - r ^ 2) := by gcongr
    _ = _ := by ring

open Classical in
/-- critical side `x`, a second side `y ≥ ℓ`, the third `z < ℓ` -/
theorem gapThree_two {r x y z : ℝ} (h0 : 0 < r) (hr : r < √2) (hx : HCrit x) (hxr : x < r)
    (h2r : r2 ≤ r) (hy : 1.2315 ≤ y) (hyr : y < r) (hz : 1 ≤ z) (hz' : z ≤ 1.2315) :
    0.00815 * gapAng r x * (1 + (if HCrit y then 1 else 0) + (if HCrit z then 1 else 0)) ≤
      scoreSide r x + scoreSide r y + scoreSide r z := by
  obtain ⟨x1, x2⟩ := hx
  have h2 := two_sub_pos h0 hr
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hl : rl ≤ r := by linarith [rl_num.2, r2_num.1]
  have hzc : ¬ HCrit z := fun h => by have := h.1; linarith
  have p1 := sideP_big h2r hr (by linarith) x2
  have p3 := (sideP_one_big h2r hr).trans (sideP_ge_one hl hr hz hz')
  have hg := gapAng_le (by linarith) x2 hxr h2
  have hg0 := (sin_gapAng (by linarith) hxr h2).2.1
  rw [scoreSide_eq h2, scoreSide_eq h2, scoreSide_eq h2, if_neg hzc, ← mul_add, ← mul_add]
  by_cases hyc : HCrit y
  · have p2 := sideP_big h2r hr hy hyc.2
    rw [if_pos hyc]
    have : √(2 - r ^ 2) * 0.0543 ≤ √(2 - r ^ 2) *
      (sideP (Lfun x) r x + sideP (Lfun y) r y + sideP (Lfun z) r z) := by gcongr; linarith
    linarith
  · have p2 := sideP_nonneg hl hr (by linarith) hyr
    rw [if_neg hyc]
    have : √(2 - r ^ 2) * 0.0318 ≤ √(2 - r ^ 2) *
      (sideP (Lfun x) r x + sideP (Lfun y) r y + sideP (Lfun z) r z) := by gcongr; linarith
    linarith

theorem gapThree : GapThree := by
  intro r α β γ h0 hr a0 a1 b0 b1 c0 c1 hs ha hb hc
  refine ⟨fun _ _ _ => gapThree_zero h0 hr a0 a1 b0 b1 c0 c1 hs ha hb hc, fun hx => ?_⟩
  have h2 := two_sub_pos h0 hr
  have lt : ∀ a, 0 < a → a < π / 2 → r * sin a < r := fun a h1 h3 => by
    have : sin a < 1 := by
      rw [← sin_pi_div_two]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h3
    nlinarith
  have la := lt α a0 a1
  have lb := lt β b0 b1
  have lc := lt γ c0 c1
  have hrx := rx_le h0 hr b0 b1 c0 c1 a0 (by linarith) hb hc
  have big : ∀ a b c, 0 < a → a < π / 2 → 0 < b → b < π / 2 → 0 < c → a + b + c = π →
      1.2315 ≤ r * sin a → 1.2315 ≤ r * sin b → 1 ≤ r * sin c → r2 ≤ r := by
    intro a b c a0 a1 b0 b1 c0 hs ha hb hc
    have h := angle_aux h0 (by norm_num) a0 a1 b0 b1 c0 hs (by nlinarith) ha hb
    refine r2_le h0 ?_
    have : 1 * r ^ 2 ≤ (r * sin c) ^ 2 * r ^ 2 := by gcongr; nlinarith
    nlinarith
  have two : ¬ (1.2315 ≤ r * sin β ∧ 1.2315 ≤ r * sin γ) := by
    rintro ⟨h1, h3⟩
    have h := angle_aux h0 (by norm_num) b0 b1 c0 c1 a0 (by linarith) (by nlinarith) h1 h3
    have h4 : (1.2315:ℝ) ^ 2 ≤ (r * sin α) ^ 2 := by have := hx.1; gcongr; linarith
    have h5 : (1.2315:ℝ) ^ 2 * r ^ 2 ≤ (r * sin α) ^ 2 * r ^ 2 := by gcongr
    nlinarith
  rcases le_total (r * sin β) 1.2315 with h | h
  · rcases le_total (r * sin γ) 1.2315 with h' | h'
    · have nb : ¬ HCrit (r * sin β) := fun h => by have := h.1; linarith
      have nc : ¬ HCrit (r * sin γ) := fun h => by have := h.1; linarith
      rw [if_neg nb, if_neg nc]
      have := gapThree_one h0 hr hx la hrx hb h hc h'
      linarith
    · have h6 := big α γ β a0 a1 c0 c1 b0 (by linarith) (by linarith [hx.1]) h' hb
      have := gapThree_two h0 hr hx la h6 h' lc hb h
      convert this using 1 <;> ring
  · rcases le_total (r * sin γ) 1.2315 with h' | h'
    · have h6 := big α β γ a0 a1 b0 b1 c0 hs (by linarith [hx.1]) h hc
      exact gapThree_two h0 hr hx la h6 h lb hc h'
    · exact absurd ⟨h, h'⟩ two

/-- Lemma "gap" of Chapter 23. -/
theorem gapLemma : GapLemma := ⟨gapOne, gapTwo, gapThree⟩

end KeplerHand.Vol

