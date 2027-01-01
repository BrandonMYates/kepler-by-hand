module

public import KeplerHand.Ch3B.Power

/-! Chapter 3, free side: (S5). -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

/-- the switch on an `HH` edge: `t ≤ .4522 + 1.072 y` -/
theorem switch_hi {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 0.13) (ht : 0 ≤ 1 + t)
    (h : 2.66 * (1 + t) ^ (1 / 4 : ℝ) ≤ 2.92 + 0.52 * y) : t ≤ 0.4522 + 1.072 * y := by
  have e : ((1 + t) ^ (1 / 4 : ℝ)) ^ 4 = 1 + t := by
    rw [← rpow_natCast, ← rpow_mul ht]; norm_num
  have h0 : 0 ≤ (1 + t) ^ (1 / 4 : ℝ) := rpow_nonneg ht _
  generalize (1 + t) ^ (1 / 4 : ℝ) = q at *
  have h1 : q ≤ (2.92 + 0.52 * y) / 2.66 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h2 : q ^ 4 ≤ ((2.92 + 0.52 * y) / 2.66) ^ 4 := by gcongr
  have h3 : ((2.92 + 0.52 * y) / 2.66) ^ 4 ≤ 1.4522 + 1.072 * y := by
    rw [div_pow, div_le_iff₀ (by norm_num)]
    have : 0 ≤ y * (0.13 - y) := mul_nonneg hy0 (by linarith)
    nlinarith [mul_nonneg this hy0, mul_nonneg (mul_nonneg this hy0) hy0]
  linarith

theorem n_q48 {H W x : ℝ} (hH0 : 0 < H) (hH4 : H ≤ 1 / 4) (hW : 1 ≤ W) (hx : 0 ≤ x) :
    H * x ^ 2 - x ^ 3 / 3 ≤ 1 / 48 * (2 * (2 * W * H)) := by
  have w1 : H ≤ W * H := by nlinarith
  suffices H * x ^ 2 - x ^ 3 / 3 ≤ H / 12 by linarith
  rcases le_total (x ^ 2) (1 / 12) with hc | hc
  · have := mul_nonneg hH0.le (sub_nonneg.2 hc)
    have := pow_nonneg hx 3
    linarith
  · have p1 : 0 ≤ (x - 1 / 2) ^ 2 * (x + 1 / 4) := by positivity
    have := mul_nonneg (sub_nonneg.2 hH4) (sub_nonneg.2 hc)
    linarith
theorem n_sin {v t : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 0.26) (h1 : v ≤ t) (ht : t ≤ 0.592) :
    (t - v) ^ 2 < 0.4423 * (2 * (1 + t) * (0.25 - 0.5 * v)) := by
  have e1 : (t - v) ^ 2 ≤ (t - v) * (0.592 - v) := by nlinarith
  have e2 : 0 ≤ (0.592 - t) * (0.5 - v) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ v * (0.26 - v) := mul_nonneg hv0 (by linarith)
  -- linear in `t` after `e1`; check `t = v` and `t = .592`
  have p0 : 0 < 0.4423 * ((1 + v) * (0.5 - v)) := by
    have : 0 < 0.5 - v := by linarith
    positivity
  have p1 : (0.592 - v) ^ 2 < 0.4423 * (1.592 * (0.5 - v)) := by nlinarith
  rcases eq_or_lt_of_le (by linarith : v ≤ (0.592 : ℝ)) with hv | hv
  · linarith
  have a1 := mul_nonneg (by linarith : 0 ≤ t - v) (sub_nonneg.2 p1.le)
  have a2 := mul_nonneg (by linarith : 0 ≤ 0.592 - t) p0.le
  by_contra hc; push Not at hc
  have hd : 0 < 0.592 - v := by linarith
  have a3 := mul_le_mul_of_nonneg_right (hc.trans e1) hd.le
  rcases eq_or_lt_of_le ht with h | h
  · subst h; linarith
  · have := mul_pos (by linarith : 0 < 0.592 - t) p0
    nlinarith
/-- `r/sin s = H√(1+x/W)/x ≥ .4√(1+2.5H/W) > .44` -/
theorem n_rs {W H x : ℝ} (hW : 0 < W) (hH : 0 < H) (hx : 0 ≤ x) (hx1 : x ≤ 2.5 * H)
    (hWH : 0.21 * W ≤ 2.5 * H) : 0.44 ^ 2 * (W * x ^ 2) ≤ (W + x) * H ^ 2 := by
  have a1 : x ^ 2 ≤ (2.5 * H) ^ 2 := by gcongr
  have a2 : x ^ 2 * (2.5 * H) ≤ (2.5 * H) ^ 2 * x := by
    have := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ x * (2.5 * H)); linarith
  have a3 := mul_le_mul_of_nonneg_left a1 hW.le
  have a4 := mul_le_mul_of_nonneg_left hWH (sq_nonneg x)
  linarith
theorem n_cos73 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.73) : 1 - cos s ≤ 0.256 := by
  have h1 : cos 0.73 ≤ cos s := cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith [pi_gt_three]) hs1
  have h2 := cos_ge6 (x := 0.73) (by norm_num)
  norm_num at h2; linarith
/-- `u/r ≤ 1.10/.44 + .256 < 2.76` and `u < .83` -/
theorem n_u {s S r A : ℝ} (hr : 0 ≤ r) (hs1 : s ≤ 0.73) (hr1 : r ≤ 0.3536)
    (hS : s ≤ 1.10 * S) (hrs : 0.44 * S ≤ r) (hA : A ≤ r * 0.256) :
    s + A ≤ 2.76 * r ∧ s + A ≤ 0.83 := by
  constructor <;> linarith
theorem n_cos {r u : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (u1 : u ≤ 2.76 * r) (u2 : u ≤ 0.83) :
    u - sin u ≤ r * (1 - cos u) := by
  have c1 := cos_le_one_sub_sq_div_two_add_pow_four u
  have s1 := sin_ge_sub_cube hu0
  have h1 : r * (u ^ 2 / 2 - u ^ 4 / 24) ≤ r * (1 - cos u) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have h2 : u ^ 2 ≤ 0.6889 := by nlinarith
  have h3 : 0 ≤ r * (0.24 - u ^ 2 / 4) := mul_nonneg hr.le (by linarith)
  have h4 : 0 ≤ u ^ 2 * (r * (3 - u ^ 2 / 4) - u) := mul_nonneg (by positivity) (by linarith)
  linarith
/-- `z > .44 sin² s > .36 s²` -/
theorem n_z {s S r : ℝ} (hs0 : 0 ≤ s) (hS0 : 0 ≤ S) (hS : s * 0.911 ≤ S) (hrs : 0.44 * S ≤ r) :
    0.36 * s ^ 2 ≤ r * S := by
  have a1 : 0.44 * S * S ≤ r * S := by gcongr
  have a2 : (s * 0.911) ^ 2 ≤ S ^ 2 := by gcongr
  nlinarith [sq_nonneg s]

theorem n_r1 {r : ℝ} (h : r ^ 2 ≤ 1 / 8) : r ≤ 0.3536 := by nlinarith
theorem n_sinl {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.73) : s * 0.911 ≤ sin s := by
  have := sin_ge_sub_cube hs0
  have : 0 ≤ s * (0.5329 - s ^ 2) := mul_nonneg hs0 (by nlinarith)
  linarith
/-- the upper bound for `t - v + F₀ L` by differentiation -/
theorem q48 (T : TrigLib) (h : Two a b c X Y) (h1 : X + Y - 1 ≤ t) (ht6 : t ≤ 0.63) :
    t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * (ang t X Y - ang (X + Y - 1) X Y) ≤ 1 / 48 := by
  have hseg := tri_above h ht6
  have hv := tri_v h
  have hHu := @Two.H3 X Y
  have hv0 := h.v0
  have hv1 := h.v1
  obtain ⟨F0, hF0⟩ : ∃ F0, √(gramD (X + Y - 1) X Y) = F0 := ⟨_, rfl⟩
  rw [hF0]
  have hF0p : 0 < F0 := by rw [← hF0]; exact sqrt_pos.2 hv.pos
  have hF0s : F0 ^ 2 = 2 * (X + Y) * ((1 - X) * (1 - Y)) := by
    rw [← F0_sq, ← hF0]; exact sq_sqrt hv.pos.le
  set H := (1 - X) * (1 - Y) with hHdef
  have key := le_of_deriv_nonneg (f := fun τ => (H * (τ - (X + Y - 1)) ^ 2
        - (τ - (X + Y - 1)) ^ 3 / 3) / (2 * F0 ^ 2)
        - (τ - (X + Y - 1) + F0 * ang τ X Y))
    (f' := fun τ => (2 * H * (τ - (X + Y - 1)) - (τ - (X + Y - 1)) ^ 2) / (2 * F0 ^ 2)
        - (1 + F0 * (-1 / √(gramD τ X Y)))) h1
    (fun τ hτ => by
      have i := (hasDerivAt_id τ).sub_const (X + Y - 1)
      have d1 := T.angDeriv₁ τ X Y (hseg τ hτ)
      have := ((((i.pow 2).const_mul H).sub ((i.pow 3).div_const 3)).div_const (2 * F0 ^ 2)).sub
        (i.add (d1.const_mul F0))
      refine this.congr_deriv ?_
      simp only [id]; push_cast; ring)
    (fun τ hτ => by
      have hp := (hseg τ hτ).pos
      have hF : 0 < √(gramD τ X Y) := sqrt_pos.2 hp
      have hFs : √(gramD τ X Y) ^ 2 = F0 ^ 2 + 2 * H * (τ - (X + Y - 1)) - (τ - (X + Y - 1)) ^ 2 := by
        rw [sq_sqrt hp.le, hF0s, gram_eq, hHdef]; ring
      generalize √(gramD τ X Y) = F at *
      have e : (2 * H * (τ - (X + Y - 1)) - (τ - (X + Y - 1)) ^ 2) / (2 * F0 ^ 2)
        - (1 + F0 * (-1 / F)) = (F - F0) ^ 2 * (F + 2 * F0) / (2 * F0 ^ 2 * F) := by
        rw [show 2 * H * (τ - (X + Y - 1)) - (τ - (X + Y - 1)) ^ 2 = F ^ 2 - F0 ^ 2 by
          linear_combination -hFs]
        field_simp; ring
      rw [e]; positivity)
  simp only [sub_self] at key
  norm_num at key
  have h4 : (H * (t - (X + Y - 1)) ^ 2 - (t - (X + Y - 1)) ^ 3 / 3) / (2 * F0 ^ 2) ≤ 1 / 48 := by
    rw [hF0s, div_le_iff₀ (by have := h.H0; have := h.W0; rw [hHdef]; positivity)]
    exact n_q48 h.H0 (by nlinarith) (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 600000 in
theorem above_core (T : TrigLib) (h : Two a b c X Y) (h1 : X + Y - 1 ≤ t)
    (h2 : t ≤ 0.4522 + 1.072 * ((b + c) / 2)) :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let F0 := √(gramD (X + Y - 1) X Y)
    0 ≤ (1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (X + Y) ^ (1 / 4 : ℝ) * L ∧
    0 ≤ t - (X + Y - 1) + F0 * L ∧ t - (X + Y - 1) + F0 * L ≤ 1 / 48 ∧ -0.74 ≤ L ∧ L ≤ 0 := by
  intro L F0
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have ht6 : t ≤ 0.592 := by linarith
  have hv0 := h.v0
  have hv1 := h.v1
  have hyv := h.yv
  have hvy := h.vy
  have hH := h.H1
  have hHu := @Two.H3 X Y
  have hW := h.W0
  have hseg := tri_above h (by linarith : t ≤ 0.63)
  have ht : TriDots t X Y := hseg t ⟨h1, le_rfl⟩
  have hv := tri_v h
  have hL : L = -sgnAng t X Y - Ar (rr X Y) (sgnAng t X Y) :=
    L_eq T h hv (by rw [Set.uIcc_of_le h1]; exact hseg)
  have hss := sin_sq T ht
  have hrho := rho_eq T h ht
  have hrf := (rho_facts T h ht).2.2
  have hS7 : (t - (X + Y - 1) + F0 * L) / F0 = rr X Y * (1 - cos L) + L - sin L := S7 T h ht
  obtain ⟨hr, hr2, hr8, hF0⟩ := h.r2
  have hF0' : F0 = 2 * (X + Y) * rr X Y := hF0
  obtain ⟨hF1, hF2⟩ := F0_bounds h
  have hs0 : 0 ≤ sgnAng t X Y := by
    rw [T.sgnArctan _ _ _ ht]
    apply arctan_nonneg.2; apply div_nonneg _ (sqrt_nonneg _); unfold rdot; linarith
  have hspi := (T.sgnRange t X Y ht).2
  -- upper bound for q by differentiation
  have hq48 : t - (X + Y - 1) + F0 * L ≤ 1 / 48 :=
     q48 T h h1 (by linarith)
  -- size of the signed angle
  set s := sgnAng t X Y with hsdef
  set H := (1 - X) * (1 - Y) with hHdef
  have hx0 : 0 ≤ t - (X + Y - 1) := by linarith
  have hH0 : 0 < H := h.H0
  have ht1 : 0 < 1 + t := by linarith
  have hx1 : t - (X + Y - 1) ≤ 2.5 * H := by
    rcases le_total (X + Y - 1) 0.13 with hc | hc <;> linarith
  have hsins : sin s ^ 2 < (0.73 - 0.73 ^ 3 / 6) ^ 2 := by
    have : 0 < 2 * (1 + t) * H := by positivity
    rw [← mul_lt_mul_iff_left₀ this, hss]
    have m : 2 * (1 + t) * (0.25 - 0.5 * (X + Y - 1)) ≤ 2 * (1 + t) * H := by gcongr
    have := n_sin hv0 hv1 h1 ht6
    have e : (0.4423:ℝ) ≤ (0.73 - 0.73 ^ 3 / 6) ^ 2 := by norm_num
    have := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 2 * (1 + t) * H)
    linarith
  have hs1 : s ≤ 0.73 := le_of_sin_sq hs0 hspi.le (by norm_num) (by norm_num) hsins
  have hsin0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [pi_gt_three])
  have hsinl : s * 0.911 ≤ sin s := n_sinl hs0 hs1
  -- r ≥ .44 sin s
  have hrs : 0.44 * sin s ≤ rr X Y := by
    apply le_of_sq_le_sq _ hr.le
    rw [hr2, mul_pow, le_div_iff₀ (by positivity)]
    have hp : 0 < 2 * (1 + t) * H := by positivity
    rw [← mul_le_mul_iff_left₀ hp]
    have e : 0.44 ^ 2 * sin s ^ 2 * (2 * (X + Y)) * (2 * (1 + t) * H)
        = 0.44 ^ 2 * (2 * (X + Y)) * (t - (X + Y - 1)) ^ 2 := by rw [← hss]; ring
    rw [e]
    have := n_rs hW hH0 hx0 hx1 (by linarith)
    rw [show X + Y + (t - (X + Y - 1)) = 1 + t by ring] at this
    have e2 : H * (2 * (1 + t) * H) = 2 * ((1 + t) * H ^ 2) := by ring
    linarith
  have hA0 := Ar_nonneg hr.le hs0 (by linarith : s ≤ 0.81)
  have hA1 := Ar_le hr.le hr8 hs0 hs1
  have hL0 : L ≤ 0 := by rw [hL]; linarith
  -- q ≥ 0
  have hr1 : rr X Y ≤ 0.3536 := n_r1 hr8
  have hA2 : Ar (rr X Y) s ≤ rr X Y * 0.256 := by
    have : rr X Y * (1 - cos s) ≤ rr X Y * 0.256 := by gcongr; exact n_cos73 hs0 hs1
    have : 0 ≤ s * (rr X Y * sin s) ^ 3 / 9 := by positivity
    linarith
  have hq0 : 0 ≤ t - (X + Y - 1) + F0 * L := by
    have hF0p : 0 < F0 := by linarith
    suffices 0 ≤ (t - (X + Y - 1) + F0 * L) / F0 by
      have := mul_nonneg this hF0p.le; rwa [div_mul_cancel₀ _ hF0p.ne'] at this
    rw [hS7]
    obtain ⟨u, hu⟩ : ∃ u, u = -L := ⟨_, rfl⟩
    have hLu : L = -u := by rw [hu]; ring
    have hus : u = s + Ar (rr X Y) s := by rw [hu, hL]; ring
    rw [hLu, cos_neg, sin_neg]
    have hu0 : 0 ≤ u := by linarith
    obtain ⟨u1, u2⟩ := n_u hr.le hs1 hr1 (by linarith) hrs hA2
    rw [← hus] at u1 u2
    have g1 := n_cos hr hu0 u1 u2
    linarith
  refine ⟨?_, hq0, hq48, ?_, hL0⟩
  · -- `J ≥ 0` by (12) with `m = 1/4`
    have h12 := twelve T h ht (Or.inl rfl) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hsdef, abs_of_nonneg hs0] at h12
    refine le_trans ?_ h12
    have := n_z hs0 hsin0 hsinl hrs
    have : 0 ≤ 2 * (1 / 4) - 1 / 2 - 0.045 * s ^ 2 + 1 / 2 * (2 * (1 / 4)) ^ 2 * (rr X Y * sin s) := by
      linarith
    positivity
  · have hF0p : 0 < F0 := by linarith
    have hb : t - (X + Y - 1) ≤ 0.74 * F0 := by
      have : 0.74 * (0.707 - 0.61 * (X + Y - 1)) ≤ 0.74 * F0 := by gcongr
      linarith
    by_contra hc; push Not at hc
    nlinarith

end KeplerHand.Supported
