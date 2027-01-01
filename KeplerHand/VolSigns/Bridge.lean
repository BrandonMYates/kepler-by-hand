module

public import KeplerHand.VolSigns.Sum
public import KeplerHand.Contracts.VolGap

/-! From the half-length statements of VolGap to `GapBounds`: cutting the pyramid over a triangle
by the planes through its height and the corners and midpoints of the base. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real

/-! ### One right-angled piece. `h` half side, `R` circumradius, `y² = R² - h²`, `H² = 2 - R²` -/

theorem arccos_eq_arctan {y H s : ℝ} (hy : 0 < y) (hH : 0 < H) (hs : 0 < s)
    (h : s ^ 2 = y ^ 2 + H ^ 2) : arccos (y / s) = arctan (H / y) := by
  rw [Real.arctan_eq_arccos (by positivity)]
  congr 1
  have : √(1 + (H / y) ^ 2) = s / y := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; linarith
  rw [this, inv_div]

theorem omega_eq {h R y H : ℝ} (hh : 0 < h) (hR : h < R) (hy : 0 < y) (hH : 0 < H)
    (h1 : y ^ 2 = R ^ 2 - h ^ 2) (h2 : H ^ 2 = 2 - R ^ 2) :
    2 * arctan (y * H / ((R + h) * (√2 + R))) =
      arctan (H / y) - arctan (h * H / (√2 * y)) := by
  have hr : 0 < √2 := by positivity
  have hr2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR0 : 0 < R := by linarith
  have hR2 : R < √2 := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le; nlinarith [sq_pos_of_pos hH]
  have hT2 : (y * H / ((R + h) * (√2 + R))) ^ 2 = (R - h) * (√2 - R) / ((R + h) * (√2 + R)) := by
    have : (y * H) ^ 2 = (R - h) * (R + h) * ((√2 - R) * (√2 + R)) := by
      rw [mul_pow, h1, h2]; linear_combination -(R ^ 2 - h ^ 2) * hr2
    rw [div_pow, this]; field_simp
  have hT1 : y * H / ((R + h) * (√2 + R)) < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [hT2, one_pow, div_lt_one (by positivity)]
    nlinarith [mul_pos hh hr, mul_pos hR0 hR0]
  have hT0 : 0 < y * H / ((R + h) * (√2 + R)) := by positivity
  rw [Real.two_mul_arctan (by linarith) hT1, sub_eq_add_neg (arctan (H / y)), ← Real.arctan_neg, Real.arctan_add (by
    have : 0 < H / y * (h * H / (√2 * y)) := by positivity
    linarith)]
  congr 1
  have e1 : 1 - (y * H / ((R + h) * (√2 + R))) ^ 2 = 2 * (R ^ 2 + √2 * h) / ((R + h) * (√2 + R)) := by
    rw [hT2]; field_simp; ring
  rw [e1]
  have hlt : 0 < √2 - h := by linarith
  have e2 : 1 - H / y * -(h * H / (√2 * y)) = (√2 - h) * (R ^ 2 + √2 * h) / (√2 * y ^ 2) := by
    field_simp
    linear_combination √2 * h1 + h * h2 - h * hr2
  rw [e2]
  field_simp
  ring

/-! ### Triangles -/

/-- `16 · area²` -/
def Q16 (x p q : ℝ) : ℝ :=
  2 * x ^ 2 * p ^ 2 + 2 * p ^ 2 * q ^ 2 + 2 * q ^ 2 * x ^ 2 - x ^ 4 - p ^ 4 - q ^ 4
noncomputable def cR (x p q : ℝ) : ℝ := x * p * q / √(Q16 x p q)

structure Tri (x p q : ℝ) : Prop where
  hx : 2 ≤ x
  hp : 2 ≤ p
  hq : 2 ≤ q
  pos : 0 < Q16 x p q
  lt : x ^ 2 * p ^ 2 * q ^ 2 < 2 * Q16 x p q

theorem rad2_eq {x : ℝ} (hx : 0 < x) (p q : ℝ) : rad2 x p q = Q16 x p q / (4 * x ^ 2) := by
  unfold rad2 axial Q16; field_simp; ring
theorem TriOK.tri {x p q : ℝ} (h : TriOK x p q) : Tri x p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hx : 0 < x := by linarith
  rw [rad2_eq hx] at h4 h5
  have : 0 < Q16 x p q := by
    by_contra hc
    exact absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)))
  refine ⟨h1, h2, h3, this, ?_⟩
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at h5
  linarith
theorem Q16_swap23 (x p q : ℝ) : Q16 p x q = Q16 x p q := by unfold Q16; ring
theorem Q16_swap12 (x p q : ℝ) : Q16 q p x = Q16 x p q := by unfold Q16; ring
theorem cR_swap23 (x p q : ℝ) : cR p x q = cR x p q := by
  unfold cR; rw [Q16_swap23]; ring
theorem cR_swap12 (x p q : ℝ) : cR q p x = cR x p q := by
  unfold cR; rw [Q16_swap12]; ring
theorem cR_rot (x p q : ℝ) : cR q x p = cR x p q := by
  rw [cR_swap23, ← cR_swap12, cR_swap23, cR_swap12]

namespace Tri
variable {x p q : ℝ} (h : Tri x p q)
include h
theorem swap23 : Tri p x q := ⟨h.hp, h.hx, h.hq, by rw [Q16_swap23]; exact h.pos, by
  rw [Q16_swap23]; linarith [h.lt]⟩
theorem swap12 : Tri q p x := ⟨h.hq, h.hp, h.hx, by rw [Q16_swap12]; exact h.pos, by
  rw [Q16_swap12]; linarith [h.lt]⟩
theorem x0 : 0 < x := by linarith [h.hx]
theorem p0 : 0 < p := by linarith [h.hp]
theorem q0 : 0 < q := by linarith [h.hq]
theorem t0 : 0 < √(Q16 x p q) := Real.sqrt_pos.2 h.pos
theorem t2 : √(Q16 x p q) ^ 2 = Q16 x p q := Real.sq_sqrt h.pos.le
theorem R0 : 0 < cR x p q := by
  have := h.x0; have := h.p0; have := h.q0; have := h.t0
  unfold cR; positivity
theorem R2 : cR x p q ^ 2 = x ^ 2 * p ^ 2 * q ^ 2 / Q16 x p q := by
  unfold cR; rw [div_pow, h.t2]; ring
theorem R2lt : cR x p q ^ 2 < 2 := by rw [h.R2, div_lt_iff₀ h.pos]; exact h.lt
theorem Rlt : cR x p q < √2 := Real.lt_sqrt_of_sq_lt h.R2lt
theorem acute : 0 < p ^ 2 + q ^ 2 - x ^ 2 := by
  have h1 : Q16 x p q ≤ 4 * p ^ 2 * q ^ 2 := by
    have := sq_nonneg (p ^ 2 + q ^ 2 - x ^ 2); unfold Q16; nlinarith
  have hp := h.p0; have hq := h.q0
  have h2 : x ^ 2 < 8 := by
    have h3 := h.lt
    have : p ^ 2 * q ^ 2 * x ^ 2 < p ^ 2 * q ^ 2 * 8 := by nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  nlinarith [h.hp, h.hq]
/-- the distance from the circumcenter to the side `x` -/
theorem y_eq : √(cR x p q ^ 2 - (x / 2) ^ 2) = x * (p ^ 2 + q ^ 2 - x ^ 2) / (2 * √(Q16 x p q)) := by
  have := h.acute; have := h.t0; have := h.x0
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), h.R2]
  have h2 := h.t2
  have h0 := h.pos
  rw [← sq, div_pow, mul_pow, mul_pow, h2]
  field_simp
  unfold Q16; ring
theorem y0 : 0 < √(cR x p q ^ 2 - (x / 2) ^ 2) := by
  have := h.acute; have := h.t0; have := h.x0
  rw [h.y_eq]; positivity
theorem ysq : √(cR x p q ^ 2 - (x / 2) ^ 2) ^ 2 = cR x p q ^ 2 - (x / 2) ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.1 h.y0).le
theorem hltR : x / 2 < cR x p q := by
  have := Real.sqrt_pos.1 h.y0
  exact lt_of_pow_lt_pow_left₀ 2 h.R0.le (by linarith)
theorem H0 : 0 < √(2 - cR x p q ^ 2) := Real.sqrt_pos.2 (by linarith [h.R2lt])
theorem Hsq : √(2 - cR x p q ^ 2) ^ 2 = 2 - cR x p q ^ 2 := Real.sq_sqrt (by linarith [h.R2lt])

theorem dih_eq : pyrDih x p q = gapAng (cR x p q) (x / 2) := by
  have hr2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx := h.x0
  have ht := h.t0
  have hs : 0 < 2 - (x / 2) ^ 2 := by
    have := Real.sqrt_pos.1 h.y0; linarith [h.R2lt]
  have hs0 := Real.sqrt_pos.2 hs
  unfold gapAng
  rw [← arccos_eq_arctan h.y0 h.H0 hs0 (by rw [Real.sq_sqrt hs.le, h.ysq, h.Hsq]; ring), h.y_eq]
  unfold pyrDih dih
  congr 1
  have e1 : rad2 x √2 √2 = 2 - (x / 2) ^ 2 := by
    unfold rad2 axial; rw [hr2]; field_simp; ring
  have e2 : perp x p q √2 √2 √2 = (p ^ 2 + q ^ 2 - x ^ 2) / 4 := by
    unfold perp axial; rw [hr2]; field_simp; ring
  have e3 : √(rad2 x p q) = √(Q16 x p q) / (2 * x) := by
    rw [rad2_eq hx, Real.sqrt_div h.pos.le, show 4 * x ^ 2 = (2 * x) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul (by rw [rad2_eq hx]; have := h.pos; positivity), e1, e2, e3]
  field_simp
  ring

theorem vol_eq : pyrVol x p q = (x / 2 * √(cR x p q ^ 2 - (x / 2) ^ 2)
    + p / 2 * √(cR x p q ^ 2 - (p / 2) ^ 2) + q / 2 * √(cR x p q ^ 2 - (q / 2) ^ 2))
      * √(2 - cR x p q ^ 2) / 3 := by
  have hr2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx := h.x0
  have ht := h.t0
  have h2 := h.t2
  have e1 := h.y_eq
  have e2 := h.swap23.y_eq
  have e3 := h.swap12.y_eq
  rw [cR_swap23, Q16_swap23] at e2
  rw [cR_swap12, Q16_swap12] at e3
  rw [e1, e2, e3]
  have e4 : x / 2 * (x * (p ^ 2 + q ^ 2 - x ^ 2) / (2 * √(Q16 x p q)))
      + p / 2 * (p * (x ^ 2 + q ^ 2 - p ^ 2) / (2 * √(Q16 x p q)))
      + q / 2 * (q * (p ^ 2 + x ^ 2 - q ^ 2) / (2 * √(Q16 x p q))) = √(Q16 x p q) / 4 := by
    field_simp
    rw [h2]; unfold Q16; ring
  rw [e4]
  have e5 : tetW x p q √2 √2 √2 = √(Q16 x p q) / 2 * √(2 - cR x p q ^ 2) := by
    rw [tetW_eq hx, show √(Q16 x p q) / 2 * √(2 - cR x p q ^ 2) =
      √(Q16 x p q / 4 * (2 - cR x p q ^ 2)) by
        rw [Real.sqrt_mul (by have := h.pos; positivity), Real.sqrt_div h.pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    congr 1
    have h0 := h.pos.ne'
    rw [h.R2, show Q16 x p q / 4 * (2 - x ^ 2 * p ^ 2 * q ^ 2 / Q16 x p q) =
      Q16 x p q / 2 - x ^ 2 * p ^ 2 * q ^ 2 / 4 by field_simp; ring]
    unfold rad2 perp axial Q16; rw [hr2]; field_simp; ring
  unfold pyrVol
  rw [e5]; ring

/-- The angle at the edge to the apex, cut by the plane through the height. -/
theorem apex_eq : dih √2 p √2 x √2 q =
    (π / 2 - arctan (x / 2 * √(2 - cR x p q ^ 2) / (√2 * √(cR x p q ^ 2 - (x / 2) ^ 2))))
    + (π / 2 - arctan (p / 2 * √(2 - cR x p q ^ 2) / (√2 * √(cR x p q ^ 2 - (p / 2) ^ 2)))) := by
  have hr2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 < √2 := by positivity
  have hx := h.x0
  have hp := h.p0
  have hH := h.H0
  have hH2 := h.Hsq
  have y1 := h.y0
  have y1' := h.ysq
  have y2 := h.swap23.y0
  have y2' := h.swap23.ysq
  have e1 := h.y_eq
  have e2 := h.swap23.y_eq
  have hR := h.R0
  have hR2 := h.R2
  rw [cR_swap23] at y2 y2' e2
  rw [Q16_swap23] at e2
  -- the product of the two distances
  have hyy : √(cR x p q ^ 2 - (x / 2) ^ 2) * √(cR x p q ^ 2 - (p / 2) ^ 2) =
      x * p / 4 - cR x p q ^ 2 * (x ^ 2 + p ^ 2 - q ^ 2) / (2 * x * p) := by
    have h2 := h.t2
    have h0 := h.pos
    rw [e1, e2, div_mul_div_comm, show 2 * √(Q16 x p q) * (2 * √(Q16 x p q)) = 4 * Q16 x p q by
      rw [← h2, Real.sqrt_sq h.t0.le]; ring, hR2]
    field_simp
    unfold Q16; ring
  have hs : 0 < 2 - (x / 2) ^ 2 := by nlinarith [h.R2lt]
  have hs' : 0 < 2 - (p / 2) ^ 2 := by nlinarith [h.R2lt]
  generalize √(cR x p q ^ 2 - (x / 2) ^ 2) = y at *
  generalize √(cR x p q ^ 2 - (p / 2) ^ 2) = y' at *
  generalize √(2 - cR x p q ^ 2) = H at *
  generalize cR x p q = R at *
  -- sine and cosine of one part
  have part : ∀ u w : ℝ, 0 < u → 0 < w → w ^ 2 = R ^ 2 - u ^ 2 → 0 < 2 - u ^ 2 →
      cos (π / 2 - arctan (u * H / (√2 * w))) = u * H / (R * √(2 - u ^ 2)) ∧
      sin (π / 2 - arctan (u * H / (√2 * w))) = √2 * w / (R * √(2 - u ^ 2)) := by
    intro u w hu hw hw2 hu2
    have hs := Real.sqrt_pos.2 hu2
    have hq : √(1 + (u * H / (√2 * w)) ^ 2) = R * √(2 - u ^ 2) / (√2 * w) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      rw [← sq, div_pow, div_pow, mul_pow R, Real.sq_sqrt hu2.le, mul_pow √2, hr2]
      field_simp
      rw [hw2, hH2]; ring
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hq]
    constructor <;> field_simp
  obtain ⟨c1, s1⟩ := part (x / 2) y (by positivity) y1 y1' hs
  obtain ⟨c2, s2⟩ := part (p / 2) y' (by positivity) y2 y2' hs'
  have a1 : 0 < arctan (x / 2 * H / (√2 * y)) := Real.arctan_pos.2 (by positivity)
  have a2 : 0 < arctan (p / 2 * H / (√2 * y')) := Real.arctan_pos.2 (by positivity)
  have b1 := Real.arctan_lt_pi_div_two (x / 2 * H / (√2 * y))
  have b2 := Real.arctan_lt_pi_div_two (p / 2 * H / (√2 * y'))
  rw [← Real.arccos_cos (x := _ + _) (by linarith) (by linarith), Real.cos_add, c1, c2, s1, s2]
  unfold dih
  congr 1
  have r1 : rad2 √2 p √2 = 2 * (p / 2) ^ 2 * (2 - (p / 2) ^ 2) := by
    unfold rad2 axial; rw [div_pow, mul_pow, hr2]; ring
  have r2 : rad2 √2 x √2 = 2 * (x / 2) ^ 2 * (2 - (x / 2) ^ 2) := by
    unfold rad2 axial; rw [div_pow, mul_pow, hr2]; ring
  have r3 : perp √2 p √2 x √2 q = (p ^ 2 + x ^ 2 - q ^ 2) / 2 - p ^ 2 * x ^ 2 / 8 := by
    unfold perp axial; rw [div_mul_div_comm, show 2 * √2 * (2 * √2) = 4 * √2 ^ 2 by ring, hr2]; ring
  have r4 : √(rad2 √2 p √2 * rad2 √2 x √2) = p * x / 2 * (√(2 - (p / 2) ^ 2) * √(2 - (x / 2) ^ 2)) := by
    rw [r1, r2, Real.sqrt_eq_iff_mul_self_eq_of_pos (by
      have := Real.sqrt_pos.2 hs; have := Real.sqrt_pos.2 hs'; positivity)]
    rw [← sq, mul_pow, mul_pow √(2 - (p / 2) ^ 2), Real.sq_sqrt hs.le, Real.sq_sqrt hs'.le]; ring
  rw [r3, r4]
  have hs0 := Real.sqrt_pos.2 hs
  have hs0' := Real.sqrt_pos.2 hs'
  have : x / 2 * H / (R * √(2 - (x / 2) ^ 2)) * (p / 2 * H / (R * √(2 - (p / 2) ^ 2)))
      - √2 * y / (R * √(2 - (x / 2) ^ 2)) * (√2 * y' / (R * √(2 - (p / 2) ^ 2))) =
      (x * p / 4 * H ^ 2 - √2 ^ 2 * (y * y')) / (R ^ 2 * (√(2 - (x / 2) ^ 2) * √(2 - (p / 2) ^ 2))) := by
    generalize √(2 - (x / 2) ^ 2) = m at *
    generalize √(2 - (p / 2) ^ 2) = n at *
    field_simp
    ring
  rw [this, hyy, hH2, hr2]
  field_simp
  ring

theorem solid_eq : pyrSolid x p q = gapOmega (cR x p q) (x / 2) + gapOmega (cR x p q) (p / 2) := by
  have hx := h.x0
  have hp := h.p0
  have d1 := h.dih_eq
  have d2 := h.swap23.dih_eq
  rw [cR_swap23] at d2
  have y2 := h.swap23.y0
  have y2' := h.swap23.ysq
  have l2 := h.swap23.hltR
  rw [cR_swap23] at y2 y2' l2
  have o1 := omega_eq (by positivity) h.hltR h.y0 h.H0 h.ysq h.Hsq
  have o2 := omega_eq (by positivity) l2 y2 h.H0 y2' h.Hsq
  unfold pyrSolid solidA
  rw [h.apex_eq]
  unfold pyrDih at d1 d2
  rw [d1, d2]
  unfold gapOmega gapAng
  rw [o1, o2]; ring

theorem score_eq : pyrScore x p q = scoreSide (cR x p q) (x / 2) + scoreSide (cR x p q) (p / 2)
    + scoreSide (cR x p q) (q / 2) := by
  have h2 := h.swap23
  have h3 := h.swap12
  have hq : Tri q x p := h3.swap23.swap12.swap23
  have s1 := h.solid_eq
  have s2 : pyrSolid p q x = gapOmega (cR x p q) (p / 2) + gapOmega (cR x p q) (q / 2) := by
    rw [pyrSolid_symm, h3.solid_eq, cR_swap12]; ring
  have s3 : pyrSolid x q p = gapOmega (cR x p q) (x / 2) + gapOmega (cR x p q) (q / 2) := by
    rw [pyrSolid_symm, hq.solid_eq, cR_rot]
    ring
  have d2 : pyrDih p x q = gapAng (cR x p q) (p / 2) := by rw [h2.dih_eq, cR_swap23]
  have d3 : pyrDih q x p = gapAng (cR x p q) (q / 2) := by
    rw [hq.dih_eq, cR_rot]
  unfold pyrScore
  rw [s1, s2, s3, d2, d3, h.dih_eq, h.vol_eq]
  have k := K_eq
  unfold K at k
  rw [k x, k p, k q]
  unfold scoreSide
  ring

/-- The angles of the base. -/
theorem angles : ∃ α β γ : ℝ, 0 < α ∧ α < π / 2 ∧ 0 < β ∧ β < π / 2 ∧ 0 < γ ∧ γ < π / 2 ∧
    α + β + γ = π ∧ cR x p q * sin α = x / 2 ∧ cR x p q * sin β = p / 2 ∧
    cR x p q * sin γ = q / 2 := by
  have hx := h.x0
  have hp := h.p0
  have hq := h.q0
  have ht := h.t0
  have h2 := h.t2
  have ax := h.acute
  have ap := h.swap23.acute
  have aq := h.swap12.acute
  -- one angle
  have part : ∀ c s : ℝ, 0 < c → 0 < s → s ^ 2 + c ^ 2 = 1 →
      0 < arccos c ∧ arccos c < π / 2 ∧ sin (arccos c) = s ∧ cos (arccos c) = c := by
    intro c s hc hs h1
    have hc1 : c < 1 := by nlinarith
    refine ⟨Real.arccos_pos.2 hc1, Real.arccos_lt_pi_div_two.2 hc, ?_,
      Real.cos_arccos (by linarith) hc1.le⟩
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs.le]
  obtain ⟨a1, a2, a3, a4⟩ := part ((p ^ 2 + q ^ 2 - x ^ 2) / (2 * p * q)) (√(Q16 x p q) / (2 * p * q))
    (by positivity) (by positivity) (by
      rw [div_pow, h2]; field_simp; unfold Q16; ring)
  obtain ⟨b1, b2, b3, b4⟩ := part ((x ^ 2 + q ^ 2 - p ^ 2) / (2 * x * q)) (√(Q16 x p q) / (2 * x * q))
    (by positivity) (by positivity) (by
      rw [div_pow, h2]; field_simp; unfold Q16; ring)
  refine ⟨_, _, π - arccos ((p ^ 2 + q ^ 2 - x ^ 2) / (2 * p * q))
    - arccos ((x ^ 2 + q ^ 2 - p ^ 2) / (2 * x * q)), a1, a2, b1, b2, by linarith, ?_, by ring,
    ?_, ?_, ?_⟩
  · by_contra hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc) (by linarith)
    rw [sub_sub, Real.cos_pi_sub, Real.cos_add, a3, a4, b3, b4] at this
    have e : -((p ^ 2 + q ^ 2 - x ^ 2) / (2 * p * q) * ((x ^ 2 + q ^ 2 - p ^ 2) / (2 * x * q))
        - √(Q16 x p q) / (2 * p * q) * (√(Q16 x p q) / (2 * x * q))) =
        (p ^ 2 + x ^ 2 - q ^ 2) / (2 * x * p) := by
      rw [div_mul_div_comm (√(Q16 x p q)), ← sq, h2]; field_simp; unfold Q16; ring
    rw [e] at this
    have : 0 < (p ^ 2 + x ^ 2 - q ^ 2) / (2 * x * p) := by positivity
    linarith
  · rw [a3]; unfold cR; field_simp
  · rw [b3]; unfold cR; field_simp
  · rw [sub_sub, Real.sin_pi_sub, Real.sin_add, a3, a4, b3, b4]; unfold cR; field_simp; ring

end Tri

theorem hcrit_iff (x : ℝ) : HCrit (x / 2) ↔ Crit x := by
  unfold HCrit Crit; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem arcRate_eq (x : ℝ) : arcRate x = scoreTwo (x / 2) := by
  have := K_eq x
  unfold K at this
  unfold arcRate scoreTwo; rw [this]

open Classical in
theorem gapBounds_of_gapLemma : GapLemma → GapBounds := by
  rintro ⟨h1, h2, h3⟩
  have key : ∀ x p q, TriOK x p q → (triCount x p q = 0 → 0 ≤ pyrScore x p q) ∧
      (Crit x → 0.00815 * pyrDih x p q ≤ pyrCharge x p q) := by
    intro x p q hT
    have h := hT.tri
    obtain ⟨α, β, γ, a1, a2, b1, b2, c1, c2, hs, ea, eb, ec⟩ := h.angles
    have := h3 _ α β γ h.R0 h.Rlt a1 a2 b1 b2 c1 c2 hs (by rw [ea]; linarith [h.hx])
      (by rw [eb]; linarith [h.hp]) (by rw [ec]; linarith [h.hq])
    rw [ea, eb, ec, ← h.score_eq, ← h.dih_eq] at this
    have ip : (if HCrit (p / 2) then (1 : ℝ) else 0) = cr p := if_congr (hcrit_iff p) rfl rfl
    have iq : (if HCrit (q / 2) then (1 : ℝ) else 0) = cr q := if_congr (hcrit_iff q) rfl rfl
    rw [ip, iq] at this
    simp only [hcrit_iff] at this
    obtain ⟨g1, g2⟩ := this
    have hc := triCount_eq x p q
    have n1 := cr_nonneg x; have n2 := cr_nonneg p; have n3 := cr_nonneg q
    constructor
    · intro h0
      rw [h0, Nat.cast_zero] at hc
      refine g1 ?_ ?_ ?_ <;> intro hcr <;> have := cr_pos_of_crit hcr <;> linarith
    · intro hx
      have g := g2 hx
      rw [cr_pos_of_crit hx] at hc
      unfold pyrCharge
      rw [hc, le_div_iff₀ (by linarith)]
      exact g
  refine ⟨h1, ?_, ?_, fun x p q h => (key x p q h).1, fun x p q h => (key x p q h).2⟩
  · intro x hx hx2
    rw [arcRate_eq]
    exact (h2 (x / 2) (by linarith) (by linarith)).1
  · intro x hx
    have : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [arcRate_eq]
    exact (h2 (x / 2) (by linarith [hx.1]) (by linarith [hx.2])).2 ((hcrit_iff x).2 hx)

end Vol
end KeplerHand
