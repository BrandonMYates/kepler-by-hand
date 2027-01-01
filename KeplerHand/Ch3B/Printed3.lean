module

public import KeplerHand.Ch3B.FreeHH

/-! Section 3, "The right-position values": the printed intermediate claims.
`ρ = √2/3`, `M = M₀+sa+.26y`, `M₀ = w+1.46`, `y = (b+c)/2`, `q = (b-c)/(2-b-c)`. -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y t : ℝ}

theorem num_169 : (0.169:ℝ) < 0.1964 - 0.103 * 0.26 := by norm_num
theorem rho_num : 0.4714045 ≤ √2 / 3 ∧ √2 / 3 ≤ 0.4714046 := by
  have l : 1.4142135 ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have u : √2 ≤ 1.4142136 := by rw [sqrt_le_left (by norm_num)]; norm_num
  constructor <;> linarith

/-- the transfer at `v` is at least `.295ε(.5+y-v) - .4425bc` -/
theorem transfer_v (T : TrigLib) (h : Two a b c X Y) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    0.295 * ε * (0.5 + (b + c) / 2 - (X + Y - 1)) - 0.4425 * (b * c)
      ≤ 0.295 * ε * (contact (1 + b) (1 + c) - (X + Y - 1)) := by
  obtain ⟨k1, k2, -⟩ := contact_free_le T h.toLifts
  have := mul_nonneg h.h₂ h.h₃
  rcases hε with rfl | rfl <;> linarith

theorem v_upper (h : Two a b c X Y) :
    X + Y - 1 ≤ a + (b + c) / 2 - 2.2 * a * ((b + c) / 2) := by linarith [h.vhi]
/-- `v² ≥ (a+y-3ay)² ≥ a²+y²` -/
theorem v_sq {a y v : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hv : a + y - 3 * a * y ≤ v) :
    (a + y - 3 * a * y) ^ 2 ≤ v ^ 2 ∧ a ^ 2 + y ^ 2 ≤ (a + y - 3 * a * y) ^ 2 := by
  have hay := mul_nonneg ha hy
  have h0 : 0 ≤ a + y - 3 * a * y := by nlinarith
  refine ⟨by gcongr, ?_⟩
  nlinarith [mul_nonneg hay (by linarith : 0 ≤ 0.26 - a - y), mul_nonneg hay hay]

/-- the combined correction from `Z₀ - (π-A)` and `-.295 ε v` -/
theorem correction {a y v M0 s M ρ ε q : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hs0 : 0 ≤ s) (hM0 : 0 ≤ M0) (hρ : 0 ≤ ρ) (hρε : 0 ≤ M0 * ρ + 0.295 * ε)
    (hM : M = M0 + s * a + 0.26 * y)
    (hv0 : a + y - 3 * a * y ≤ v) (hv1 : v ≤ a + y - 2.2 * a * y) :
    -(M0 * ρ + 0.295 * ε) * (a + y - 2.2 * a * y) - ρ * (s * a + 0.26 * y) * (a + y)
        + 0.169 * M0 * (a ^ 2 + y ^ 2) + 0.169 * s * a ^ 3 - 0.16 * M * q ^ 2
      ≤ -(M * (ρ * v - 0.169 * v ^ 2 + 0.16 * q ^ 2)) - 0.295 * ε * v := by
  obtain ⟨k1, k2⟩ := v_sq ha hy hs hv0
  have hay := mul_nonneg ha hy
  have e1 := mul_le_mul_of_nonneg_left hv1 hρε
  have e2 := mul_le_mul_of_nonneg_left (by linarith : v ≤ a + y) (by positivity : 0 ≤ ρ * (s * a + 0.26 * y))
  have e3 := mul_le_mul_of_nonneg_left (k2.trans k1) hM0
  have e4 := mul_le_mul_of_nonneg_left (k2.trans k1) (by positivity : 0 ≤ s * a)
  have e5 : 0 ≤ s * a * y ^ 2 := by positivity
  have e6 : 0 ≤ y * v ^ 2 := by positivity
  rw [hM]; linarith

theorem q_sq (h : Two a b c X Y) :
    ((b - c) / (2 - b - c)) ^ 2 = (((b + c) / 2) ^ 2 - b * c) / (1 - (b + c) / 2) ^ 2 := by
  have h1 : 2 - b - c ≠ 0 := by linarith [h.sum, h.h₁]
  have h2 : 1 - (b + c) / 2 ≠ 0 := by linarith [h.sum, h.h₁]
  have h3 : 2 - (b + c) ≠ 0 := by linarith [h.sum, h.h₁]
  rw [show 2 - b - c = 2 * (1 - (b + c) / 2) by ring]
  field_simp; ring
theorem chi_num :
    0.16 * ((1 + 1.46) + 0.26 * 0.13) / 0.87 ^ 2 < (0.528:ℝ) ∧
    0.16 * ((1.46 + 1.46) + 0.26 * 0.13) / 0.87 ^ 2 < (0.632:ℝ) ∧ (0.4425:ℝ) < 0.528 ∧
    (0.4425:ℝ) < 0.632 := by norm_num

/-- `.16 M q² + .4425 bc ≤ χy² + .16 s a y²/.87²` -/
theorem chi_loss {a y p M0 s M χ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hM0 : 0 ≤ M0) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 0.13) (hp0 : 0 ≤ p) (hp : p ≤ y ^ 2) (hM : M = M0 + s * a + 0.26 * y)
    (h1 : 0.16 * (M0 + 0.26 * 0.13) / 0.87 ^ 2 ≤ χ) (h2 : 0.4425 ≤ χ) :
    0.16 * M * ((y ^ 2 - p) / (1 - y) ^ 2) + 0.4425 * p
      ≤ χ * y ^ 2 + 0.16 * s * a * y ^ 2 / 0.87 ^ 2 := by
  have he : 0 ≤ y ^ 2 - p := by linarith
  have hM' : 0 ≤ M := by rw [hM]; positivity
  have k0 : (y ^ 2 - p) / (1 - y) ^ 2 ≤ (y ^ 2 - p) / 0.87 ^ 2 := by gcongr; linarith
  have k1 := mul_le_mul_of_nonneg_left k0 (by positivity : 0 ≤ 0.16 * M)
  have k2 : 0.16 * (M0 + 0.26 * y) / 0.87 ^ 2 * (y ^ 2 - p) ≤ χ * (y ^ 2 - p) := by
    apply mul_le_mul_of_nonneg_right _ he
    refine le_trans ?_ h1; gcongr
  have k3 := mul_le_mul_of_nonneg_right h2 hp0
  have k4 : 0.16 * s * a / 0.87 ^ 2 * (y ^ 2 - p) ≤ 0.16 * s * a / 0.87 ^ 2 * y ^ 2 := by
    gcongr; linarith
  have e : 0.16 * M * ((y ^ 2 - p) / 0.87 ^ 2) =
      0.16 * (M0 + 0.26 * y) / 0.87 ^ 2 * (y ^ 2 - p) + 0.16 * s * a / 0.87 ^ 2 * (y ^ 2 - p) := by
    rw [hM]; ring
  rw [e] at k1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (0.87 ^ 2)⁻¹ := ⟨_, rfl⟩
  simp only [div_eq_mul_inv, ← hκ] at k1 k2 k4 ⊢
  linarith

/-- the net coefficient of `ay` covers the term in `a y²` -/
theorem ay_cover {y : ℝ} (_ : 0 ≤ y) (hy : y ≤ 0.13) :
    0.16 * 0.72 * y / 0.87 ^ 2 ≤ 2.2 * ((1 + 1.46) * (√2 / 3) + 0.295) - √2 / 3 * (0.72 + 0.26) ∧
    0.16 * 0.26 * y / 0.87 ^ 2 ≤ 2.2 * ((1.46 + 1.46) * (√2 / 3) - 0.295) - √2 / 3 * (0.26 + 0.26) := by
  obtain ⟨r0, r1⟩ := rho_num
  constructor <;> (rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)

/-- `R₀`: the score at `v` without the skew term. `w`, `s`, `p` belong to the free corner. -/
noncomputable def R0 (w s p ε a b c X Y : ℝ) : ℝ :=
  (w + 1.46 + s * a + 0.26 * ((b + c) / 2)) * ang (X + Y - 1) X Y
    - (w + 2.92 + s * a + 0.52 * ((b + c) / 2)) * Astar + p * a + 1.596 * ((b + c) / 2)
    + 0.295 * ε * (contact (1 + b) (1 + c) - (X + Y - 1))

/-- the first displayed lower bound for `R₀` -/
noncomputable def R0low (w s p ε χ a y : ℝ) : ℝ :=
  w * (π - 2 * Astar) - 1.46 * (3 * Astar - π) + 0.1475 * ε
    + (s * (π - 2 * Astar) + p - (w + 1.46) * (√2 / 3) - 0.295 * ε) * a
    + (1.596 - 0.26 * (3 * Astar - π) - (w + 1.46) * (√2 / 3)) * y
    + (0.169 * (w + 1.46) - √2 / 3 * s) * a ^ 2
    + (0.169 * (w + 1.46) - 0.26 * (√2 / 3) - χ) * y ^ 2 + 0.169 * s * a ^ 3

theorem R0_ge (T : TrigLib) (h : Two a b c X Y) {w s p ε χ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : 1 ≤ w) (hs0 : 0 ≤ s) (hχ : 0.16 * ((w + 1.46) + 0.26 * 0.13) / 0.87 ^ 2 ≤ χ)
    (hχ2 : 0.4425 ≤ χ)
    (hay : 0.16 * s * ((b + c) / 2) / 0.87 ^ 2 ≤
      2.2 * ((w + 1.46) * (√2 / 3) + 0.295 * ε) - √2 / 3 * (s + 0.26)) :
    R0low w s p ε χ a ((b + c) / 2) ≤ R0 w s p ε a b c X Y := by
  obtain ⟨r0, r1⟩ := rho_num
  have ha := h.h₁
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hs : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith [h.sum]
  have hp0 := mul_nonneg h.h₂ h.h₃
  have hp : b * c ≤ ((b + c) / 2) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have tr := transfer_v T h hε
  have hvhi := v_upper h
  have hvlo : a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ X + Y - 1 := by linarith [h.vlo]
  have Z := Z0_ge h
  have hq := q_sq h
  unfold R0low R0
  generalize (b - c) / (2 - b - c) = q at *
  generalize (b + c) / 2 = y at *
  have hρε : 0 ≤ (w + 1.46) * (√2 / 3) + 0.295 * ε := by
    have : 2.46 * 0.4714045 ≤ (w + 1.46) * (√2 / 3) := by gcongr; linarith
    rcases hε with rfl | rfl <;> linarith
  have C := correction (q := q) ha hy0 hs hs0 (by linarith : 0 ≤ w + 1.46) (by positivity : 0 ≤ √2 / 3) hρε rfl
    hvlo hvhi
  have X1 := chi_loss ha hs0 (by linarith : 0 ≤ w + 1.46) hy0 hy1 hp0 hp rfl hχ hχ2
  rw [← hq] at X1
  have hM : 0 ≤ w + 1.46 + s * a + 0.26 * y := by positivity
  have k1 := mul_le_mul_of_nonneg_left Z hM
  have k2 := mul_le_mul_of_nonneg_right hay (mul_nonneg ha hy0)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (0.87 ^ 2)⁻¹ := ⟨_, rfl⟩
  simp only [div_eq_mul_inv _ ((0.87:ℝ) ^ 2), ← hκ] at X1 k2
  linarith

/-- the second displayed line, both cases -/
theorem R0low_L {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0.02229 - 0.023 * a + 0.076 * a ^ 2 + 0.121 * a ^ 3 + 0.293 * y - 0.235 * y ^ 2
      ≤ R0low 1 0.72 0.943 1 0.528 a y := by
  obtain ⟨r0, r1⟩ := rho_num
  have p0 := pi_gt; have A1 := Astar_lt
  have q2 := sq_nonneg a; have q3 : 0 ≤ a ^ 3 := by positivity
  have q4 := sq_nonneg y
  have c1 : (-0.023:ℝ) ≤ 0.72 * (π - 2 * Astar) + 0.943 - (1 + 1.46) * (√2 / 3) - 0.295 * 1 := by linarith
  have c2 : (0.293:ℝ) ≤ 1.596 - 0.26 * (3 * Astar - π) - (1 + 1.46) * (√2 / 3) := by linarith
  have c3 : (0.076:ℝ) ≤ 0.169 * (1 + 1.46) - √2 / 3 * 0.72 := by linarith
  have c4 : (-0.235:ℝ) ≤ 0.169 * (1 + 1.46) - 0.26 * (√2 / 3) - 0.528 := by linarith
  have := mul_le_mul_of_nonneg_right c1 ha
  have := mul_le_mul_of_nonneg_right c2 hy
  have := mul_le_mul_of_nonneg_right c3 q2
  have := mul_le_mul_of_nonneg_right c4 q4
  unfold R0low; linarith
theorem R0low_H {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0.03994 - 0.107 * a + 0.076 * y + 0.37 * a ^ 2 - 0.262 * y ^ 2
      ≤ R0low 1.46 0.26 0.798 (-1) 0.632 a y := by
  obtain ⟨r0, r1⟩ := rho_num
  have p0 := pi_gt; have A1 := Astar_lt
  have q2 := sq_nonneg a; have q3 : 0 ≤ a ^ 3 := by positivity
  have q4 := sq_nonneg y
  have c1 : (-0.107:ℝ) ≤ 0.26 * (π - 2 * Astar) + 0.798 - (1.46 + 1.46) * (√2 / 3) - 0.295 * (-1) := by linarith
  have c2 : (0.076:ℝ) ≤ 1.596 - 0.26 * (3 * Astar - π) - (1.46 + 1.46) * (√2 / 3) := by linarith
  have c3 : (0.37:ℝ) ≤ 0.169 * (1.46 + 1.46) - √2 / 3 * 0.26 := by linarith
  have c4 : (-0.262:ℝ) ≤ 0.169 * (1.46 + 1.46) - 0.26 * (√2 / 3) - 0.632 := by linarith
  have := mul_le_mul_of_nonneg_right c1 ha
  have := mul_le_mul_of_nonneg_right c2 hy
  have := mul_le_mul_of_nonneg_right c3 q2
  have := mul_le_mul_of_nonneg_right c4 q4
  unfold R0low; linarith

/-- `σ = M - 2.66(1+v)^{1/4} + .295 ε F₀` -/
noncomputable def sig (w s ε a b c X Y : ℝ) : ℝ :=
  w + 1.46 + s * a + 0.26 * ((b + c) / 2) - 2.66 * (1 + (X + Y - 1)) ^ (1 / 4 : ℝ)
    + 0.295 * ε * √(gramD (X + Y - 1) X Y)

/-- **(S4)**, for the actual quantities -/
theorem S4_LHH (T : TrigLib) (h : Two a b c X Y) :
    let y := (b + c) / 2
    0.02229 - 0.023 * a + 0.076 * a ^ 2 + 0.121 * a ^ 3 + 0.293 * y - 0.235 * y ^ 2
      ≤ R0 1 0.72 0.943 1 a b c X Y ∧
    0.0085 - 0.05 * a - 0.52 * y + 0.077 * a ^ 2 ≤ sig 1 0.72 1 a b c X Y ∧
    sig 1 0.72 1 a b c X Y ≤ 0.0086 + 0.022 * y := by
  intro y
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hs : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith [h.sum]
  obtain ⟨n1, -, n3, -⟩ := chi_num
  have hay := (ay_cover hy0 hy1).1
  refine ⟨(R0low_L h.h₁ hy0).trans (R0_ge T h (Or.inl rfl) le_rfl (by norm_num) n1.le n3.le
    (by linarith)), ?_⟩
  obtain ⟨p0, p1⟩ := quarter_par h.v0 h.v1
  obtain ⟨f0, f1⟩ := F0_par h
  obtain ⟨o0, o1, -, -⟩ := omega_bounds
  obtain ⟨d0, d1, -, -⟩ := sig_disp (a := a) o0 o1 p0 p1 f0 f1
  rw [omega_mul] at d0 d1
  obtain ⟨g0, g1⟩ := sig_poly_L h.h₁ hy0 hs o0 o1 (by linarith [h.vlo]) h.vlin h.va h.v1 d0 d1
  simp only [sig, y]
  constructor <;> linarith
theorem S4_HHH (T : TrigLib) (h : Two a b c X Y) :
    let y := (b + c) / 2
    0.03994 - 0.107 * a + 0.076 * y + 0.37 * a ^ 2 - 0.262 * y ^ 2
      ≤ R0 1.46 0.26 0.798 (-1) a b c X Y ∧
    0.03994 - 0.107 * a + 0.37 * a ^ 2 ≤ R0 1.46 0.26 0.798 (-1) a b c X Y ∧
    -0.006 ≤ sig 1.46 0.26 (-1) a b c X Y ∧
    sig 1.46 0.26 (-1) a b c X Y ≤ 0.0515 - 0.117 * a := by
  intro y
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  have hs : a + 2 * ((b + c) / 2) ≤ 0.26 := by linarith [h.sum]
  obtain ⟨-, n2, -, n4⟩ := chi_num
  have hay := (ay_cover hy0 hy1).2
  have R := (R0low_H h.h₁ hy0).trans (R0_ge T h (Or.inr rfl) (by norm_num) (by norm_num) n2.le n4.le
    (by linarith))
  have hy2 : 0 ≤ (b + c) / 2 * (0.076 - 0.262 * ((b + c) / 2)) := mul_nonneg hy0 (by linarith)
  refine ⟨R, by linarith, ?_⟩
  obtain ⟨p0, p1⟩ := quarter_par h.v0 h.v1
  obtain ⟨f0, f1⟩ := F0_par h
  obtain ⟨o0, o1, -, -⟩ := omega_bounds
  obtain ⟨-, -, d0, d1⟩ := sig_disp (a := a) o0 o1 p0 p1 f0 f1
  rw [omega_mul] at d0 d1
  obtain ⟨g0, g1⟩ := sig_poly_H h.h₁ hy0 hs o0 o1 (by linarith [h.vlo]) h.vlin h.v1 d0 d1
  simp only [sig]
  constructor <;> linarith

/-- (S3) in this notation -/
theorem S3 (T : TrigLib) (h : Two a b c X Y) (ht : TriDots t X Y) {w s p ε : ℝ} :
    let L := ang t X Y - ang (X + Y - 1) X Y
    let J := (1 + t) ^ (1 / 4 : ℝ) * sgnAng t X Y + (1 + (X + Y - 1)) ^ (1 / 4 : ℝ) * L
    R0 w s p ε a b c X Y + sig w s ε a b c X Y * L + 2.66 * J
        - 0.295 * ε * (t - (X + Y - 1) + √(gramD (X + Y - 1) X Y) * L)
      ≤ VHH (w + s * a) (p * a + 0.798 * (b + c)) (0.295 * ε) b c
          (2.92 + 0.26 * (b + c) - 2.66 * (1 + t) ^ (1 / 4 : ℝ)) X Y t := by
  intro L J
  refine le_trans (le_of_eq ?_) (VHH_below T h ht (by ring))
  simp only [R0, sig, J, L]
  rw [show 1 + (X + Y - 1) = X + Y by ring]; ring

/-! ### The two other columns -/
/-- the alternating expansion of `(1+v)^{1/4}` through degree three -/
theorem quarter_alt {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 0.26) :
    (1 + v) ^ (1 / 4 : ℝ) ≤ 1 + v / 4 - 3 * v ^ 2 / 32 + 7 * v ^ 3 / 128 ∧
    1 + v / 4 - 3 * v ^ 2 / 32 + 7 * v ^ 3 / 128 ≤ 1 + v / 4 - 0.078 * v ^ 2 := by
  constructor
  · have hd : ∀ (α : ℝ) (x : ℝ), 0 ≤ x → HasDerivAt (fun x : ℝ => (1 + x) ^ α) (α * (1 + x) ^ (α - 1)) x := by
      intro α x hx
      have := ((hasDerivAt_id x).const_add 1).rpow_const (p := α) (Or.inl (by simp only [id]; linarith))
      refine this.congr_deriv ?_
      simp only [id]; ring
    have s2 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-7 / 4 : ℝ) ≥ 1 - 7 * x / 4 := by
      intro x hx
      have := le_of_deriv_nonneg (f := fun x : ℝ => (1 + x) ^ (-7 / 4 : ℝ) + 7 * x / 4) hx
        (fun y hy => (hd _ y hy.1).add (((hasDerivAt_id y).const_mul 7).div_const 4))
        (fun y hy => by
          have : (1 + y) ^ (-7 / 4 - 1 : ℝ) ≤ 1 :=
            rpow_le_one_of_one_le_of_nonpos (by linarith [hy.1]) (by norm_num)
          linarith)
      norm_num at this ⊢; linarith
    have s1 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-3 / 4 : ℝ) ≤ 1 - 3 * x / 4 + 21 * x ^ 2 / 32 := by
      intro x hx
      have := le_of_deriv_nonneg
        (f := fun x : ℝ => 1 - 3 * x / 4 + 21 * x ^ 2 / 32 - (1 + x) ^ (-3 / 4 : ℝ)) hx
        (fun y hy => ((((hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).const_mul 3).div_const 4)).add
          ((((hasDerivAt_id y).pow 2).const_mul 21).div_const 32))).sub (hd _ y hy.1))
        (fun y hy => by
          have := s2 y hy.1
          rw [show (-3 / 4 - 1 : ℝ) = -7 / 4 by norm_num]
          norm_num; linarith)
      norm_num at this ⊢; linarith
    have := le_of_deriv_nonneg
      (f := fun x : ℝ => 1 + x / 4 - 3 * x ^ 2 / 32 + 7 * x ^ 3 / 128 - (1 + x) ^ (1 / 4 : ℝ)) hv0
      (fun y hy => ((((((hasDerivAt_id y).div_const 4).const_add 1).sub
        ((((hasDerivAt_id y).pow 2).const_mul 3).div_const 32))).add
          ((((hasDerivAt_id y).pow 3).const_mul 7).div_const 128)).sub (hd _ y hy.1))
      (fun y hy => by
        have := s1 y hy.1
        rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num]
        norm_num; linarith)
    norm_num at this ⊢; linarith
  · nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.2 hv1)]

/-- `(1-v)√(1+v)` between the two parabolas, "square to bound" -/
theorem par_root {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 0.26) :
    1 - v / 2 - 0.625 * v ^ 2 ≤ (1 - v) * √(1 + v) ∧ (1 - v) * √(1 + v) ≤ 1 - v / 2 - 0.50 * v ^ 2 := by
  have h1 : 0 ≤ 1 - v := by linarith
  have e : (1 - v) * √(1 + v) = √((1 - v) ^ 2 * (1 + v)) := by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq h1]
  rw [e]
  constructor
  · apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg (pow_nonneg hv0 3) (sub_nonneg.2 hv1), pow_nonneg hv0 3]
  · rw [sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (v * (1 - v))]
/-- `√2 F₀ = (1-v)√(1+v) √(1-d²/(1-v)²)` -/
theorem F0_factor (h : Two a b c X Y) :
    √2 * √(gramD (X + Y - 1) X Y) = (1 - (X + Y - 1)) * √(1 + (X + Y - 1))
      * √(1 - (Y - X) ^ 2 / (1 - (X + Y - 1)) ^ 2) := by
  have h1 : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
  have h0 := h.v0
  have e : gramD (X + Y - 1) X Y * 2 = (1 - (X + Y - 1)) ^ 2 * (1 + (X + Y - 1))
      * (1 - (Y - X) ^ 2 / (1 - (X + Y - 1)) ^ 2) := by
    field_simp; unfold gramD; ring
  rw [← sqrt_mul (by norm_num), mul_comm 2, e, sqrt_mul (by positivity), sqrt_mul (by positivity),
    sqrt_sq h1.le]
/-- `|d|/(1-v) ≤ |q| ≤ y/.87` -/
theorem d_le_q (h : Two a b c X Y) :
    |Y - X| / (1 - (X + Y - 1)) ≤ |(b - c) / (2 - b - c)| ∧
    |(b - c) / (2 - b - c)| ≤ (b + c) / 2 / 0.87 := by
  have h1 : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
  have h2 : 0 < 2 - b - c := by linarith [h.sum, h.h₁]
  rw [abs_div, abs_of_pos h2]
  constructor
  · rw [div_le_div_iff₀ h1 h2]; have := h.dq; linarith
  · have : |b - c| ≤ b + c := abs_le.2 ⟨by linarith [h.h₂, h.h₃], by linarith [h.h₂, h.h₃]⟩
    rw [div_div, div_le_div_iff₀ h2 (by norm_num)]
    have hb := h.h₂; have hc := h.h₃
    calc |b - c| * (2 * 0.87) ≤ (b + c) * (2 * 0.87) := by gcongr
      _ ≤ (b + c) * (2 - b - c) := by gcongr; linarith [h.sum, h.h₁]
theorem sqrt_504 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ (0.13 / 0.87) ^ 2) : 1 - √(1 - z) ≤ 0.504 * z := by
  have h2 : z ≤ 0.0224 := h1.trans (by norm_num)
  have : 1 - 0.504 * z ≤ √(1 - z) := by apply le_sqrt_of_sq_le; nlinarith
  linarith
/-- the lower bound of the second line by these steps -/
theorem F0_par_low (h : Two a b c X Y) :
    1 - (X + Y - 1) / 2 - 0.625 * (X + Y - 1) ^ 2 - 0.70 * ((b + c) / 2) ^ 2
      ≤ √2 * √(gramD (X + Y - 1) X Y) := by
  have h1 : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have hy1 : (b + c) / 2 ≤ 0.13 := by linarith [h.h₁, h.sum]
  obtain ⟨d1, d2⟩ := d_le_q h
  obtain ⟨p1, p2⟩ := par_root h.v0 h.v1
  rw [F0_factor h]
  obtain ⟨z, hz⟩ : ∃ z, z = (Y - X) ^ 2 / (1 - (X + Y - 1)) ^ 2 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ ((b + c) / 2 / 0.87) ^ 2 := by
    have : z = (|Y - X| / (1 - (X + Y - 1))) ^ 2 := by rw [hz, div_pow, sq_abs]
    rw [this]; exact pow_le_pow_left₀ (by positivity) (d1.trans d2) 2
  have z2 := sqrt_504 z0 (z1.trans (by gcongr))
  rw [← hz]
  have g0 : 0 ≤ (1 - (X + Y - 1)) * √(1 + (X + Y - 1)) := by positivity
  have g1 : (1 - (X + Y - 1)) * √(1 + (X + Y - 1)) ≤ 1 := by nlinarith [h.v0]
  have k : (1 - (X + Y - 1)) * √(1 + (X + Y - 1)) * (1 - √(1 - z)) ≤ 1 * (0.504 * z) := by
    gcongr
    have : √(1 - z) ≤ 1 := by rw [sqrt_le_one]; linarith
    linarith
  have z3 : 0.504 * z ≤ 0.70 * ((b + c) / 2) ^ 2 := by
    rw [div_pow] at z1; norm_num at z1 ⊢; nlinarith [sq_nonneg ((b + c) / 2)]
  linarith

/-- `2 ∂₂c(x,z) = (1-(x²-1)/z²)/x ≥ (2-1.26²)/1.26 > .327` -/
theorem slope_formula {x z : ℝ} (hx : 1 ≤ x) (hx1 : x ≤ 1.26) (hz : 1 ≤ z) :
    HasDerivAt (fun z => 2 * contact x z) ((1 - (x ^ 2 - 1) / z ^ 2) / x) z ∧
    (2 - 1.26 ^ 2) / 1.26 ≤ (1 - (x ^ 2 - 1) / z ^ 2) / x ∧ (0.327:ℝ) < (2 - 1.26 ^ 2) / 1.26 := by
  have x0 : 0 < x := by linarith
  refine ⟨?_, ?_, by norm_num⟩
  · have := (contactDeriv z x (by linarith) x0).const_mul 2
    simp only [contact_comm x]
    refine this.congr_deriv ?_
    field_simp
  · have h1 : (x ^ 2 - 1) / z ^ 2 ≤ x ^ 2 - 1 := div_le_self (by nlinarith) (one_le_pow₀ hz)
    calc _ ≤ (2 - x ^ 2) / x := by
          rw [div_le_div_iff₀ (by norm_num) x0]; nlinarith [mul_nonneg x0.le (sub_nonneg.2 hx1)]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) x0.le

end KeplerHand.Supported
