module

public import KeplerHand.Ch8A

/-! Sections 8.1 and 8.2 of the paper: the printed numbers and formulas that are used only inside the
proofs of `Ch8A`, or in a slightly different form. Nothing depends on this file. -/

@[expose] public section

open Real
namespace KeplerHand.Hex.Printed
open Supported
open KeplerHand.Hex.Lab

/-! ### 8.1, the drawings. `A = 0`, `Rᵢ = 1 + i`, `Sᵢ = 7 + i` -/

/-- `ARᵢRᵢ₊₁` -/
def starA : Finset (Finset (Fin 13)) := {{0,1,2},{0,2,3},{0,3,4},{0,4,5},{0,5,6},{0,6,1}}
/-- the triangles `RᵢRᵢ₊₁ S_{o i}` across the edges of `R` -/
def across (o : Fin 6 → Fin 13) : Finset (Finset (Fin 13)) :=
  {{1,2,o 0},{2,3,o 1},{3,4,o 2},{4,5,o 3},{5,6,o 4},{6,1,o 5}}
/-- `S₀` inserted between `S₅, S₁` at `R₀` -/
def atR0 : Finset (Finset (Fin 13)) := {{1,12,7},{1,7,8}}

/-- `x = 1`: the outside vertices are `S₁,S₁,S₂,S₃,S₄,S₅`; the fan from `S₀` -/
theorem fan_drawing : ringFanFaces = starA ∪ across ![8,8,9,10,11,12] ∪ atR0 ∪
    {{3,8,9},{4,9,10},{5,10,11},{6,11,12}} ∪ {{7,8,9},{7,9,10},{7,10,11},{7,11,12}} := by decide +kernel
/-- `x = 1`: the ears `S₁, S₄` and the diagonal `S₀S₃` -/
theorem ears1_drawing : ringEars1Faces = starA ∪ across ![8,8,9,10,11,12] ∪ atR0 ∪
    {{3,8,9},{4,9,10},{5,10,11},{6,11,12}} ∪ {{7,8,9},{10,11,12},{7,9,10},{7,10,12}} := by decide +kernel
/-- `x = 2`: the thirds are `S₁,S₂,S₂,S₃,S₄,S₅`; the triangles inside `S` have subscripts
`123,450,013,034` -/
theorem ears2_drawing : ringEars2Faces = starA ∪ across ![8,9,9,10,11,12] ∪ atR0 ∪
    {{2,8,9},{4,9,10},{5,10,11},{6,11,12}} ∪ {{8,9,10},{11,12,7},{7,8,10},{7,10,11}} := by decide +kernel

/-- the degree-six `M` of the fan is adjacent to both `X`'s, each degree-five `M` to one `X`, and the
degree-four `M` of the ears to none -/
theorem adjacency : (nbX labFan ringFanFaces 1 = 2 ∧ degL ringFanFaces 1 = 6) ∧
    (∀ l F, Incid l F → ∀ i, l i = M → (degL F i = 5 → nbX l F i = 1) ∧ (degL F i = 4 → nbX l F i = 0)) := by
  refine ⟨by decide +kernel, fun l F h i hi => ?_⟩
  have := (h.atM i hi).1
  omega

/-- the three bounds for `M_v` -/
theorem Mv_bounds {l : Fin 13 → Lab} {F : Finset (Finset (Fin 13))} (hl : Incid l F) (i : Fin 13) :
    (l i = H → Mv l F i ≤ 0.89 * degL F i - 0.26 * Y (degL F i)) ∧
    (l i = X → Mv l F i = 4 * 0.94 - 0.95 * Y 4) ∧
    (l i = M → Mv l F i = degL F i - 0.72 * Y (degL F i) - 0.07 * nbX l F i) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold Mv <;> rw [h]
  · have : (prL l F i : ℝ) ≤ 2 * (890 * degL F i) := by exact_mod_cast (hl.atH i h).2
    simp only [sl]; linarith
  · obtain ⟨h1, h2⟩ := hl.atX i h
    rw [h1, h2]; simp only [sl]; norm_num
  · have : (prL l F i : ℝ) + 2 * (70 * nbX l F i) = 2 * (1000 * degL F i) := by
      exact_mod_cast (hl.atM i h).2
    simp only [sl]; linarith

/-- `B₁₃ = 22 (3𝒜 - π) - 4π` -/
theorem B13_eq : B 13 = 22 * (3 * Astar - π) - 4 * π := by unfold B; norm_num

/-! ### 8.2, pair concavity -/

/-- `|θ| ≤ φ < .984`, `φ = arccos √(.37/(2p))` -/
theorem phi_bound {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2) (ht : circT h x ≤ 0.63) :
    |x| ≤ arccos √(0.37 / (2 * (1 - h ^ 2))) ∧ arccos √(0.37 / (2 * (1 - h ^ 2))) < 0.984 := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c0 : 0 < cos |x| := cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x, pi_pos], hx⟩
  constructor
  · have : √(0.37 / (2 * (1 - h ^ 2))) ≤ cos |x| := by
      refine Real.sqrt_le_iff.2 ⟨c0.le, ?_⟩
      rw [div_le_iff₀ (by linarith), cos_abs]; unfold circT at ht; norm_num at *; linarith
    have := arccos_le_arccos this
    rwa [arccos_cos (abs_nonneg x) (by linarith [pi_pos])] at this
  · have n : arccos √(0.37 / 1.2062) < (0.984 : ℝ) := by num_bound
    refine (arccos_le_arccos (Real.sqrt_le_sqrt ?_)).trans_lt n
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)

/-- "At `-s` it has positive net curvature by `4(.589)(.70) > 2.367(.795)(.375)`"; "Its net curvature is
at least `2.44(.63)(.922)/.815² - 4(.589)(.387) > 1`" -/
theorem hm_numbers : (2.367 * 0.795 * 0.375 : ℝ) < 4 * 0.589 * 0.70 ∧
    (1 : ℝ) < 2.44 * 0.63 * 0.922 / 0.815 ^ 2 - 4 * 0.589 * 0.387 ∧ (0.37 : ℝ) < 0.63 ^ 2 := by norm_num

/-! ### 8.2, two contacts and one free side -/
theorem partial_num : 0.63 + 0.63 / √(1 - 0.63 ^ 2) < (1.45 : ℝ) := by num_bound

/-- `.0225 sin Z - .02` changes sign on `[𝒜, 2.348]` -/
theorem sign_change : 0 < 0.0225 * sin Astar - 0.02 ∧ 0.0225 * sin 2.348 - 0.02 < 0 := by
  constructor
  · have : sin Astar = √(1 - (1 / 3) ^ 2) := by unfold Astar; rw [sin_arccos]
    rw [this]; num_bound
  · num_bound

/-- `v ≤ .26`, `|d| ≤ .13` -/
theorem v_d {a b c X Y : ℝ} (h : Two a b c X Y) : X + Y - 1 ≤ 0.26 ∧ |Y - X| ≤ 0.13 := by
  refine ⟨h.v1, h.dabs.trans ?_⟩
  have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  have : |b - c| ≤ 0.26 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- (R3) as printed, `v = X' + Y' - 1`, `d = Y' - X'`, `δ = (W_j - W_k)/2`, `K = W_j + W_k` -/
theorem R3 (i j k : Lab) (a b c X Y t : ℝ) : Gd i j k a b c X Y t =
    -W i a + (W j b + W k c) * (1 + (X + Y - 1)) / (2 * (1 + t))
      + (W j b - W k c) / 2 * (Y - X) / (1 - t) - eps i j k * √(gramD t X Y) := by unfold Gd; ring

/-- "above `.54²/(2(.74)(.25)) > .78`, so `h > .63`" for the height `h` of the plane, by (2.1) -/
theorem height_num {h D t X Y : ℝ} (h0 : 0 < h) (h1 : h < 1) (hD : 0.54 ^ 2 ≤ D) (t0 : 0.26 ≤ t)
    (t1 : t < 1) (X0 : 0.5 ≤ X) (X1 : X < 1) (Y0 : 0.5 ≤ Y) (Y1 : Y < 1)
    (e : h ^ 2 / (1 - h ^ 2) = D / (2 * (1 - t) * (1 - X) * (1 - Y))) :
    0.78 < h ^ 2 / (1 - h ^ 2) ∧ 0.63 < h := by
  have q : (1 - X) * (1 - Y) ≤ 0.25 := by
    have := mul_le_mul (show 1 - X ≤ 0.5 by linarith) (show 1 - Y ≤ 0.5 by linarith) (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have q0 : 0 < (1 - X) * (1 - Y) := mul_pos (by linarith) (by linarith)
  have p : 0 < 2 * (1 - t) * (1 - X) * (1 - Y) := by
    rw [mul_assoc]; exact mul_pos (by linarith) q0
  have r : 2 * (1 - t) * (1 - X) * (1 - Y) ≤ 2 * 0.74 * 0.25 := by
    rw [mul_assoc]; exact mul_le_mul (by linarith) q q0.le (by norm_num)
  have a : 0.78 < h ^ 2 / (1 - h ^ 2) := by
    rw [e, lt_div_iff₀ p]; norm_num at *; linarith
  refine ⟨a, ?_⟩
  rw [lt_div_iff₀ (by nlinarith)] at a
  nlinarith

/-- the numbers of the paragraph on (R3) -/
theorem R3_numbers : (0.78 : ℝ) < 0.54 ^ 2 / (2 * 0.74 * 0.25) ∧ 0.469 / (2 * 0.37 ^ 2) ≤ (1.72 : ℝ) ∧
    0.589 * 0.38 / 0.54 ≤ 1.22 / (1.63 : ℝ) ^ 2 ∧ 1.72 * 0.37 ^ 2 / (2 * 0.54) < (0.46 : ℝ) ∧
    -(1.22 / (1.63 : ℝ) ^ 2) + 0.274 * 0.13 / 0.37 ^ 2 + 0.589 * (0.63 ^ 2 - 0.27) / 0.54 < 0 ∧
    (0 : ℝ) < 1.46 - 1.817 / 2 - 0.29 * 0.13 / 0.37 := by norm_num

/-! ### 8.2, below the switch -/

/-- the bounds for `v`, `q_*` and `L`; `3ay ≤ .75 (a+y)²` -/
theorem displayed_bounds {a b c X Y t : ℝ} (h : Two a b c X Y) (ht : TriDots t X Y)
    (hh : HeightGe 0.63 t X Y) :
    a + (b + c) / 2 - 3 * a * ((b + c) / 2) ≤ X + Y - 1 ∧
    X + Y - 1 ≤ a + (b + c) / 2 - 2.2 * a * ((b + c) / 2) ∧
    0.8 * (a + (b + c) / 2) ≤ X + Y - 1 ∧ a ^ 2 + ((b + c) / 2) ^ 2 ≤ (X + Y - 1) ^ 2 ∧
    |qs X Y| ≤ 0.575 * |b - c| ∧ |qs X Y| ≤ |b - c| / (2 - 2 * ((b + c) / 2)) ∧
    3 * a * ((b + c) / 2) ≤ 0.75 * (a + (b + c) / 2) ^ 2 ∧
    (t ≤ 0.37 → -0.53 ≤ ang t X Y - ang (X + Y - 1) X Y) ∧
    (t ≤ 0.28 → -0.40 ≤ ang t X Y - ang (X + Y - 1) X Y) ∧
    ang t X Y - ang (X + Y - 1) X Y ≤ 0.26 + 1.2 * (a + (b + c) / 2) := by
  refine ⟨by linarith [h.vlo], by linarith [h.vhi], v_ge8 h, v_sq h, qs_le' h, ?_, ?_, fun k => ?_, fun k => ?_,
    L_hi h ht hh⟩
  · rw [show 2 - 2 * ((b + c) / 2) = 2 - b - c by ring]; exact qs_le h
  · nlinarith [sq_nonneg (a - (b + c) / 2)]
  · exact L_lo h ht k (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact L_lo h ht k (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- the two gain coefficients -/
theorem gain_num : (0 : ℝ) < 1.60 * 0.578 * 0.120 / 2 - 0.469 * 0.15 * 0.75 / (2 * 0.72) ∧
    (0.045 : ℝ) < 1.92 * 0.578 * 0.120 / 2 - 0.024 * 0.75 / (2 * 0.63) := by norm_num

/-- `λ/(1+v)^{2/3} > 1.60, 1.92` on `HX`, `HM` -/
theorem lam_ratio {b c v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (v0 : 0 ≤ v) (v1 : v ≤ 0.26) :
    1.60 < lam H X b c / (1 + v) ^ (2 / 3 : ℝ) ∧ 1.92 < lam H M b c / (1 + v) ^ (2 / 3 : ℝ) := by
  have e : (1 + v) ^ (2 / 3 : ℝ) = ((1 + v) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have p := psq v0 v1
  have p0 : 0 < (1 + v) ^ (2 / 3 : ℝ) := by positivity
  rw [← e] at p
  constructor
  · have k : (1.888 : ℝ) ≤ lam H X b c := by
      simp only [lam, W, wt, sl]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [k128_hi]
    rw [lt_div_iff₀ p0]; linarith
  · rw [lt_div_iff₀ p0]; simp only [lam]; linarith

/-- the reproduction constants -/
theorem constants : 3.14159265358 ≤ π ∧ Astar ≤ 1.23095941735 ∧ 0.4714045207 ≤ √2 / 3 ∧
    √2 / 3 ≤ 0.4714045209 ∧ 1.0857670466 ≤ (1.28 : ℝ) ^ (1 / 3 : ℝ) ∧
    (1.28 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.0857670467 := by
  refine ⟨by linarith [pi_gt_d20], by linarith [Astar_lt], by linarith [sqrt_two_gt], rho_hi, ?_, ?_⟩
  · rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    norm_num
  · rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    norm_num

/-! #### The printed definitions, for opposite label `i` and endpoints `j, k` -/
noncomputable def M0 (i j k : Lab) : ℝ := wt i + (wt j + wt k) / 2
noncomputable def M1 (i j k : Lab) (a b c : ℝ) : ℝ := sl i * a + (sl j * b + sl k * c) / 2
noncomputable def Ust (i j k : Lab) : ℝ := M0 i j k + 0.26 * max (sl i) (max (sl j / 2) (sl k / 2))
noncomputable def zz (b c : ℝ) : ℝ := (0.575 * (b - c)) ^ 2
/-- `B` on `HM`, `HX` -/
noncomputable def Bs : Lab → ℝ → ℝ
  | X, c => (0.2175 - 0.12875 * c) * c
  | _, c => (0.12 - 0.12 * c) * c
/-- `Q` on `HM`, `HX` -/
noncomputable def Qs : Lab → ℝ | X => 0 | _ => 0.045
/-- `R`, with `J₀`, `G`, `ρ` as arguments -/
noncomputable def Rv (J G r : ℝ) (i j k : Lab) (a b c : ℝ) : ℝ :=
  wt i * J - (wt j + wt k) * G / 2 + eps i j k / 2
    + (pr i j k + sl i * J - M0 i j k * r - eps i j k) * a
    + (pr j k i - sl j * G / 2) * b + (pr k i j - sl k * G / 2) * c - M0 i j k * r * ((b + c) / 2)
    + 2.2 * (M0 i j k * r + eps i j k) * a * ((b + c) / 2) - r * M1 i j k a b c * (a + (b + c) / 2)
    + 0.169 * M0 i j k * (a ^ 2 + ((b + c) / 2) ^ 2) - 0.16 * Ust i j k * zz b c - 0.99 * Bs k c
    - 1.5 * max 0 (eps i j k) * b * c
/-- the printed `R`: `J₀ = π - 2𝒜`, `G = 3𝒜 - π`, `ρ = √2/3` -/
noncomputable def Rp (i j k : Lab) (a b c : ℝ) : ℝ :=
  Rv (π - 2 * Astar) (3 * Astar - π) (√2 / 3) i j k a b c
noncomputable def fm (a b c : ℝ) : ℝ := 0.7071 - 0.462 * (a + (b + c) / 2) - 0.36 * zz b c
/-- `f₊`, with the sharper form for `ε > 0` -/
noncomputable def fp (e a b c : ℝ) : ℝ :=
  if 0 < e then 0.70711 - 0.3535 * a else 0.70711 - 0.2828 * (a + (b + c) / 2)
noncomputable def Dp (i j k : Lab) (a b c : ℝ) : ℝ :=
  M0 i j k + M1 i j k a b c - lam j k b c * (1 + (a + (b + c) / 2) / 3)
    + min (eps i j k * fm a b c) (eps i j k * fp (eps i j k) a b c) + Bs k c
noncomputable def Dm (i j k : Lab) (a b c : ℝ) : ℝ :=
  M0 i j k + M1 i j k a b c - lam j k b c * (1 + 0.308 * a)
    + max (eps i j k * fm a b c) (eps i j k * fp (eps i j k) a b c) + Bs k c

/-- `M = W_i + K/2 = M₀ + M₁` -/
theorem M_eq (i j k : Lab) (a b c : ℝ) : W i a + (W j b + W k c) / 2 = M0 i j k + M1 i j k a b c := by
  unfold W M0 M1; ring

theorem U_vals : Ust M H X = 2.1922 ∧ Ust H H M = 2.7736 ∧ Ust X H M = 2.057 := by
  have m1 : max (0.72 : ℝ) (max (0.26 / 2) (0.95 / 2)) = 0.72 := by norm_num
  have m2 : max (0.26 : ℝ) (max (0.26 / 2) (0.72 / 2)) = 0.72 / 2 := by norm_num
  have m3 : max (0.95 : ℝ) (max (0.26 / 2) (0.72 / 2)) = 0.95 := by norm_num
  unfold Ust M0; simp only [wt, sl]; rw [m1, m2, m3]; norm_num

section
variable {a b c : ℝ}

theorem f_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : ℝ) : fm a b c ≤ fp e a b c := by
  have : 0 ≤ zz b c := sq_nonneg _
  unfold fm fp; split_ifs <;> linarith

/-- `f₋ ≤ F₀ ≤ f₊` -/
theorem F0_between {X Y : ℝ} (h : Two a b c X Y) (e : ℝ) :
    fm a b c ≤ √(gramD (X + Y - 1) X Y) ∧ √(gramD (X + Y - 1) X Y) ≤ fp e a b c := by
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃
  have := F0_plus h; have := h.va; have := v_ge8 h
  refine ⟨F0_minus h, ?_⟩
  unfold fp; split_ifs <;> linarith

/-- the constants only improve `R` -/
theorem Rv_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) (i j k : Lab) :
    Rv 0.67967381889 0.5512855985 0.4714045209 i j k a b c ≤ Rp i j k a b c := by
  have p (l : Lab) : 0 < wt l ∧ 0 < sl l := by cases l <;> norm_num [wt, sl]
  have h1 := mul_nonneg (sub_nonneg.2 J0_lo) (add_pos_of_pos_of_nonneg (p i).1 (mul_nonneg (p i).2.le ha)).le
  have h2 := mul_nonneg (sub_nonneg.2 G_hi) (add_nonneg (add_pos_of_pos_of_nonneg (p j).1 (mul_nonneg (p j).2.le hb)).le
    (add_pos_of_pos_of_nonneg (p k).1 (mul_nonneg (p k).2.le hc)).le)
  have m0 : 0 < M0 i j k := by unfold M0; linarith [(p i).1, (p j).1, (p k).1]
  have m1 : 0 ≤ M1 i j k a b c := by
    unfold M1; linarith [mul_nonneg (p i).2.le ha, mul_nonneg (p j).2.le hb, mul_nonneg (p k).2.le hc]
  have v : 0 ≤ a + (b + c) / 2 - 2.2 * a * ((b + c) / 2) := by
    nlinarith [mul_nonneg ha (show 0 ≤ 0.26 - b - c by linarith)]
  have h3 := mul_nonneg (sub_nonneg.2 rho_hi) (add_nonneg (mul_nonneg m0.le v)
    (mul_nonneg m1 (show 0 ≤ a + (b + c) / 2 by linarith)))
  unfold Rp Rv
  linarith

/-- the printed forms kept in row `M` -/
theorem row_M_forms (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    0.101 - 0.010 * c - 0.016 * c ^ 2 ≤ Rp M H X a b c ∧
    0.116 - 0.50 * (b + c) - 0.30 * (a + b + c) ^ 2 ≤ Dp M H X a b c ∧
    Dm M H X a b c ≤ 0.117 + 0.139 * a := by
  have q := absorb ha hb hc (by linarith) (l := 0.001) (m := 0.062) (n := 0) (by norm_num) (by norm_num) le_rfl
  have k0 : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  obtain ⟨-, -, -, -, k1, k2⟩ := constants
  have aa := mul_nonneg ha ha; have ab := mul_nonneg ha hb; have ac := mul_nonneg ha hc
  have bb := mul_nonneg hb hb; have bc := mul_nonneg hb hc; have cc := mul_nonneg hc hc
  have l1 : (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / 1.28 ^ (1 / 3 : ℝ) ≤
      (2.05 + 0.26 * b + 0.95 * c) * 0.921009 := by rw [div_le_iff₀ k0]; nlinarith
  have l2 : (2.05 + 0.26 * b + 0.95 * c) * 0.921006 ≤
      (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / 1.28 ^ (1 / 3 : ℝ) := by rw [le_div_iff₀ k0]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (Rv_mono ha hb hc hs M H X)
    unfold Rv; rw [U_vals.1]; unfold M0 M1 zz; simp only [wt, sl, pr, eps, Bs]
    norm_num only [max_self]
    linarith
  · have := mul_le_mul_of_nonneg_right l1 (show 0 ≤ 1 + (a + (b + c) / 2) / 3 by linarith)
    unfold Dp M0 M1; simp only [wt, sl, eps, lam, W, Bs, zero_mul, min_self]
    linarith
  · have := mul_le_mul_of_nonneg_right l2 (show 0 ≤ 1 + 0.308 * a by linarith)
    unfold Dm M0 M1; simp only [wt, sl, eps, lam, W, Bs, zero_mul, max_self]
    linarith

/-- **The table**, row `M` -/
theorem table_M (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    0.097 ≤ Rp M H X a b c ∧ -0.035 ≤ Dp M H X a b c ∧ Dm M H X a b c ≤ 0.154 := by
  obtain ⟨h1, h2, h3⟩ := row_M_forms ha hb hc hs
  have c2 : c ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ hc (by linarith) 2
  have s2 : (a + b + c) ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem eps_min {x y e : ℝ} (h : x ≤ y) : (0 ≤ e → min (e * x) (e * y) = e * x ∧ max (e * x) (e * y) = e * y) ∧
    (e ≤ 0 → min (e * x) (e * y) = e * y ∧ max (e * x) (e * y) = e * x) := by
  constructor <;> intro h0
  · have := mul_le_mul_of_nonneg_left h h0; exact ⟨min_eq_left this, max_eq_right this⟩
  · have := mul_le_mul_of_nonpos_left h h0; exact ⟨min_eq_right this, max_eq_left this⟩

/-- row `H` -/
theorem table_H (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    0.0252 + 0.377 * a + 0.154 * b + 0.051 * c ≤ Rp H H M a b c ∧
    0.0135 - 0.324 * a - 0.434 * b - 0.313 * c ≤ Dp H H M a b c ∧
    Dm H H M a b c ≤ 0.0136 + 0.035 * b + 0.167 * c := by
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  obtain ⟨-, m⟩ := eps_min (e := -0.589) (f_le ha hb hc (-0.589))
  obtain ⟨m1, m2⟩ := m (by norm_num)
  have n : ¬ (0 : ℝ) < -0.589 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ((tabH_R ha hb hc he).trans (le_of_eq ?_)) (Rv_mono ha hb hc hs H H M)
    unfold Rv; rw [U_vals.2.1]; unfold M0 M1 zz; simp only [wt, sl, pr, eps, Bs]
    rw [max_eq_left (by norm_num : (-0.589 : ℝ) ≤ 0)]
    ring
  · refine (tabH_Dp ha hb hc he).trans (le_of_eq ?_)
    unfold Dp M0 M1; simp only [wt, sl, eps, lam, Bs]; rw [m1]; unfold fp; rw [ite_eq_right n]; ring
  · refine le_trans (le_of_eq ?_) (tabH_Dm ha hb hc he)
    unfold Dm M0 M1; simp only [wt, sl, eps, lam, Bs]; rw [m2]; unfold fm zz; ring

/-- row `X` -/
theorem table_X (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    RX a b c ≤ Rp X H M a b c ∧ -0.0236 - 0.073 * a - 0.661 * b - 0.551 * c ≤ Dp X H M a b c ∧
    Dm X H M a b c ≤ 0 := by
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  obtain ⟨m, -⟩ := eps_min (e := 0.589) (f_le ha hb hc 0.589)
  obtain ⟨m1, m2⟩ := m (by norm_num)
  have n : (0 : ℝ) < 0.589 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ((tabX_R ha hb hc he).trans (le_of_eq ?_)) (Rv_mono ha hb hc hs X H M)
    unfold Rv; rw [U_vals.2.2]; unfold M0 M1 zz; simp only [wt, sl, pr, eps, Bs]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 0.589)]
    ring
  · refine (tabX_Dp ha hb hc he).trans (le_of_eq ?_)
    unfold Dp M0 M1; simp only [wt, sl, eps, lam, Bs]; rw [m1]; unfold fm zz; ring
  · refine le_trans (le_of_eq ?_) (tabX_Dm ha hb hc he)
    unfold Dm M0 M1; simp only [wt, sl, eps, lam, Bs]; rw [m2]; unfold fp; rw [ite_eq_left n]; ring

/-- row `H`: `.18 R > max(0, -D₊, D₋)²` for the three affine bounds, by the four vertices; `.18 = 4(.045)` -/
theorem row_H_square (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    max 0 (max (-(0.0135 - 0.324 * a - 0.434 * b - 0.313 * c)) (0.0136 + 0.035 * b + 0.167 * c)) ^ 2 <
      0.18 * (0.0252 + 0.377 * a + 0.154 * b + 0.051 * c) := by
  have he : 0 ≤ 0.26 - a - b - c := by linarith
  have h1 := sq_vertices (p₀ := 0.0135) (p₁ := -0.324) (p₂ := -0.434) (p₃ := -0.313)
    (r₀ := 0.18 * 0.0252 - 0.0001) (r₁ := 0.18 * 0.377) (r₂ := 0.18 * 0.154) (r₃ := 0.18 * 0.051)
    ha hb hc he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sq_vertices (p₀ := 0.0136) (p₁ := 0) (p₂ := 0.035) (p₃ := 0.167)
    (r₀ := 0.18 * 0.0252 - 0.0001) (r₁ := 0.18 * 0.377) (r₂ := 0.18 * 0.154) (r₃ := 0.18 * 0.051)
    ha hb hc he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 : 0 < 0.18 * (0.0252 + 0.377 * a + 0.154 * b + 0.051 * c) := by positivity
  rcases max_choice 0 (max (-(0.0135 - 0.324 * a - 0.434 * b - 0.313 * c)) (0.0136 + 0.035 * b + 0.167 * c)) with e | e
  · rw [e]; norm_num at h0 ⊢; linarith
  · rw [e]
    rcases max_choice (-(0.0135 - 0.324 * a - 0.434 * b - 0.313 * c)) (0.0136 + 0.035 * b + 0.167 * c) with f | f
    · rw [f]; linarith
    · rw [f]; linarith

/-- `R_X` as printed -/
theorem RX_eq : RX a b c = 0.0229 + 0.143 * a + 0.391 * b + 0.221 * c - 0.142 * a ^ 2 - 0.063 * b ^ 2
    - 0.629 * (b * c) + 1.19 * a * (b + c) := rfl

/-- the quadratic parts of `D₊` in the rows `H` and `X` -/
theorem quadratic_parts (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    -(0.084 * b + 0.195 * c) * (a + b + c) ≤
      -(0.25 * b + 0.45 * c) * ((a + (b + c) / 2) / 3) - 0.12 * c ^ 2 ∧
    -(0.112 * b + 0.266 * c) * (a + b + c) ≤
      -(0.25 * b + 0.45 * c) * ((a + (b + c) / 2) / 3) - 0.12 * c ^ 2 - 0.589 * 0.36 * zz b c := by
  have ab := mul_nonneg ha hb; have ac := mul_nonneg ha hc
  have bb := mul_nonneg hb hb; have bc := mul_nonneg hb hc; have cc := mul_nonneg hc hc
  unfold zz; constructor <;> linarith

/-- `1.46(π...)`: the last numbers of row `X` -/
theorem row_X_numbers : (0.589 / 8 - 0.045) * 0.53 ^ 2 < (0.0229 : ℝ) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 0.26 →
      0.589 * ((1 - 1.392 * s) / 8 + 0.70711 * (0.26 + 1.2 * s) / 6) - 0.045 ≤ 0.047) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 0.26 → (1 - v) ^ 2 ≤ 1 - 1.74 * v) ∧
    (∀ b : ℝ, PX 0 b (0.26 - b) = 0.0024552 - 0.0387 * b + 0.566 * b ^ 2 ∧
      0 < 0.0024552 - 0.0387 * b + 0.566 * b ^ 2) := by
  refine ⟨by norm_num, fun s h0 h1 => by linarith, fun v h0 h1 => by nlinarith, fun b => ?_⟩
  have e : PX 0 b (0.26 - b) = 0.0024552 - 0.0387 * b + 0.566 * b ^ 2 := by unfold PX; ring
  exact ⟨e, e ▸ PX_edge b⟩
end

/-! #### (R4) with the printed constants -/

theorem R4_exact {a b c X' Y' t : ℝ} (h : Two a b c X' Y') (ht : TriDots t X' Y') (ht2 : t ≤ 0.37)
    (hh : HeightGe 0.63 t X' Y')
    {Wi K M₀ M₁ U δ l B Q ε P ct m g S : ℝ} (hWi : 0 ≤ Wi) (hK : 0 ≤ K)
    (hM : Wi + K / 2 = M₀ + M₁) (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hU : M₀ + M₁ ≤ U)
    (hε : 0 ≤ M₀ * (√2 / 3) + ε) (hB : -(δ * qs X' Y') ≤ B) (hB0 : 0 ≤ B)
    (hm0 : 0 < m) (hm : m ≤ 0.74) (hmt : t ≤ 1 - m)
    (hg : g * ((1 + (X' + Y' - 1)) ^ (1 / 3 : ℝ)) ^ 2 ≤ l) (hg0 : 0 ≤ g)
    (hQ : Q + B * (0.75 / (2 * m)) ≤ g * 0.578 * 0.06)
    (hL : ang t X' Y' - ang (X' + Y' - 1) X' Y' ≤ 0.572)
    (hS : S = (Wi + K / 2) * ang t X' Y' + l * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X' Y'
        + δ * Es X' Y' t - (Wi + K) * Astar + P + ε * (ct - t)) :
    Wi * (π - 2 * Astar) - K * (3 * Astar - π) / 2 + P
      - (M₀ * (√2 / 3) + ε) * (a + (b + c) / 2 - 1.1 * a * (b + c))
      - √2 / 3 * M₁ * (a + (b + c) / 2) + 0.169 * M₀ * (a ^ 2 + ((b + c) / 2) ^ 2)
      - 0.16 * U * (0.575 * (b - c)) ^ 2 - 0.99 * B + ε * ct
      + (Wi + K / 2 - l * (1 + (X' + Y' - 1)) ^ (1 / 3 : ℝ) + ε * √(gramD (X' + Y' - 1) X' Y') + B)
        * (ang t X' Y' - ang (X' + Y' - 1) X' Y')
      + Q * (ang t X' Y' - ang (X' + Y' - 1) X' Y') ^ 2
      + ε * (X' + Y' - 1 - t - √(gramD (X' + Y' - 1) X' Y')
        * (ang t X' Y' - ang (X' + Y' - 1) X' Y')) ≤ S := by
  have h1 := displaced (M := Wi + K / 2) h ht ht2 hh hm0 hm hmt hB0 hB rfl hg hg0 hQ
  obtain ⟨z, J, j1, j2, j3⟩ := ref13 h
  have eE : Es X' Y' (X' + Y' - 1) = J * qs X' Y' := j3
  rw [eE] at h1
  have hq := qs_sq h
  have v1 := h.vhi; have v2 := h.vlin; have v3 := v_sq h; have v0 := h.v0
  have ha := h.h₁; have hb := h.h₂; have hc := h.h₃
  have hsk : -B * (0.99 - (ang t X' Y' - ang (X' + Y' - 1) X' Y')) ≤
      δ * qs X' Y' * (J - (ang t X' Y' - ang (X' + Y' - 1) X' Y')) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ B + δ * qs X' Y')
      (by linarith : 0 ≤ J - (ang t X' Y' - ang (X' + Y' - 1) X' Y')),
      mul_nonneg hB0 (sub_nonneg.2 j2)]
  have eZ : ang t X' Y' = ang (X' + Y' - 1) X' Y' + (ang t X' Y' - ang (X' + Y' - 1) X' Y') := by
    ring
  rw [hS]
  have hMM : 0 ≤ Wi + K / 2 := by linarith
  have r0 : 0 ≤ √2 / 3 := by positivity
  have z2 := mul_le_mul_of_nonneg_left z hMM
  have n4 : (M₀ * (√2 / 3) + ε) * (X' + Y' - 1) ≤
      (M₀ * (√2 / 3) + ε) * (a + (b + c) / 2 - 1.1 * a * (b + c)) := by gcongr
  have n5 : √2 / 3 * M₁ * (X' + Y' - 1) ≤ √2 / 3 * M₁ * (a + (b + c) / 2) := by gcongr
  have n6 : 0.169 * M₀ * (a ^ 2 + ((b + c) / 2) ^ 2) ≤ 0.169 * (Wi + K / 2) * (X' + Y' - 1) ^ 2 := by
    apply mul_le_mul _ v3 (by positivity) (by positivity)
    linarith
  have n7 : 0.16 * (Wi + K / 2) * qs X' Y' ^ 2 ≤ 0.16 * U * (0.575 * (b - c)) ^ 2 := by
    apply mul_le_mul _ hq (by positivity) (by linarith)
    linarith
  have e3 : (Wi + K / 2) * (√2 / 3 * (X' + Y' - 1)) =
      M₀ * (√2 / 3) * (X' + Y' - 1) + √2 / 3 * M₁ * (X' + Y' - 1) := by rw [hM]; ring
  generalize ang t X' Y' - ang (X' + Y' - 1) X' Y' = L at *
  rw [eZ]
  linarith

/-- the right side of (R4), `D` standing for `D₊` or `D₋` -/
noncomputable def R4rhs (i j k : Lab) (a b c t D : ℝ) : ℝ :=
  let v := Xc a c + Yc a b - 1
  let L := ang t (Xc a c) (Yc a b) - ang v (Xc a c) (Yc a b)
  Rp i j k a b c + D * L + Qs k * L ^ 2
    + eps i j k * (v - t - √(gramD v (Xc a c) (Yc a b)) * L)

/-- the labels of the three free sides below the switch -/
def IsRow (i j k : Lab) : Prop := (i, j, k) = (M, H, X) ∨ (i, j, k) = (H, H, M) ∨ (i, j, k) = (X, H, M)

theorem sign_split {R D L q x S p m : ℝ} (h : R + D * L + q + x ≤ S) (h1 : p ≤ D) (h2 : D ≤ m) :
    (0 ≤ L → R + p * L + q + x ≤ S) ∧ (L ≤ 0 → R + m * L + q + x ≤ S) :=
  ⟨fun h0 => by linarith [mul_le_mul_of_nonneg_right h1 h0],
    fun h0 => by linarith [mul_le_mul_of_nonpos_right h2 h0]⟩

set_option maxHeartbeats 1600000 in
theorem R4_M {a b c t : ℝ}
    (hA : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))
    (hsw : lam H X b c * (1 + t) ^ ex H X ≤ W H b + W X c) :
    (0 ≤ ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) →
      R4rhs M H X a b c t (Dp M H X a b c) ≤
        score M H X a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) ∧
    (ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0 →
      R4rhs M H X a b c t (Dm M H X a b c) ≤
        score M H X a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) := by
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  clear hA
  have t1 := hT.lo₁
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va
  have r1 : 0.47 ≤ √2 / 3 := by linarith [sqrt_two_gt]
  have N2 := L_hi h hT hD
  have N3 : ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0.572 := by linarith
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  unfold R4rhs
  rw [show contact (1 + c) (1 + a) = Xc a c from rfl, show contact (1 + a) (1 + b) = Yc a b from rfl,
    score_two (x := Xc a c) (y := Yc a b) (i := Lab.M) (j := Lab.H) (k := Lab.X) rfl rfl
    (C_XM_contact hc ha (by linarith)) (C_MH_contact ha hb (by linarith)) hsw]
  unfold Dp Dm Rp Rv; rw [U_vals.1]; unfold M0 M1 zz
  simp only [W, wt, sl, lam, ex, pr, eps, Bs, Qs, zero_mul, min_self, max_self] at hsw ⊢
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have ht : t ≤ 0.28 := switch_HX (by linarith) (by linarith) hsw
  have k0 : (0 : ℝ) < 1.28 ^ (1 / 3 : ℝ) := by positivity
  have k1 := k128_lo; have k2 := k128_hi
  have l2 : (2.05 + 0.26 * b + 0.95 * c) * 0.921006 ≤
      (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / 1.28 ^ (1 / 3 : ℝ) := by
    rw [le_div_iff₀ k0]; nlinarith
  generalize (1.46 + 0.26 * b + (0.59 + 0.95 * c)) / (1.28 : ℝ) ^ (1 / 3 : ℝ) = l at *
  have skewHX : (0.2175 - 0.12875 * c) * c ≤ 0.469 * 0.15 := by
    nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4_exact h hT (by linarith) hD (Wi := 0.98 + 0.72 * a) (K := 2.05 + 0.26 * b + 0.95 * c)
    (M₀ := 2.005) (M₁ := 0.72 * a + 0.13 * b + 0.475 * c) (U := 2.1922)
    (δ := (1.46 + 0.26 * b - (0.59 + 0.95 * c)) / 2) (l := l) (B := (0.2175 - 0.12875 * c) * c)
    (Q := 0) (ε := 0) (P := 0.965 * a + 0.89 * b + 0.94 * c) (ct := 0) (m := 0.72) (g := 1.60)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by linarith) (B_HX h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHX]) N3 rfl
  have l0 : 0 ≤ l := by linarith
  have q1 : l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤ l * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) l0
  have q2 : l * (1 + 0.308 * a) ≤ l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) l0
  generalize l * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  generalize √(gramD (X + Y - 1) X Y) = F at *
  have S := sign_split R
    (p := 0.98 + (1.46 + 0.59) / 2 + (0.72 * a + (0.26 * b + 0.95 * c) / 2) - l * (1 + (a + (b + c) / 2) / 3)
      + 0 + (0.2175 - 0.12875 * c) * c)
    (m := 0.98 + (1.46 + 0.59) / 2 + (0.72 * a + (0.26 * b + 0.95 * c) / 2) - l * (1 + 0.308 * a)
      + 0 + (0.2175 - 0.12875 * c) * c) (by linarith) (by linarith)
  exact ⟨fun h0 => le_trans (le_of_eq (by ring)) ((S.1 h0).trans (le_of_eq (by ring))),
    fun h0 => le_trans (le_of_eq (by ring)) ((S.2 h0).trans (le_of_eq (by ring)))⟩

set_option maxHeartbeats 1600000 in
theorem R4_H {a b c t : ℝ}
    (hA : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))
    (hsw : lam H M b c * (1 + t) ^ ex H M ≤ W H b + W M c) :
    (0 ≤ ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) →
      R4rhs H H M a b c t (Dp H H M a b c) ≤
        score H H M a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) ∧
    (ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0 →
      R4rhs H H M a b c t (Dm H H M a b c) ≤
        score H H M a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) := by
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  clear hA
  have t1 := hT.lo₁
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va
  have r1 : 0.47 ≤ √2 / 3 := by linarith [sqrt_two_gt]
  have N2 := L_hi h hT hD
  have N3 : ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0.572 := by linarith
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  unfold R4rhs
  have ct := (contactBounds b c hb (by linarith) hc (by linarith)).2.1
  obtain ⟨-, mm⟩ := eps_min (e := -0.589) (f_le ha hb hc (-0.589))
  obtain ⟨m1, m2⟩ := mm (by norm_num)
  obtain ⟨f1, f2⟩ := F0_between h (-0.589)
  rw [show contact (1 + c) (1 + a) = Xc a c from rfl, show contact (1 + a) (1 + b) = Yc a b from rfl,
    score_two (x := Xc a c) (y := Yc a b) (i := Lab.H) (j := Lab.H) (k := Lab.M) rfl rfl
    (C_MH_contact hc ha (by linarith)) (C_HH_contact ha hb (by linarith)) hsw]
  unfold Dp Dm Rp Rv; rw [U_vals.2.1]; unfold M0 M1 zz
  simp only [W, wt, sl, lam, ex, pr, eps, Bs, Qs] at hsw ⊢
  rw [m1, m2, max_eq_left (by norm_num : (-0.589 : ℝ) ≤ 0)]
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have ht : t ≤ 0.37 := switch_HM hb hc (by linarith) (by linarith) hsw
  have skewHM : (0.12 - 0.12 * c) * c ≤ 0.024 := by nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4_exact h hT (by linarith) hD (Wi := 1.46 + 0.26 * a) (K := 2.44 + 0.26 * b + 0.72 * c)
    (M₀ := 2.68) (M₁ := 0.26 * a + 0.13 * b + 0.36 * c) (U := 2.7736)
    (δ := (1.46 + 0.26 * b - (0.98 + 0.72 * c)) / 2) (l := 2.25 + 0.25 * b + 0.45 * c)
    (B := (0.12 - 0.12 * c) * c)
    (Q := 0.045) (ε := -0.589) (P := 0.875 * a + 0.875 * b + 1 * c)
    (ct := contact (1 + b) (1 + c)) (m := 0.63) (g := 1.92)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by linarith) (B_HM h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHM]) N3 rfl
  have q1 : (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  generalize (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  generalize √(gramD (X + Y - 1) X Y) = F at *
  generalize fm a b c = u at *
  generalize fp (-0.589) a b c = w at *
  have S := sign_split R
    (p := 2.68 + (0.26 * a + 0.13 * b + 0.36 * c) - (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3)
      + -0.589 * w + (0.12 - 0.12 * c) * c)
    (m := 2.68 + (0.26 * a + 0.13 * b + 0.36 * c) - (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a)
      + -0.589 * u + (0.12 - 0.12 * c) * c) (by linarith) (by linarith)
  have bc0 := mul_nonneg hb hc
  exact ⟨fun h0 => by have := S.1 h0; linarith, fun h0 => by have := S.2 h0; linarith⟩

set_option maxHeartbeats 1600000 in
theorem R4_X {a b c t : ℝ}
    (hA : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))
    (hsw : lam H M b c * (1 + t) ^ ex H M ≤ W H b + W M c) :
    (0 ≤ ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) →
      R4rhs X H M a b c t (Dp X H M a b c) ≤
        score X H M a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) ∧
    (ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0 →
      R4rhs X H M a b c t (Dm X H M a b c) ≤
        score X H M a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) := by
  obtain ⟨h, hT, hD⟩ := face_data hA
  have ha := hA.h₁; have hb := hA.h₂; have hc := hA.h₃; have hs := hA.sum
  clear hA
  have t1 := hT.lo₁
  have v0 := h.v0; have v1 := h.v1; have v2 := h.vlin; have va := h.va
  have r1 : 0.47 ≤ √2 / 3 := by linarith [sqrt_two_gt]
  have N2 := L_hi h hT hD
  have N3 : ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0.572 := by linarith
  have p1 := cbrt_hi v0; have p2 := cbrt_lo v0 v1
  unfold R4rhs
  have ct := (contactBounds b c hb (by linarith) hc (by linarith)).1
  obtain ⟨mm, -⟩ := eps_min (e := 0.589) (f_le ha hb hc 0.589)
  obtain ⟨m1, m2⟩ := mm (by norm_num)
  obtain ⟨f1, f2⟩ := F0_between h 0.589
  rw [show contact (1 + c) (1 + a) = Xc a c from rfl, show contact (1 + a) (1 + b) = Yc a b from rfl,
    score_two (x := Xc a c) (y := Yc a b) (i := Lab.X) (j := Lab.H) (k := Lab.M) rfl rfl
    (C_X_contact contactBounds ⟨.inr rfl, rfl⟩ hc ha (by linarith))
    (C_XH_contact ha hb (by linarith)) hsw]
  unfold Dp Dm Rp Rv; rw [U_vals.2.2]; unfold M0 M1 zz
  simp only [W, wt, sl, lam, ex, pr, eps, Bs, Qs] at hsw ⊢
  rw [m1, m2, max_eq_right (by norm_num : (0 : ℝ) ≤ 0.589)]
  generalize Xc a c = X at *
  generalize Yc a b = Y at *
  have ht : t ≤ 0.37 := switch_HM hb hc (by linarith) (by linarith) hsw
  have skewHM : (0.12 - 0.12 * c) * c ≤ 0.024 := by nlinarith [mul_nonneg hc (by linarith : 0 ≤ 0.26 - c)]
  have R := R4_exact h hT (by linarith) hD (Wi := 0.59 + 0.95 * a) (K := 2.44 + 0.26 * b + 0.72 * c)
    (M₀ := 1.81) (M₁ := 0.95 * a + 0.13 * b + 0.36 * c) (U := 2.057)
    (δ := (1.46 + 0.26 * b - (0.98 + 0.72 * c)) / 2) (l := 2.25 + 0.25 * b + 0.45 * c)
    (B := (0.12 - 0.12 * c) * c)
    (Q := 0.045) (ε := 0.589) (P := 0.94 * a + 0.89 * b + 0.965 * c)
    (ct := contact (1 + b) (1 + c)) (m := 0.63) (g := 1.92)
    (S := _) (by linarith) (by linarith) (by ring) (by norm_num) (by linarith) (by linarith)
    (by linarith) (B_HM h) (mul_nonneg (by linarith) hc) (by norm_num) (by norm_num) (by linarith)
    (by nlinarith [psq v0 v1]) (by norm_num) (by linarith [skewHM]) N3 rfl
  have q1 : (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a) ≤
      (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  generalize (2.25 + 0.25 * b + 0.45 * c) * (1 + (X + Y - 1)) ^ (1 / 3 : ℝ) = lp at *
  generalize ang t X Y - ang (X + Y - 1) X Y = L at *
  generalize √(gramD (X + Y - 1) X Y) = F at *
  generalize fm a b c = u at *
  generalize fp 0.589 a b c = w at *
  have S := sign_split R
    (p := 1.81 + (0.95 * a + 0.13 * b + 0.36 * c) - (2.25 + 0.25 * b + 0.45 * c) * (1 + (a + (b + c) / 2) / 3)
      + 0.589 * u + (0.12 - 0.12 * c) * c)
    (m := 1.81 + (0.95 * a + 0.13 * b + 0.36 * c) - (2.25 + 0.25 * b + 0.45 * c) * (1 + 0.308 * a)
      + 0.589 * w + (0.12 - 0.12 * c) * c) (by linarith) (by linarith)
  have bc0 := mul_nonneg hb hc
  exact ⟨fun h0 => by have := S.1 h0; linarith, fun h0 => by have := S.2 h0; linarith⟩

/-- **(R4)**, `R ≥ R + D_± L + Q L² + ε (v - t - F₀ L)`, using the sign of `L` -/
theorem R4_printed {i j k : Lab} (hr : IsRow i j k) {a b c t : ℝ}
    (hA : Adm a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b)))
    (hsw : lam j k b c * (1 + t) ^ ex j k ≤ W j b + W k c) :
    (0 ≤ ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) →
      R4rhs i j k a b c t (Dp i j k a b c) ≤
        score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) ∧
    (ang t (Xc a c) (Yc a b) - ang (Xc a c + Yc a b - 1) (Xc a c) (Yc a b) ≤ 0 →
      R4rhs i j k a b c t (Dm i j k a b c) ≤
        score i j k a b c t (contact (1 + c) (1 + a)) (contact (1 + a) (1 + b))) := by
  rcases hr with hr | hr | hr <;> simp only [Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl, rfl⟩ := hr
  · exact R4_M hA hsw
  · exact R4_H hA hsw
  · exact R4_X hA hsw

end KeplerHand.Hex.Printed
