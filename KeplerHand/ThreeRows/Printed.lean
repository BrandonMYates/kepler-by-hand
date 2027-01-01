module

public import KeplerHand.ThreeRows.Main
public import KeplerHand.Trig.Signed
public import KeplerHand.Trig.Bounds

/-! Chapter 10: the statements of the text as printed. Nothing depends on this file. `pᵢ = 1 - tᵢ`.

* 10.1: `corner_dets`, the lemma: `ratio_deriv` (`(1+ρ²)' = 1+ρ²`), `F_dot`, `sgn_dot` (`Δbᵢ`), `ang_dot` (`Δαᵢ > 0`).
* 10.2: `sum_p`, `sum_p_le`, `Lq` (`L(p,q)`) and the lemma `minus_rho_r`, `rho_sq`, `rho_le_H`, `H_deriv`,
  `H_deriv2`, `chord1`, `chord2`, `root_chord`, `bern5`, `rounded` (the table, rounded to nearest).
* 10.3: `lam_sum`, `ratio_dot`, `edge_dot`, `concave_form`, `Tform`. -/

@[expose] public section

open Real
set_option linter.all false
namespace KeplerHand.ThreeRows.Printed

/-! ### Section 1 -/

/-- `D > .59²` at all corners of `[-.207, .5]³` -/
theorem corner_dets : ∀ a ∈ ({-0.207, 0.5} : Set ℝ), ∀ b ∈ ({-0.207, 0.5} : Set ℝ),
    ∀ c ∈ ({-0.207, 0.5} : Set ℝ), 0.59 ^ 2 < gramD a b c := by
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) <;> norm_num [gramD]

/-- A motion of the dots with `ṗᵢ = -pᵢ`, that is `ṫᵢ = 1 - tᵢ`, at the time `s`. -/
structure Mot (x y z : ℝ → ℝ) (s : ℝ) : Prop where
  dx : HasDerivAt x (1 - x s) s
  dy : HasDerivAt y (1 - y s) s
  dz : HasDerivAt z (1 - z s) s
theorem Mot.rot {x y z : ℝ → ℝ} {s : ℝ} (h : Mot x y z s) : Mot y z x s := ⟨h.dy, h.dz, h.dx⟩
/-- the motion exists: `pᵢ e^{-s}` -/
theorem mot_exists (p q r s : ℝ) :
    Mot (fun s => 1 - p * exp (-s)) (fun s => 1 - q * exp (-s)) (fun s => 1 - r * exp (-s)) s := by
  have h : ∀ p : ℝ, HasDerivAt (fun s => 1 - p * exp (-s)) (1 - (1 - p * exp (-s))) s := fun p => by
    refine ((((hasDerivAt_id s).neg.exp).const_mul p).const_sub 1).congr_deriv ?_
    simp
  exact ⟨h p, h q, h r⟩
variable {x y z : ℝ → ℝ} {s : ℝ}
theorem Mot.gram (h : Mot x y z s) : HasDerivAt (fun s => gramD (x s) (y s) (z s))
    (-2 * gramD (x s) (y s) (z s) + gramM2 (x s) (y s) (z s)) s := by
  refine (gramDeriv x y z _ _ _ s h.dx h.dy h.dz).congr_deriv ?_
  unfold gramD gramM2; ring
theorem Mot.gM (h : Mot x y z s) : HasDerivAt (fun s => gramM2 (x s) (y s) (z s))
    (-3 * gramM2 (x s) (y s) (z s)) s := by
  refine ((((h.dx.const_sub 1).mul (h.dy.const_sub 1)).mul (h.dz.const_sub 1)).const_mul 2).congr_deriv ?_
  simp only [Pi.mul_apply]; unfold gramM2; ring
/-- `D + M²` is homogeneous of degree two in the `pᵢ` -/
theorem homog (k p q r : ℝ) : gramD (1 - k * p) (1 - k * q) (1 - k * r) + gramM2 (1 - k * p) (1 - k * q) (1 - k * r) =
    k ^ 2 * (gramD (1 - p) (1 - q) (1 - r) + gramM2 (1 - p) (1 - q) (1 - r)) := by unfold gramD gramM2; ring
/-- `(1 + ρ²)' = 1 + ρ²`, `ρ² = D/M²`: the height increases -/
theorem ratio_deriv (h : Mot x y z s) (hM : gramM2 (x s) (y s) (z s) ≠ 0) :
    HasDerivAt (fun s => 1 + gramD (x s) (y s) (z s) / gramM2 (x s) (y s) (z s))
      (1 + gramD (x s) (y s) (z s) / gramM2 (x s) (y s) (z s)) s := by
  refine ((h.gram.div h.gM hM).const_add 1).congr_deriv ?_
  field_simp; ring
/-- `Ḟ = -F + M²/(2F)` -/
theorem F_dot (h : Mot x y z s) (hD : 0 < gramD (x s) (y s) (z s)) :
    HasDerivAt (fun s => √(gramD (x s) (y s) (z s)))
      (-√(gramD (x s) (y s) (z s)) + gramM2 (x s) (y s) (z s) / (2 * √(gramD (x s) (y s) (z s)))) s := by
  refine (h.gram.sqrt hD.ne').congr_deriv ?_
  have h1 := (sqrt_pos.2 hD).ne'
  have h2 := sq_sqrt hD.le
  generalize √(gramD (x s) (y s) (z s)) = F at *
  rw [← h2]; field_simp
/-- `Δb₁ = r₁ p₁/(2(2-p₁))`, where `Δ = -F d/ds` -/
theorem sgn_dot (h : Mot x y z s) (T : TriDots (x s) (y s) (z s)) :
    HasDerivAt (fun s => sgnAng (x s) (y s) (z s))
      (-(rdot (x s) (y s) (z s) * ((1 - x s) / (2 * (2 - (1 - x s))))) / √(gramD (x s) (y s) (z s))) s := by
  refine (sgnDeriv x y z _ _ _ s h.dx h.dy h.dz T).congr_deriv ?_
  have a := T.lo₁; have b := T.hi₂; have c := T.hi₃
  have a' : 1 + x s ≠ 0 := by linarith
  have b' : 1 - y s ≠ 0 := by linarith
  have c' : 1 - z s ≠ 0 := by linarith
  congr 1
  rw [show 2 - (1 - x s) = 1 + x s by ring]
  unfold rdot; field_simp; ring
/-- `Δα₁` -/
noncomputable def Dal (x y z : ℝ) : ℝ := rdot y z x * ((1 - y) / (2 * (2 - (1 - y)))) +
  rdot z x y * ((1 - z) / (2 * (2 - (1 - z))))
/-- `Δα₁ = Δb₂ + Δb₃` -/
theorem ang_dot (h : Mot x y z s) (T : TriDots (x s) (y s) (z s)) :
    HasDerivAt (fun s => ang (x s) (y s) (z s)) (-Dal (x s) (y s) (z s) / √(gramD (x s) (y s) (z s))) s := by
  have a := (sgn_dot h.rot T.rot).add (sgn_dot h.rot.rot T.rot.rot)
  refine (a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ang_eq_sgn _ _ _)).congr_deriv ?_
  rw [gramD_rot (x s) (y s) (z s), show gramD (z s) (x s) (y s) = gramD (x s) (y s) (z s) by unfold gramD; ring]
  unfold Dal; ring
/-- the printed lower bound when one of `r_j, r_k` is nonpositive -/
theorem num_pos : (0 : ℝ) < 1 / 6 - 0.207 * 1.207 / (2 * 0.793) := by norm_num
theorem Dal_case {x y z : ℝ} (hx : x ≤ 0.5) (hy : -0.207 ≤ y) (hy' : y ≤ 0.5) (hz : -0.207 ≤ z) (hz' : z ≤ 0.5)
    (h : rdot y z x ≤ 0) : 1 ≤ rdot z x y ∧ 1 / 6 - 0.207 * 1.207 / (2 * 0.793) ≤ Dal x y z := by
  have h1 : 1 ≤ rdot z x y := by unfold rdot at *; norm_num at hx; linarith
  refine ⟨h1, ?_⟩
  have h2 : -0.207 ≤ rdot y z x := by unfold rdot; norm_num at *; linarith
  have f : ∀ y : ℝ, -0.207 ≤ y → y ≤ 0.5 → 1 / 6 ≤ (1 - y) / (2 * (2 - (1 - y))) ∧
      (1 - y) / (2 * (2 - (1 - y))) ≤ 1.207 / (2 * 0.793) := by
    intro y a b; norm_num at a b
    exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith,
      by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; norm_num; linarith⟩
  obtain ⟨a1, a2⟩ := f y hy hy'
  obtain ⟨b1, b2⟩ := f z hz hz'
  unfold Dal
  generalize (1 - y) / (2 * (2 - (1 - y))) = u at *
  generalize (1 - z) / (2 * (2 - (1 - z))) = v at *
  have m1 : -(0.207 * (1.207 / (2 * 0.793))) ≤ rdot y z x * u := by
    have : -(0.207 * u) ≤ rdot y z x * u := by nlinarith
    have : 0.207 * u ≤ 0.207 * (1.207 / (2 * 0.793)) := by linarith
    linarith
  have m2 : 1 / 6 ≤ rdot z x y * v := by nlinarith
  linarith
/-- `Δα₁ > 0` in the stated dot range -/
theorem Dal_pos {x y z : ℝ} (hx : x ≤ 0.5) (hy : -0.207 ≤ y) (hy' : y ≤ 0.5) (hz : -0.207 ≤ z)
    (hz' : z ≤ 0.5) : 0 < Dal x y z := by
  have num := num_pos
  rcases le_or_gt (rdot y z x) 0 with h | h
  · exact num.trans_le (Dal_case hx hy hy' hz hz' h).2
  rcases le_or_gt (rdot z x y) 0 with h' | h'
  · have e : Dal x z y = Dal x y z := by unfold Dal; rw [rdot_swap z x y, rdot_swap y z x]; ring
    rw [← e]; exact num.trans_le (Dal_case hx hz hz' hy hy' (by rw [rdot_swap]; exact h')).2
  · have : ∀ y : ℝ, -0.207 ≤ y → y ≤ 0.5 → 0 < (1 - y) / (2 * (2 - (1 - y))) := fun y a b => by
      norm_num at a b; apply div_pos <;> linarith
    exact add_pos (mul_pos h (this y hy hy')) (mul_pos h' (this z hz hz'))

/-! ### Section 2 -/

/-- `∑ pᵢ = (9 - |∑ vᵢ|²)/2` for unit vectors -/
theorem sum_p {u v w : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (1 - inner ℝ v w) + (1 - inner ℝ w u) + (1 - inner ℝ u v) = (9 - ‖u + v + w‖ ^ 2) / 2 := by
  have e : ‖u + v + w‖ ^ 2 = 3 + 2 * (inner ℝ v w + inner ℝ w u + inner ℝ u v) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu, hv, hw, real_inner_comm u w]; ring
  rw [e]; ring
/-- all projections onto a unit normal are `h`: `∑ pᵢ ≤ (9/2)(1-h²)`, below `2.714` for `h ≥ .63` -/
theorem sum_p_le {u v w n : V3} {h : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hn : ‖n‖ = 1)
    (h1 : inner ℝ u n = h) (h2 : inner ℝ v n = h) (h3 : inner ℝ w n = h) (hh : 0.63 ≤ h) :
    (1 - inner ℝ v w) + (1 - inner ℝ w u) + (1 - inner ℝ u v) ≤ 9 / 2 * (1 - h ^ 2) ∧
    9 / 2 * (1 - h ^ 2) < 2.714 := by
  have e : inner ℝ (u + v + w) n = 3 * h := by rw [inner_add_left, inner_add_left, h1, h2, h3]; ring
  have c := real_inner_le_norm (u + v + w) n
  rw [e, hn, mul_one] at c
  constructor
  · rw [sum_p hu hv hw]; norm_num at hh; nlinarith [norm_nonneg (u + v + w)]
  · norm_num at hh ⊢; nlinarith
/-- `1 ≤ q ≤ Q` and `Q > p` for `Q = 2.714 - p` -/
theorem q_range {p b c : ℝ} (hb : 1 / 2 ≤ b) (hc : 1 / 2 ≤ c) (hp : p ≤ 1.207) (h : p + b + c ≤ 2.714) :
    1 ≤ b + c ∧ b + c ≤ 2.714 - p ∧ p < 2.714 - p := by
  norm_num at *; refine ⟨by linarith, by linarith, by linarith⟩
/-- `L(p,q)`: affine in `q`, with the two printed values at `q = 1, Q` -/
noncomputable def Lq (p q : ℝ) : ℝ := (2.35 - 1.35 * p) * (p - 1) +
  (q - 1) / (2.714 - p - 1) * ((2.25 - 1.19 * p) * (p - (2.714 - p)) - (2.35 - 1.35 * p) * (p - 1))
theorem Lq_ends {p : ℝ} (hp : p ≤ 1.207) : Lq p 1 = (2.35 - 1.35 * p) * (p - 1) ∧
    Lq p (2.714 - p) = (2.25 - 1.19 * p) * (p - (2.714 - p)) := by
  have : 2.714 - p - 1 ≠ 0 := by norm_num at *; linarith
  unfold Lq; constructor
  · simp
  · rw [div_self this]; ring
theorem Lq_eq {p : ℝ} (hp : p ≤ 1.207) (q : ℝ) : LL p q = (1.714 - p) * Lq p q := by
  have : 2.714 - p - 1 ≠ 0 := by norm_num at *; linarith
  unfold LL Lq; field_simp; ring
/-- the identity for `ρ²` -/
theorem rho_sq {p b c : ℝ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) :
    gramD (1 - p) (1 - b) (1 - c) / gramM2 (1 - p) (1 - b) (1 - c) =
      (2 - p) / p - ((b + c) - p) ^ 2 / (2 * p * b * c) := by
  unfold gramD gramM2
  rw [show (1 - (1 - p)) = p by ring, show (1 - (1 - b)) = b by ring, show (1 - (1 - c)) = c by ring]
  field_simp; ring
/-- the lemma: `-ρ rᵢ ≥ L(pᵢ, q)` for `pᵢ ≥ c` -/
theorem minus_rho_r {p b c : ℝ} (hb : 1 / 2 ≤ b) (hc : 1 / 2 ≤ c) (hp : 16 / 27 ≤ p) (hp' : p ≤ 1.207)
    (hq : p + b + c ≤ 2.714) (hD : 0 ≤ gramD (1 - p) (1 - b) (1 - c)) :
    Lq p (b + c) ≤ -(√(gramD (1 - p) (1 - b) (1 - c)) / √(gramM2 (1 - p) (1 - b) (1 - c)) * (b + c - p)) := by
  have p0 : 0 < p := by linarith
  have b0 : 0 < b := by linarith
  have c0 : 0 < c := by linarith
  have M0 : 0 < gramM2 (1 - p) (1 - b) (1 - c) := by
    unfold gramM2; rw [show (1 - (1 - p)) = p by ring, show (1 - (1 - b)) = b by ring, show (1 - (1 - c)) = c by ring]
    positivity
  have h := slope_bound (ρ := √(gramD (1 - p) (1 - b) (1 - c)) / √(gramM2 (1 - p) (1 - b) (1 - c))) hb hc hp hp'
    (by linarith) (by positivity) (by
      rw [div_pow, sq_sqrt hD, sq_sqrt M0.le, rho_sq p0 b0 c0]; field_simp; ring)
  rw [Lq_eq hp'] at h
  have := le_of_mul_le_mul_left h (by norm_num at *; linarith)
  linarith
/-- `H(p) = √(2/p - 1)` -/
noncomputable def H (p : ℝ) : ℝ := √(2 / p - 1)
theorem rho_le_H {p b c : ℝ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) :
    √(gramD (1 - p) (1 - b) (1 - c) / gramM2 (1 - p) (1 - b) (1 - c)) ≤ H p := by
  apply sqrt_le_sqrt
  rw [rho_sq hp hb hc, show 2 / p - 1 = (2 - p) / p by field_simp]
  have : 0 ≤ ((b + c) - p) ^ 2 / (2 * p * b * c) := by positivity
  linarith
theorem H_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 2) : 0 < 2 / p - 1 := by
  rw [sub_pos, lt_div_iff₀ h0]; linarith
theorem H_deriv {p : ℝ} (h0 : 0 < p) (h1 : p < 2) : HasDerivAt H (-1 / (p ^ 2 * H p)) p := by
  have a : HasDerivAt (fun p : ℝ => 2 / p - 1) (-2 / p ^ 2) p := by
    refine (((hasDerivAt_inv h0.ne').const_mul 2).sub_const 1).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · field_simp
    · exact Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv]
  refine (a.sqrt (H_pos h0 h1).ne').congr_deriv ?_
  have := (sqrt_pos.2 (H_pos h0 h1)).ne'
  unfold H; field_simp
/-- `H'' = (3-2p)/(p⁴H³)`, positive for `p < 3/2` -/
theorem H_deriv2 {p : ℝ} (h0 : 0 < p) (h1 : p < 2) :
    HasDerivAt (fun p => -1 / (p ^ 2 * H p)) ((3 - 2 * p) / (p ^ 4 * H p ^ 3)) p := by
  have hH : 0 < H p := sqrt_pos.2 (H_pos h0 h1)
  have h2 : H p ^ 2 = 2 / p - 1 := sq_sqrt (H_pos h0 h1).le
  have a := ((hasDerivAt_pow 2 p).mul (H_deriv h0 h1))
  have b := ((a.inv (by positivity : p ^ 2 * H p ≠ 0)).const_mul (-1))
  refine (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [div_eq_mul_inv])).congr_deriv ?_
  have h3 : p * H p ^ 2 = 2 - p := by rw [h2]; field_simp
  simp only [Pi.mul_apply]
  generalize H p = u at *
  have hu := hH.ne'; have hp := h0.ne'
  field_simp
  norm_num
  linear_combination 2 * h3
/-- the two chord comparisons -/
theorem chord1 {p : ℝ} (h0 : 16 / 27 ≤ p) (h1 : p ≤ 1.207) : H p ≤ 2.25 - 1.19 * p := by
  have hp : 0 < p := by linarith
  norm_num at h1
  unfold H; rw [sqrt_le_left (by norm_num; linarith), show 2 / p - 1 = (2 - p) / p by field_simp, div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]
theorem chord2 {p : ℝ} (h0 : 16 / 27 ≤ p) (h1 : p ≤ 1) : H p ≤ 2.35 - 1.35 * p := by
  have hp : 0 < p := by linarith
  unfold H; rw [sqrt_le_left (by norm_num; linarith), show 2 / p - 1 = (2 - p) / p by field_simp, div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]
/-- `q ≤ p`: `ρ ≥ √(3-2p) ≥ 2.35 - 1.35p` -/
theorem root_chord {p b c : ℝ} (hb : 1 / 2 ≤ b) (hc : 1 / 2 ≤ c) (hq : b + c ≤ p) (h1 : p ≤ 1.207) :
    1 ≤ p ∧ 1 / 4 ≤ b * c ∧ |p - (b + c)| ≤ p - 1 ∧
    √(3 - 2 * p) ≤ √(gramD (1 - p) (1 - b) (1 - c) / gramM2 (1 - p) (1 - b) (1 - c)) ∧
    2.35 - 1.35 * p ≤ √(3 - 2 * p) := by
  have p1 : 1 ≤ p := by linarith
  have hbc : 1 / 4 ≤ b * c := by nlinarith
  norm_num at h1
  refine ⟨p1, hbc, by rw [abs_of_nonneg (by linarith)]; linarith, sqrt_le_sqrt ?_, ?_⟩
  · rw [rho_sq (by linarith) (by linarith) (by linarith)]
    have e1 : (b + c - p) ^ 2 ≤ (p - 1) ^ 2 := by nlinarith
    have e2 : (b + c - p) ^ 2 / (2 * p * b * c) ≤ (p - 1) ^ 2 / (p / 2) := by
      apply div_le_div₀ (sq_nonneg _) e1 (by linarith); nlinarith
    have e3 : (2 - p) / p - (p - 1) ^ 2 / (p / 2) = 3 - 2 * p := by field_simp; ring
    linarith
  · apply le_sqrt_of_sq_le; norm_num; nlinarith
theorem slope_order {p : ℝ} (h : 1 ≤ p) : 2.35 - 1.35 * p ≤ 2.25 - 1.19 * p := by norm_num; linarith
/-- the degree five Bernstein coefficients, from the binomial theorem -/
theorem bern5 (b : Fin 6 → ℝ) (z : ℝ) : ∑ l, b l * z ^ (l : ℕ) =
    ∑ j : Fin 6, (∑ l : Fin 6, if (l : ℕ) ≤ j then b l * ((j : ℕ).choose l) / ((5 : ℕ).choose l) else 0) *
      (((5 : ℕ).choose j) * z ^ (j : ℕ) * (1 - z) ^ (5 - (j : ℕ))) := by
  simp [Fin.sum_univ_succ, Nat.choose]; ring
/-- the exact entries of rows 1 to 6 (columns `v, b, t, u, r, H`); see `col_v`, ..., `col_H`, `col_one` -/
def exactRow : Fin 6 → Fin 6 → ℚ :=
  ![![5/54, 44/513, 0, 20639/64125, 0, 0],
    ![709273/3121398, 37955/445914, -1719682096/17066243565, 82289351/222957000, -108533208085516/287992860159375, 20172224/126416619],
    ![1010147693/2822796000, 384341693/5645592000, -5268731744071/41156365680000, 1111623521/2822796000, -5320727759774139349/8334164050200000000, 23199368131/57161619000],
    ![3657872237/7572582000, 436745237/15145164000, -9137871681049921/220816491120000000, 2938393463/7572582000, -119944637703715952507/184013742600000000000, 655879010987/904689000000],
    ![74261231/123644000, -10272769/247288000, 296684241876433/3520956093750000, 41976323/123644000, -4602420175844181412267/9013647600000000000000, 101598550817/92733000000],
    ![707/1000, -249849/1586000, 625544870738639/3240000000000000, 3621/15860, -153562373843021/486000000000000, 20022923/13500000]]
def tabRow : Fin 6 → Fin 6 → ℤ :=
  ![![93, 86, 0, 322, 0, 0], ![227, 85, -101, 369, -377, 160], ![358, 68, -128, 394, -638, 406],
    ![483, 29, -41, 388, -652, 725], ![601, -42, 84, 339, -511, 1096], ![707, -158, 193, 228, -316, 1483]]
/-- the table is `1000` times the exact entries, rounded to the nearest integer; row 0 is the value at `p = .5` -/
theorem rounded : (∀ i j, round (1000 * exactRow i j) = tabRow i j) ∧
    round (1000 * ((1 : ℚ) / 2 * (1 - 1 / 2) / (2 * (2 - 1 / 2)))) = 83 ∧
    round (1000 * ((1 : ℚ) / 2 * (2.714 - 1 / 2 - 1 / 2) / (2 * (2 - 1 / 2)))) = 286 := by
  refine ⟨by decide +kernel, by norm_num [round_eq], by norm_num [round_eq]⟩

/-! ### Section 3 -/

/-- `∑ Λᵢ(pᵢ - .5) = ∑ λᵢ(qᵢ - 1)` -/
theorem lam_sum (l1 l2 l3 p1 p2 p3 : ℝ) :
    (l2 + l3) * (p1 - 0.5) + (l3 + l1) * (p2 - 0.5) + (l1 + l2) * (p3 - 0.5) =
      l1 * ((p2 + p3) - 1) + l2 * ((p3 + p1) - 1) + l3 * ((p1 + p2) - 1) := by ring
/-- `(rᵢ/M)' = rᵢ/(2M)` -/
theorem ratio_dot (h : Mot x y z s) (hM : 0 < gramM2 (x s) (y s) (z s)) :
    HasDerivAt (fun s => rdot (x s) (y s) (z s) / √(gramM2 (x s) (y s) (z s)))
      (rdot (x s) (y s) (z s) / (2 * √(gramM2 (x s) (y s) (z s)))) s := by
  have r : HasDerivAt (fun s => rdot (x s) (y s) (z s)) (-rdot (x s) (y s) (z s)) s := by
    refine (((h.dx.const_add 1).sub h.dy).sub h.dz).congr_deriv ?_
    unfold rdot; ring
  have q := sqrt_pos.2 hM
  refine (r.div (h.gM.sqrt hM.ne') q.ne').congr_deriv ?_
  have h2 := sq_sqrt hM.le
  generalize √(gramM2 (x s) (y s) (z s)) = M at *
  rw [← h2]; field_simp; ring
/-- `Δ(-a y² r/M) = -a ρ r y (2p - y/2)` where `y = p - c > 0` -/
theorem edge_dot (h : Mot x y z s) (hM : 0 < gramM2 (x s) (y s) (z s)) (a : ℝ) :
    let F := √(gramD (x s) (y s) (z s)); let M := √(gramM2 (x s) (y s) (z s))
    let Y := 1 - x s - 16 / 27; let r := rdot (x s) (y s) (z s)
    ∃ d, HasDerivAt (fun s => -a * (1 - x s - 16 / 27) ^ 2 * (rdot (x s) (y s) (z s) / √(gramM2 (x s) (y s) (z s)))) d s ∧
      -F * d = -a * (F / M) * r * (Y * (2 * (1 - x s) - Y / 2)) := by
  intro F M Y r
  have k := ((((h.dx.const_sub 1).sub_const (16 / 27)).pow 2).const_mul (-a)).mul (ratio_dot h hM)
  refine ⟨_, k, ?_⟩
  have q := (sqrt_pos.2 hM).ne'
  simp only [F, M, Y, r, Pi.pow_apply]
  field_simp; ring
/-- `p(a-bp)/(2-p) = bp + (a-2b)p/(2-p)`, with `a - 2b < 0` for `(a,b) = (1,1), (2.714,2)` -/
theorem concave_form {a b p : ℝ} (h : p < 2) : p * (a - b * p) / (2 - p) = b * p + (a - 2 * b) * p / (2 - p) := by
  have : 2 - p ≠ 0 := by linarith
  field_simp; ring
theorem concave_sign : ((1 : ℝ) - 2 * 1 < 0) ∧ ((2.714 : ℝ) - 2 * 2 < 0) := by norm_num
/-- hence concave in `p` on `p < 2` -/
theorem concave_on {a b : ℝ} (h : a - 2 * b ≤ 0) : ConcaveOn ℝ (Set.Iio 2) fun p => p * (a - b * p) / (2 - p) := by
  have c : ConvexOn ℝ (Set.Iio (2 : ℝ)) fun p => p / (2 - p) := by
    refine ⟨convex_Iio 2, fun x hx y hy s t hs ht hst => ?_⟩
    simp only [Set.mem_Iio, smul_eq_mul] at *
    have a1 : 0 < 2 - x := by linarith
    have a2 : 0 < 2 - y := by linarith
    have a3 : 0 < 2 - (s * x + t * y) := by
      have : 2 - (s * x + t * y) = s * (2 - x) + t * (2 - y) := by linear_combination (-2) * hst
      rw [this]
      rcases hs.eq_or_lt with rfl | h
      · have : t = 1 := by linarith
        subst this; linarith
      · have := mul_pos h a1; have := mul_nonneg ht a2.le; linarith
    obtain rfl : t = 1 - s := by linarith
    have e : s * (x / (2 - x)) + (1 - s) * (y / (2 - y)) - (s * x + (1 - s) * y) / (2 - (s * x + (1 - s) * y)) =
        2 * s * (1 - s) * (x - y) ^ 2 / ((2 - x) * (2 - y) * (2 - (s * x + (1 - s) * y))) := by
      field_simp; ring
    have : 0 ≤ 2 * s * (1 - s) * (x - y) ^ 2 / ((2 - x) * (2 - y) * (2 - (s * x + (1 - s) * y))) := by positivity
    linarith
  refine ⟨convex_Iio 2, fun x hx y hy s t hs ht hst => ?_⟩
  have k := c.2 hx hy hs ht hst
  have hxy := (convex_Iio (2 : ℝ)) hx hy hs ht hst
  simp only [smul_eq_mul, Set.mem_Iio] at *
  rw [concave_form hx, concave_form hy, concave_form hxy]
  have := mul_le_mul_of_nonpos_left k h
  have e : ∀ u : ℝ, (a - 2 * b) * u / (2 - u) = (a - 2 * b) * (u / (2 - u)) := fun u => by ring
  rw [e, e, e]; linarith
/-- the term `Tᵢ(B)` of the text at `q`, with the two end values `X_q, Y_q` -/
theorem Tform (K a l L d e f B p q : ℝ) (h : 16 / 27 < p) :
    TT K a l L d e f B p q (p * (q - p) / (2 * (2 - p)))
      ((max (p - 16 / 27) 0) * (2 * p - max (p - 16 / 27) 0 / 2) * Lq p q) =
    K * (p * (q - p) / (2 * (2 - p))) + a * ((max (p - 16 / 27) 0) * (2 * p - max (p - 16 / 27) 0 / 2) * Lq p q)
      - l * (q - 1) + L * (p - 0.5) + B * p * (d + e * (if 16 / 27 < p then 1 else 0) + 2 * f * max (p - 16 / 27) 0) := by
  unfold TT; rw [if_pos h]; norm_num; ring

end KeplerHand.ThreeRows.Printed
