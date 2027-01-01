module

public import KeplerHand.Ch9A.Printed
public import KeplerHand.Ch9A.Draw
public import KeplerHand.ThreeRows.Faces
public import KeplerHand.Trig.Ratio

/-! Chapter 9, sections 1 to 6: what the text prints and the proof uses only in a weaker form or not at
all. Nothing depends on this file.

* Remark before 9.1: `add_point`, `add_point_sum`.
* 9.2: `factor_anti`, `factor_gt`, `contact_chain`, `weight_signs`.
* 9.3: `lamT`, the auxiliary numbers, and `lam_test`, the test of Chapter 10 with exactly these numbers.
* 9.4, the rational angle bound: `F_deriv`, `ratio_identity`, `R_left_end`, `paren_sign`, `agree_three`.
* 9.4, Lemma "Two draws" for a finite family of functions, as displayed in (D): `two_draws`;
  "for a quadratic the comparisons are exact": `quad_segment`, `quad_ray`.
* 9.5: `z_range`, `eta_le_three`, `eta_chain`, `lift_lower`.
* 9.6: `minTable6`, the table of minima, each entry the exact minimum rounded down, the sums above 90
  and the 18 sizes at most 6. -/

@[expose] public section

open Real
set_option linter.all false
namespace KeplerHand.Ch9.PrintedMore

/-! ### The remark after the theorem -/

/-- A direction `v` of dot at most `.63` with the direction of a center `p` at distance at least one from the
origin: the point `1.26 v` is at distance at least one from `p`. -/
theorem add_point {p v : V3} (hv : ‖v‖ = 1) (hp : 1 ≤ ‖p‖) (h : inner ℝ (‖p‖⁻¹ • p) v ≤ 0.63) :
    1 ≤ ‖p - (1.26 : ℝ) • v‖ := by
  have h0 : 0 < ‖p‖ := by linarith
  have e : inner ℝ p v = ‖p‖ * inner ℝ (‖p‖⁻¹ • p) v := by
    rw [inner_smul_left]; simp; field_simp
  have h1 : inner ℝ p v ≤ ‖p‖ * 0.63 := by rw [e]; exact mul_le_mul_of_nonneg_left h h0.le
  have h2 : ‖p - (1.26 : ℝ) • v‖ ^ 2 = ‖p‖ ^ 2 - 2 * (1.26 * inner ℝ p v) + 1.26 ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hv]; norm_num
  have h3 : (1 : ℝ) ≤ ‖p - (1.26 : ℝ) • v‖ ^ 2 := by rw [h2]; nlinarith
  nlinarith [norm_nonneg (p - (1.26 : ℝ) • v)]
/-- the sum of the lifts of the fourteen points -/
theorem add_point_sum {S : ℝ} (h : S ≤ 0.26) : S + (1.26 - 1) ≤ 0.52 := by linarith

/-! ### Section 2 -/

/-- `(3+s)/(1+s/2)²` decreases -/
theorem factor_anti : StrictAntiOn (fun s : ℝ => (3 + s) / (1 + s / 2) ^ 2) (Set.Icc 0 0.26) := by
  intro a ha b hb hab
  have a0 := ha.1; have b0 := hb.1
  show (3 + b) / (1 + b / 2) ^ 2 < (3 + a) / (1 + a / 2) ^ 2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (3 + a) * (1 + b / 2) ^ 2 - (3 + b) * (1 + a / 2) ^ 2 =
      (b - a) * (2 + 3 / 4 * (a + b) + a * b / 4) := by ring
  nlinarith [mul_pos (sub_pos.2 hab) (show 0 < 2 + 3 / 4 * (a + b) + a * b / 4 by positivity)]
theorem factor_gt : (2.5 : ℝ) < (3 + 0.26) / (1 + 0.26 / 2) ^ 2 := by norm_num
/-- (9.2), the two inequalities after the expansion `ContactExpand` -/
theorem contact_chain {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 0.26) :
    0.5 + (u + v) / 2 - (3 + u + v) / (2 * (1 + u) * (1 + v)) * (u * v)
      ≤ 0.5 + (u + v) / 2 - 1.25 * u * v ∧ 0.5 + (u + v) / 2 - 1.25 * u * v ≤ 0.63 := by
  have k : 1.25 ≤ (3 + u + v) / (2 * (1 + u) * (1 + v)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - v), mul_nonneg hu hv]
  have := mul_nonneg hu hv
  exact ⟨by nlinarith, by nlinarith⟩

/-- `wᵢ > gᵢ ≥ .26 mᵢ ≥ 0`, `sᵢ ≥ 0`, and `gᵢ = 0` outside degree five (labels `A`, `X`) -/
theorem weight_signs (x : Lab) : vert x 2 < vert x 0 ∧ 0.26 * vert x 3 ≤ vert x 2 ∧ 0 ≤ 0.26 * vert x 3 ∧
    0 ≤ vert x 1 ∧ (Printed.dgr x ≠ 5 → vert x 2 = 0) := by
  cases x <;> norm_num [vert, Printed.dgr]

/-! ### Section 3: the auxiliary numbers -/

/-- `λ₁, λ₂, λ₃` in the displayed order of each face, unit `10⁻⁴` -/
def lamT : List ((Lab × Lab × Lab) × (ℤ × ℤ × ℤ)) :=
  [((.A, .C, .X), (2700, -400, 100)), ((.A, .B, .C), (4500, -1600, 3300)),
   ((.A, .B, .E), (3300, 4500, 500)), ((.B, .B, .C), (3200, 3200, -500)),
   ((.B, .D, .E), (3800, 4100, 5400)), ((.B, .B, .D), (3500, 3500, -3900)),
   ((.D, .D, .E), (2200, 2200, 4000))]
/-- the test of Chapter 10 holds for each face with the printed `λ` -/
theorem lam_test : ∀ r ∈ lamT, ThreeRows.Test (face r.1.1 r.1.2.1 r.1.2.2).w (face r.1.1 r.1.2.1 r.1.2.2).g
    (face r.1.1 r.1.2.1 r.1.2.2).A (face r.1.1 r.1.2.1 r.1.2.2).D (face r.1.1 r.1.2.1 r.1.2.2).E
    (face r.1.1 r.1.2.1 r.1.2.2).H ![r.2.1 / 10000, r.2.2.1 / 10000, r.2.2.2 / 10000] := by
  intro r hr
  simp only [lamT, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · convert tACX using 2 <;> norm_num
  · convert tABC using 2 <;> norm_num
  · convert tABE using 2 <;> norm_num
  · convert tBBC using 2 <;> norm_num
  · convert tBDE using 2 <;> norm_num
  · convert tBBD using 2 <;> norm_num
  · convert tDDE using 2 <;> norm_num
/-- the example under the edge table: on `ACX` the transfer of the edge `AC` -/
theorem edge_example : edge .A .C .X 1 = 4561 ∧ edge .A .C .X 2 = 2132 ∧ edge .A .C .X 5 = -3500 ∧
    edge .A .C .X 6 = 16532 ∧ 0 < edge .A .C .X 1 ∧ 0 < edge .A .C .X 2 ∧ (∀ i, edge .C .X .A i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> norm_num [edge, edge₀]

/-! ### Section 4: the rational bound for every angle -/

/-- `F(h) = (α - A_*)/√2` as a function of `h = (1 - 3 cos α)/4` -/
noncomputable def F (h : ℝ) : ℝ := (arccos ((1 - 4 * h) / 3) - Astar) / √2
theorem F_eq {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) : F ((1 - 3 * cos α) / 4) = (α - Astar) / √2 := by
  unfold F; rw [show (1 - 4 * ((1 - 3 * cos α) / 4)) / 3 = cos α by ring, arccos_cos h0 h1]
theorem h_range (α : ℝ) : -0.5 ≤ (1 - 3 * cos α) / 4 ∧ (1 - 3 * cos α) / 4 ≤ 1 :=
  ⟨by linarith [cos_le_one α], by linarith [neg_one_le_cos α]⟩
set_option maxHeartbeats 1600000 in
/-- `F'(h) = [(1-h)(1+2h)]^{-1/2}` -/
theorem F_deriv {h : ℝ} (h0 : -0.5 < h) (h1 : h < 1) : HasDerivAt F (√((1 - h) * (1 + 2 * h)))⁻¹ h := by
  have hq : 0 < (1 - h) * (1 + 2 * h) := mul_pos (by linarith) (by norm_num at h0; linarith)
  have e : 1 - ((1 - 4 * h) / 3) ^ 2 = 8 / 9 * ((1 - h) * (1 + 2 * h)) := by ring
  have d1 : HasDerivAt (fun h : ℝ => (1 - 4 * h) / 3) (-4 / 3) h := by
    have := (((hasDerivAt_id h).const_mul 4).const_sub 1).div_const 3
    refine this.congr_deriv ?_; norm_num
  have d := (((hasDerivAt_arccos (x := (1 - 4 * h) / 3) (by norm_num at *; linarith)
    (by norm_num at *; linarith)).comp h d1).sub_const Astar).div_const √2
  refine d.congr_deriv ?_
  rw [e, sqrt_mul (by norm_num)]
  have s2 : √2 * √(8 / 9 : ℝ) = 4 / 3 := by
    rw [← sqrt_mul (by norm_num)]; rw [show (2 * (8 / 9) : ℝ) = (4 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hs := sqrt_pos.2 hq
  have h8 : 0 < √(8 / 9 : ℝ) := sqrt_pos.2 (by norm_num)
  have h2 : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
  generalize √((1 - h) * (1 + 2 * h)) = S at hs ⊢
  generalize √(8 / 9 : ℝ) = r at s2 h8 ⊢
  generalize √(2 : ℝ) = r2 at s2 h2 ⊢
  have a := hs.ne'; have b := h8.ne'; have c := h2.ne'
  rw [show -(1 / (r * S)) * (-4 / 3) / r2 = (4 / 3) / (r2 * r) * S⁻¹ by field_simp, s2]
  norm_num
/-- `R'` -/
noncomputable def R1 (h : ℝ) : ℝ := (209 * h ^ 2 + 228 * h + 72) / (2 * (11 * h + 6) ^ 2)
theorem R1_pos {h : ℝ} (h0 : -0.5 ≤ h) : 0 < R1 h := by
  have : 0 < 11 * h + 6 := by norm_num at h0; linarith
  unfold R1; have : 0 < 209 * h ^ 2 + 228 * h + 72 := by nlinarith [sq_nonneg (209 * h + 114)]
  positivity
/-- the displayed identity, `v = h + 1/2` -/
theorem ratio_identity {h : ℝ} (h0 : -0.5 ≤ h) :
    4 * (11 * h + 6) ^ 4 * (1 - (1 - h) * (1 + 2 * h) * R1 h ^ 2) =
      h ^ 3 * (87362 * (h + 1 / 2) ^ 3 + 15884 * (h + 1 / 2) ^ 2 + 4667 * (h + 1 / 2) / 2 - 2) := by
  have : 11 * h + 6 ≠ 0 := by norm_num at h0; linarith
  unfold R1; field_simp; ring
theorem R_left_end : Rrat (-0.5) = -5 / 4 ∧ F (-0.5) = -Astar / √2 ∧ -5 / 4 < F (-0.5) ∧ F 0 = 0 ∧
    Rrat 0 = 0 := by
  have e : F (-0.5) = -Astar / √2 := by unfold F; norm_num [arccos_one]
  have s : 1.4 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  refine ⟨by norm_num [Rrat], e, ?_, by simp [F, Astar], by simp [Rrat]⟩
  rw [e, div_lt_div_iff₀ (by norm_num) (by linarith)]
  nlinarith [Astar_lt]
/-- the parenthesis, as a function of `h` -/
noncomputable def qp (h : ℝ) : ℝ := 87362 * (h + 1/2) ^ 3 + 15884 * (h + 1/2) ^ 2 + 4667 * (h + 1/2) / 2 - 2
/-- the parenthesis `87362v³+15884v²+4667v/2-2` increases through zero between `h = -.5` and `h = 0` -/
theorem paren_sign : ∃ h₀ : ℝ, -0.5 < h₀ ∧ h₀ < 0 ∧
    (∀ h, -0.5 ≤ h → h < h₀ → qp h < 0) ∧ (∀ h, h₀ < h → 0 < qp h) := by
  have hc : ContinuousOn qp (Set.Icc (-0.5) 0) := by
    have c : Continuous fun h : ℝ => h + 1/2 := continuous_id.add continuous_const
    exact ((((continuous_const.mul (c.pow 3)).add (continuous_const.mul (c.pow 2))).add
      ((continuous_const.mul c).div_const 2)).sub continuous_const).continuousOn
  have mono : ∀ x y, -0.5 ≤ x → x < y → qp x < qp y := by
    intro x y hx hxy
    have a : 0 ≤ x + 1 / 2 := by norm_num at hx; linarith
    have b : x + 1 / 2 < y + 1 / 2 := by linarith
    have p2 : (x + 1/2) ^ 2 < (y + 1/2) ^ 2 := by gcongr
    have p3 : (x + 1/2) ^ 3 < (y + 1/2) ^ 3 := by gcongr
    unfold qp; linarith
  have h0 : (0 : ℝ) ∈ Set.Ioo (qp (-0.5)) (qp 0) := by unfold qp; norm_num
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo (by norm_num) hc h0
  refine ⟨c, hc1.1, hc1.2, fun h a b => ?_, fun h a => ?_⟩
  · have := mono h c a b; rwa [hc2] at this
  · have := mono c h hc1.1.le a; rwa [hc2] at this
set_option maxHeartbeats 1600000 in
/-- "The bound agrees through degree three at `h = 0`": `F(0) = R(0)` and `F' - R'` is `O(h³)` -/
theorem agree_three : (fun h => (√((1 - h) * (1 + 2 * h)))⁻¹ - R1 h) =O[nhds 0] fun h : ℝ => h ^ 3 := by
  refine Asymptotics.IsBigO.of_bound 60000 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num)] with h hh
  rw [mem_ball_zero_iff, norm_eq_abs, abs_lt] at hh
  obtain ⟨h0, h1⟩ := hh
  have id := ratio_identity (h := h) (by norm_num; linarith)
  have hq : 0.7 ≤ (1 - h) * (1 + 2 * h) := by nlinarith
  set s := √((1 - h) * (1 + 2 * h)) with hs
  have ss : s ^ 2 = (1 - h) * (1 + 2 * h) := sq_sqrt (by linarith)
  have s0 : 0.8 ≤ s := by rw [hs]; exact le_sqrt_of_sq_le (by linarith)
  have R0 := R1_pos (h := h) (by norm_num; linarith)
  set P := 87362 * (h + 1/2) ^ 3 + 15884 * (h + 1/2) ^ 2 + 4667 * (h + 1/2) / 2 - 2 with hP
  have hP1 : |P| ≤ 40000 := by
    have a : 0 ≤ h + 1/2 := by linarith
    have b : h + 1/2 ≤ 0.6 := by linarith
    have p2 : (h + 1/2) ^ 2 ≤ 0.6 ^ 2 := by gcongr
    have p3 : (h + 1/2) ^ 3 ≤ 0.6 ^ 3 := by gcongr
    rw [abs_le]; constructor
    · have := pow_nonneg a 2; have := pow_nonneg a 3; linarith
    · norm_num at p2 p3; linarith
  have hk : 1 ≤ (11 * h + 6) ^ 4 := one_le_pow₀ (by linarith)
  have key : (s⁻¹ - R1 h) * (4 * (11 * h + 6) ^ 4 * (s * (1 + s * R1 h))) = h ^ 3 * P := by
    rw [← id, ← ss]; field_simp; ring
  have hD : 1 ≤ 4 * (11 * h + 6) ^ 4 * (s * (1 + s * R1 h)) := by
    have : 0.8 ≤ s * (1 + s * R1 h) := by nlinarith [mul_pos (show 0 < s by linarith) R0]
    nlinarith
  rw [norm_eq_abs, norm_eq_abs]
  calc |s⁻¹ - R1 h| ≤ |s⁻¹ - R1 h| * |4 * (11 * h + 6) ^ 4 * (s * (1 + s * R1 h))| :=
        le_mul_of_one_le_right (abs_nonneg _) (hD.trans (le_abs_self _))
    _ = |h ^ 3| * |P| := by rw [← abs_mul, key, abs_mul]
    _ ≤ 60000 * |h ^ 3| := by nlinarith [abs_nonneg (h ^ 3)]

/-! ### Section 4: two draws, for a finite family -/

/-- The entries `K_{IJ}` for `I, J ∈ {0, ..., n}` (`none` is the node `0`); `s = ∑ pᵢ`. -/
noncomputable def Kent {n : ℕ} (F : (Fin n → ℝ) → ℝ) (M : Fin n → Fin n → ℝ) (Dv Er : Fin n → ℝ) (s : ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => F 0
  | none, some i => F 0 + (Dv i - s * Er i) / 2
  | some i, none => F 0 + (Dv i - s * Er i) / 2
  | some i, some j => (F (Pi.single i 1) + F (Pi.single j 1) - M i j) / 2
theorem Kent_symm {n : ℕ} (F : (Fin n → ℝ) → ℝ) (M : Fin n → Fin n → ℝ) (Dv Er : Fin n → ℝ) (s : ℝ)
    (hM : ∀ i j, M i j = M j i) (I J) : Kent F M Dv Er s I J = Kent F M Dv Er s J I := by
  cases I <;> cases J <;> simp [Kent, hM, add_comm]
/-- the probabilities `p₀ = 1 - s, p₁, ..., pₙ` -/
noncomputable def prob {n : ℕ} (p : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1 - ∑ l, p l
  | some i => p i
/-- Lemma "Two draws" as printed: `R(p) ≥ min_ν F_ν(p)` gives (D),
`R(p) ≥ ∑_{I,J} p_I p_J min_ν K^ν_{IJ}`. The first hypothesis on `F_ν` is `F ≥ C - M_{ij} pᵢ pⱼ` with the
affine interpolation `C` along the segment, cleared of its denominator `pᵢ + pⱼ`. -/
theorem two_draws {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (R : (Fin n → ℝ) → ℝ)
    (F : ι → (Fin n → ℝ) → ℝ) (M : ι → Fin n → Fin n → ℝ) (Dv Er : ι → Fin n → ℝ)
    (hM0 : ∀ ν i, M ν i i = 0) (hMs : ∀ ν i j, M ν i j = M ν j i)
    (seg : ∀ ν (p : Fin n → ℝ) (i j : Fin n), i ≠ j → (∀ l, 0 ≤ p l) → ∑ l, p l ≤ 1 →
      p i * F ν (Function.update (Function.update p i (p i + p j)) j 0)
        + p j * F ν (Function.update (Function.update p j (p i + p j)) i 0)
        - (p i + p j) * (M ν i j * p i * p j) ≤ (p i + p j) * F ν p)
    (ray : ∀ ν (i : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (1 - x) ^ 2 * F ν 0 + 2 * x * (1 - x) * (F ν 0 + Dv ν i / 2) + x ^ 2 * F ν (Pi.single i 1)
        - Er ν i * x ^ 2 * (1 - x) ≤ F ν (Pi.single i x))
    {p : Fin n → ℝ} (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1)
    (hR : Finset.univ.inf' Finset.univ_nonempty (fun ν => F ν p) ≤ R p) :
    ∑ I, ∑ J, prob p I * prob p J *
      Finset.univ.inf' Finset.univ_nonempty (fun ν => Kent (F ν) (M ν) (Dv ν) (Er ν) (∑ l, p l) I J) ≤ R p := by
  refine le_trans ?_ hR
  refine Finset.le_inf' _ _ fun ν _ => ?_
  have hq : ∀ I, 0 ≤ prob p I := by rintro (_ | i); exacts [sub_nonneg.2 hs, hp i]
  have t := twoDraw n (F ν) (M ν) (Dv ν) (Er ν) (hM0 ν) (hMs ν) (seg ν) (ray ν) p hp hs
  refine le_trans (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
    mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ ν)) (mul_nonneg (hq I) (hq J))) ?_
  refine le_trans (le_of_eq ?_) t
  simp only [Fintype.sum_option, prob, Kent, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have : ∀ a b c d : ℝ, a = c → b = d → a + b + (b + a) = c + d + (d + c) := by intros; subst_vars; ring
  have e1 : ∑ i, (1 - ∑ l, p l) * p i * (F ν 0 + (Dv ν i - (∑ l, p l) * Er ν i) / 2) +
      ∑ i, p i * (1 - ∑ l, p l) * (F ν 0 + (Dv ν i - (∑ l, p l) * Er ν i) / 2) =
      ∑ i, 2 * (1 - ∑ l, p l) * (p i * (F ν 0 + (Dv ν i - (∑ l, p l) * Er ν i) / 2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith [e1]

/-- A quadratic on a segment varying `pᵢ, pⱼ` with fixed sum: the first comparison is an equality with
`2 M_{ij}` the second derivative in direction `eᵢ - eⱼ`. Here `q` is the restriction to the segment, `x = pᵢ`,
`σ = pᵢ + pⱼ`, `A` its leading coefficient, so the second derivative is `2A` and `M = A`. -/
theorem quad_segment (A B C σ x : ℝ) : let q := fun x : ℝ => A * x ^ 2 + B * x + C
    x * q σ + (σ - x) * q 0 - σ * (A * x * (σ - x)) = σ * q x := by intro q; simp only [q]; ring
theorem quad_segment_M (A B C x : ℝ) :
    deriv (deriv fun x : ℝ => A * x ^ 2 + B * x + C) x = 2 * A := by
  have h : deriv (fun x : ℝ => A * x ^ 2 + B * x + C) = fun x => A * (2 * x) + B := by
    funext y
    have := (((hasDerivAt_pow 2 y).const_mul A).add ((hasDerivAt_id y).const_mul B)).add_const C
    refine (this.congr_deriv ?_).deriv; simp
  rw [h]
  have := (((hasDerivAt_id x).const_mul 2).const_mul A).add_const B
  refine (this.congr_deriv ?_).deriv; simp; ring
/-- and on a ray the second comparison is an equality with `E = 0` -/
theorem quad_ray (A B C x : ℝ) : let q := fun x : ℝ => A * x ^ 2 + B * x + C
    (1 - x) ^ 2 * q 0 + 2 * x * (1 - x) * (q 0 + B / 2) + x ^ 2 * q 1 = q x := by intro q; simp only [q]; ring

/-! ### Section 5 -/

/-- `-.13 ≤ z ≤ .7062` for `z = .5 - t` -/
theorem z_range {t : Fin 3 → ℝ} (h : Priced t) (i : Fin 3) : -0.13 ≤ 0.5 - t i ∧ 0.5 - t i ≤ 0.7062 := by
  have := h.lo i; have := h.hi i; constructor <;> linarith
/-- `δᵢ > -.681` from `αᵢ > .55` -/
theorem del_lower {α : ℝ} (h : 0.55 < α) : -0.681 < α - Astar := by linarith [Astar_lt]
/-- `η = (3+x+y)/((1+x)(1+y))` -/
noncomputable def eta (x y : ℝ) : ℝ := (3 + x + y) / ((1 + x) * (1 + y))
theorem eta_le_three {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : eta x y ≤ 3 := by
  unfold eta; rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hx hy]
theorem eta_factor_pos {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.26) (hy : 0 ≤ y) : 0 < 1 - eta x y * x := by
  have := eta_le_three hx hy; nlinarith
/-- the displayed chain -/
theorem eta_chain {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 0.26) :
    (eta x y)⁻¹ - x = (1 - 2 * x + y - x ^ 2) / (3 + x + y) ∧
    (1 - 2 * x + y - x ^ 2) / (3 + x + y) ≤ (1 + x + y) / (3 + x + y) ∧
    (1 + x + y) / (3 + x + y) ≤ 1.26 / 3.26 ∧ (1.26 / 3.26 : ℝ) < 1 / 2.58 := by
  have h3 : 0 < 3 + x + y := by positivity
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · unfold eta; rw [inv_div]; field_simp; ring
  · gcongr; nlinarith
  · rw [div_le_div_iff₀ h3 (by norm_num)]; nlinarith
/-- an incident dot `.5 + S/2`: `S ≤ x + (1 - ηx) y` gives `y ≥ [S-x]₊ (1 + 2.58x)` -/
theorem lift_lower {x y S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 0.26)
    (hS : 0.5 + S / 2 ≤ contact (1 + x) (1 + y)) :
    S ≤ x + (1 - eta x y * x) * y ∧ pos (S - x) * (1 + 2.58 * x) ≤ y := by
  have h1 : S ≤ x + (1 - eta x y * x) * y := by
    rw [show contact (1 + x) (1 + y) = 0.5 + (x + y) / 2 - eta x y / 2 * (x * y) by
      unfold contact eta; field_simp; ring] at hS
    linarith
  refine ⟨h1, ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := eta_chain hx hy h
  have e0 : 0 < eta x y := by unfold eta; positivity
  have ef := eta_factor_pos hx (by linarith) hy
  have k : 2.58 ≤ eta x y * (1 + 2.58 * x) := by
    have : (eta x y)⁻¹ ≤ (1 + 2.58 * x) / 2.58 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (eta x y)⁻¹ - x < 1 / 2.58 := by linarith
      rw [lt_div_iff₀ (by norm_num)] at this; linarith
    rw [le_div_iff₀ (by norm_num)] at this
    have := mul_le_mul_of_nonneg_left this e0.le
    rwa [← mul_assoc, mul_inv_cancel₀ e0.ne', one_mul] at this
  unfold pos
  rcases le_total (S - x) 0 with h0 | h0
  · rw [max_eq_right h0]; simpa using hy
  · rw [max_eq_left h0]
    calc (S - x) * (1 + 2.58 * x) ≤ (1 - eta x y * x) * y * (1 + 2.58 * x) := by gcongr; linarith
      _ ≤ 1 * y := by
        have : (1 - eta x y * x) * (1 + 2.58 * x) ≤ 1 := by nlinarith
        nlinarith
      _ = y := one_mul y

/-! ### Section 6: the table of minima -/

/-- the seven rows of Chapter 10, in thousandths: `v, b, t, u, r, H` -/
def row10 : Fin 7 → Fin 6 → ℤ :=
  ![![0, 83, 0, 286, 0, 0], ![93, 86, 0, 322, 0, 0], ![227, 85, -101, 369, -377, 160],
    ![358, 68, -128, 394, -638, 406], ![483, 29, -41, 388, -652, 725], ![601, -42, 84, 339, -511, 1096],
    ![707, -158, 193, 228, -316, 1483]]
/-- `K, a, Λ, d, e, f` at the first letter of `x y z`, unit `10⁻⁴` -/
def kk (x y z : Lab) : ℤ := vertZ y 0 + vertZ z 0 - vertZ y 2 - vertZ z 2
/-- `U + B V` in units of `10⁻⁹`, `B` in hundredths -/
def UV (B : ℤ) (K a l L d e f : ℤ) (r : Fin 7) : ℤ :=
  let R := row10 r
  let E := if r = 0 then 0 else if r = 1 then min 0 e else e
  100 * (min (K * R 1 + a * R 2) (K * R 3 + a * R 4 - (1214 - R 0) * l) + R 0 * L)
    + B * ((500 + R 0) * (d + E) + f * R 5)
def min7 (g : Fin 7 → ℤ) : ℤ := min (g 0) (min (g 1) (min (g 2) (min (g 3) (min (g 4) (min (g 5) (g 6))))))
/-- the minimum at the first letter, rounded down in units of `10⁻⁴` -/
def m6 (B : ℤ) (x y z : Lab) (l L : ℤ) : ℤ :=
  min7 (UV B (kk x y z) (edgeZ y z x 0) l L (edgeZ y z x 1) (edgeZ y z x 2) (edgeZ y z x 3)) / 100000
/-- `K + a + |λ| + |Λ| + |d| + |e| + |f|` -/
def size6 (x y z : Lab) (l L : ℤ) : ℤ := kk x y z + edgeZ y z x 0 + |l| + |L| + |edgeZ y z x 1|
  + |edgeZ y z x 2| + |edgeZ y z x 3|
/-- the printed table: `B = .59`, then `B = 1` -/
def tab6 : List ((Lab × Lab × Lab) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  [((.A, .C, .X), (-1316, 742, 2686), (-1316, 742, 3621)),
   ((.A, .B, .C), (-318, -1157, 1855), (435, -3665, 3564)),
   ((.A, .B, .E), (2193, 737, -723), (2622, 737, -3053)),
   ((.B, .B, .C), (-1037, -1037, 2430), (-1818, -1818, 3998)),
   ((.B, .D, .E), (2445, -11, -1147), (2869, -650, -1512)),
   ((.B, .B, .D), (1179, 1179, -1981), (2562, 2562, -4786)),
   ((.D, .D, .E), (441, 441, 1233), (-480, -480, 1233))]
theorem minTable6 : ∀ r ∈ tab6, ∀ q ∈ lamT, q.1 = r.1 →
    let x := r.1.1; let y := r.1.2.1; let z := r.1.2.2
    let l := q.2
    (m6 59 x y z l.1 (l.2.1 + l.2.2), m6 59 y z x l.2.1 (l.2.2 + l.1), m6 59 z x y l.2.2 (l.1 + l.2.1)) = r.2.1 ∧
    (m6 100 x y z l.1 (l.2.1 + l.2.2), m6 100 y z x l.2.1 (l.2.2 + l.1), m6 100 z x y l.2.2 (l.1 + l.2.1)) = r.2.2 ∧
    90 < r.2.1.1 + r.2.1.2.1 + r.2.1.2.2 ∧ 90 < r.2.2.1 + r.2.2.2.1 + r.2.2.2.2 ∧
    size6 x y z l.1 (l.2.1 + l.2.2) ≤ 60000 ∧ size6 y z x l.2.1 (l.2.2 + l.1) ≤ 60000 ∧
    size6 z x y l.2.2 (l.1 + l.2.1) ≤ 60000 := by decide +kernel
/-- every face of `lamT` occurs in `tab6`, in the same order -/
theorem tab6_faces : tab6.map (·.1) = lamT.map (·.1) := by decide +kernel
/-- there are 18 choices of a face and a distinguished letter in it, and 33 orders -/
theorem count18 : ((lamT.map fun r => ({r.1.1, r.1.2.1, r.1.2.2} : Finset Lab).card).sum) = 18 := by
  decide +kernel

end KeplerHand.Ch9.PrintedMore
