module

public import KeplerHand.CircleCurv
public import KeplerHand.Numerics.Interval

/-! Pair concavity for edge terms `min(K, λ(1+t)^{1/3}) b` (Chapter 2, Section 3, the table of
four test points), stated for any `K ≥ 2` and `1.77 ≤ λ ≤ 2.251`. -/

@[expose] public section

open Filter Topology Real
namespace KeplerHand

/-! ### arctan at rational points -/

def atanChk (S n d a b e : ℕ) : Bool :=
  match (Num.I.rat S n d).atan S with
  | some c => decide (0 < d ∧ 0 < e ∧ (a : ℤ) * S ≤ c.lo * e ∧ c.hi * e ≤ (b : ℤ) * S)
  | none => false

theorem atan_of_chk {S n d a b e : ℕ} (hS : 0 < S) (h : atanChk S n d a b e = true) :
    (a : ℝ) / e ≤ arctan ((n : ℝ) / d) ∧ arctan ((n : ℝ) / d) ≤ (b : ℝ) / e := by
  unfold atanChk at h
  split at h
  · rename_i c hc
    obtain ⟨d0, e0, h1, h2⟩ := of_decide_eq_true h
    have m0 : Num.Mem S ((n : ℝ) / d) (Num.I.rat S n d) := by
      have := Num.mem_rat (S := S) hS (n : ℤ) d0
      rwa [Int.cast_natCast] at this
    obtain ⟨m1, m2⟩ := Num.mem_atan hS m0 hc
    have S0 : (0 : ℝ) < S := by exact_mod_cast hS
    have e0' : (0 : ℝ) < e := by exact_mod_cast e0
    have h1' : (a : ℝ) * S ≤ c.lo * e := by exact_mod_cast h1
    have h2' : (c.hi : ℝ) * e ≤ b * S := by exact_mod_cast h2
    constructor
    · rw [div_le_iff₀ e0']
      have := mul_le_mul_of_nonneg_right m1 e0'.le
      refine le_of_mul_le_mul_right (a := (S : ℝ)) ?_ S0
      linarith
    · rw [le_div_iff₀ e0']
      have := mul_le_mul_of_nonneg_right m2 e0'.le
      refine le_of_mul_le_mul_right (a := (S : ℝ)) ?_ S0
      linarith
  · cases h

private theorem up_aux {R r c x i t : ℝ} (R0 : 0 ≤ R) (c0 : 0 < c) (q : R ≤ r) (i0 : 0 ≤ i) (h : x ≤ i)
    (k : r / c * i ≤ t) : R / c * x ≤ t :=
  (mul_le_mul_of_nonneg_left h (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q c0.le) i0).trans k)
private theorem lo_aux {R r c x i t : ℝ} (r0 : 0 ≤ r) (c0 : 0 < c) (q : r ≤ R) (i0 : 0 ≤ i) (h : i ≤ x)
    (k : t ≤ r / c * i) : t ≤ R / c * x :=
  k.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q c0.le) i0).trans
    (mul_le_mul_of_nonneg_left h (div_nonneg (r0.trans q) c0.le)))

/-! ### `J_{1/3}/(h(1-h²))` at an angle given by its tangent -/

noncomputable def cubeG (h x : ℝ) : ℝ := curvJ (1/3) h x / (h * (1 - h ^ 2))

theorem curvJ_eq_cubeG {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) :
    curvJ (1/3) h x = h * (1 - h ^ 2) * cubeG h x := by
  have : 0 < 1 - h ^ 2 := by nlinarith
  unfold cubeG; field_simp

theorem cubeG_atan {h T : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    cubeG h (arctan T) = (2 * ((h ^ 2 + T ^ 2) / (1 + T ^ 2))) ^ (1/3 : ℝ) /
      (3 * ((h ^ 2 + T ^ 2) / (1 + T ^ 2)) ^ 2) *
      (2 * T / (1 + T ^ 2) + arctan (T / h) *
        (2 * T ^ 2 * (1 + 3 * T ^ 2) / (3 * (1 + T ^ 2) ^ 2 * h) -
          2 * (3 + T ^ 2) / (3 * (1 + T ^ 2) ^ 2) * h)) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have t0 : 0 < 1 + T ^ 2 := by positivity
  have c2 : cos (arctan T) ^ 2 = 1 / (1 + T ^ 2) := cos_sq_arctan T
  have s2 : sin (arctan T) ^ 2 = T ^ 2 / (1 + T ^ 2) := by
    rw [sin_sq, c2]; field_simp; ring
  have S : circS h (arctan T) = (h ^ 2 + T ^ 2) / (1 + T ^ 2) := by
    rw [circS, s2]; field_simp; ring
  have s2x : sin (2 * arctan T) = 2 * T / (1 + T ^ 2) := by
    have e := tan_mul_cos (cos_arctan_pos T).ne'
    rw [tan_arctan] at e
    rw [sin_two_mul, ← e]
    calc _ = 2 * T * cos (arctan T) ^ 2 := by ring
      _ = _ := by rw [c2]; ring
  have c2x : cos (2 * arctan T) = (1 - T ^ 2) / (1 + T ^ 2) := by
    rw [cos_two_mul, c2]; field_simp; ring
  rw [cubeG, curvJ, S, s2x, c2x, circB, tan_arctan]
  generalize (2 * ((h ^ 2 + T ^ 2) / (1 + T ^ 2))) ^ (1/3 : ℝ) = Q
  have hT : 0 < h ^ 2 + T ^ 2 := by positivity
  field_simp
  ring

private theorem cbrt_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ≤ r ^ 3) : x ^ (1/3 : ℝ) ≤ r := by
  calc x ^ (1/3 : ℝ) ≤ (r ^ 3) ^ (1/3 : ℝ) := rpow_le_rpow hx h (by norm_num)
    _ = r := by rw [← rpow_natCast, ← rpow_mul hr]; norm_num
private theorem le_cbrt {x r : ℝ} (hr : 0 ≤ r) (h : r ^ 3 ≤ x) : r ≤ x ^ (1/3 : ℝ) := by
  calc r = (r ^ 3) ^ (1/3 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hr]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) h (by norm_num)

private theorem test1 : cubeG 0.63 (arctan 0.3094) ≤ 0.193 := by
  have := atan_of_chk (S := 1000000000) (n := 3094) (d := 6300) (a := 4565) (b := 4566) (e := 10000) (by norm_num)
    (by decide +kernel)
  rw [cubeG_atan (by norm_num) (by norm_num),
    show (0.3094:ℝ) / 0.63 = ((3094:ℕ):ℝ) / ((6300:ℕ):ℝ) by norm_num]
  generalize arctan (((3094:ℕ):ℝ) / ((6300:ℕ):ℝ)) = A at *
  have R0 := (show (0:ℝ) ≤ (2 * ((0.63 ^ 2 + 0.3094 ^ 2) / (1 + 0.3094 ^ 2))) ^ (1/3 : ℝ) by positivity)
  have q := cbrt_le (x := 2 * ((0.63 ^ 2 + 0.3094 ^ 2) / (1 + 0.3094 ^ 2))) (r := 0.966)
    (by norm_num) (by norm_num) (by norm_num)
  generalize (2 * ((0.63 ^ 2 + 0.3094 ^ 2) / (1 + 0.3094 ^ 2)) : ℝ) ^ (1/3 : ℝ) = R at *
  obtain ⟨a1, a2⟩ := this
  norm_num at a1 a2 q ⊢
  exact up_aux (i := 0.12) (by assumption) (by norm_num) q (by norm_num) (by norm_num; linarith)
    (by norm_num)

private theorem test2 : 0.280 ≤ cubeG 0.83 (arctan 0.585) := by
  have := atan_of_chk (S := 1000000000) (n := 585) (d := 830) (a := 6139) (b := 6140) (e := 10000) (by norm_num)
    (by decide +kernel)
  rw [cubeG_atan (by norm_num) (by norm_num),
    show (0.585:ℝ) / 0.83 = ((585:ℕ):ℝ) / ((830:ℕ):ℝ) by norm_num]
  generalize arctan (((585:ℕ):ℝ) / ((830:ℕ):ℝ)) = A at *
  have q := le_cbrt (x := 2 * ((0.83 ^ 2 + 0.585 ^ 2) / (1 + 0.585 ^ 2))) (r := 1.1535)
    (by norm_num) (by norm_num)
  generalize (2 * ((0.83 ^ 2 + 0.585 ^ 2) / (1 + 0.585 ^ 2)) : ℝ) ^ (1/3 : ℝ) = R at *
  obtain ⟨a1, a2⟩ := this
  norm_num at a1 a2 q ⊢
  exact lo_aux (i := 0.431) (by norm_num) (by norm_num) q (by norm_num) (by norm_num; linarith)
    (by norm_num)

private theorem test3 : cubeG 0.63 (arctan 0.548) ≤ 0.610 := by
  have := atan_of_chk (S := 1000000000) (n := 548) (d := 630) (a := 7159) (b := 7160) (e := 10000) (by norm_num)
    (by decide +kernel)
  rw [cubeG_atan (by norm_num) (by norm_num),
    show (0.548:ℝ) / 0.63 = ((548:ℕ):ℝ) / ((630:ℕ):ℝ) by norm_num]
  generalize arctan (((548:ℕ):ℝ) / ((630:ℕ):ℝ)) = A at *
  have R0 := (show (0:ℝ) ≤ (2 * ((0.63 ^ 2 + 0.548 ^ 2) / (1 + 0.548 ^ 2))) ^ (1/3 : ℝ) by positivity)
  have q := cbrt_le (x := 2 * ((0.63 ^ 2 + 0.548 ^ 2) / (1 + 0.548 ^ 2))) (r := 1.024)
    (by norm_num) (by norm_num) (by norm_num)
  generalize (2 * ((0.63 ^ 2 + 0.548 ^ 2) / (1 + 0.548 ^ 2)) : ℝ) ^ (1/3 : ℝ) = R at *
  obtain ⟨a1, a2⟩ := this
  norm_num at a1 a2 q ⊢
  exact up_aux (i := 0.512) (by assumption) (by norm_num) q (by norm_num) (by norm_num; linarith)
    (by norm_num)

private theorem test4 : 0.940 ≤ cubeG 0.75 (arctan 1.09) := by
  have := atan_of_chk (S := 1000000000) (n := 109) (d := 75) (a := 9681) (b := 9682) (e := 10000) (by norm_num)
    (by decide +kernel)
  rw [cubeG_atan (by norm_num) (by norm_num),
    show (1.09:ℝ) / 0.75 = ((109:ℕ):ℝ) / ((75:ℕ):ℝ) by norm_num]
  generalize arctan (((109:ℕ):ℝ) / ((75:ℕ):ℝ)) = A at *
  have q := le_cbrt (x := 2 * ((0.75 ^ 2 + 1.09 ^ 2) / (1 + 1.09 ^ 2))) (r := 1.1695)
    (by norm_num) (by norm_num)
  generalize (2 * ((0.75 ^ 2 + 1.09 ^ 2) / (1 + 1.09 ^ 2)) : ℝ) ^ (1/3 : ℝ) = R at *
  obtain ⟨a1, a2⟩ := this
  norm_num at a1 a2 q ⊢
  exact lo_aux (i := 1.547) (by norm_num) (by norm_num) q (by norm_num) (by norm_num; linarith)
    (by norm_num)

theorem cubeG_mono {h x y : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 ≤ x) (xy : x ≤ y)
    (y1 : y < π / 2) : cubeG h x ≤ cubeG h y := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right ((curvJ_third_strictMono hh h1).monotoneOn ⟨x0, by linarith⟩
    ⟨by linarith, y1⟩ xy) (by positivity)

/-- A cap below `.686` keeps the angle below `1.036` when the height is at least `.63`. -/
theorem comp_le_of_dot {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2)
    (t : circT h x ≤ 0.686) : x ≤ 1.036 := by
  have c := cos_pos_of_abs hx
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have pl : 1 - h ^ 2 ≤ 0.6031 := by nlinarith
  have t' : 1 - 2 * (1 - h ^ 2) * cos x ^ 2 ≤ 0.686 := t
  have c2 : 0.2603 ≤ cos x ^ 2 := by nlinarith [sq_nonneg (cos x)]
  have e : cos x ^ 2 * (1 + tan x ^ 2) = 1 := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq x]
  have tl : tan x ≤ 1.686 := by
    by_contra hn
    push Not at hn
    have : 1.686 ^ 2 < tan x ^ 2 := by nlinarith
    nlinarith
  have := atan_of_chk (S := 1000000000) (n := 1686) (d := 1000) (a := 1) (b := 1036) (e := 1000)
    (by norm_num) (by decide +kernel)
  have k : arctan (tan x) ≤ arctan 1.686 := arctan_strictMono.monotone tl
  rw [arctan_tan (abs_lt.1 hx).1 (abs_lt.1 hx).2] at k
  have := this.2
  norm_num at this k ⊢
  linarith

private theorem atan_facts : (0.3 : ℝ) ≤ arctan 0.3094 ∧ arctan 0.585 ≤ 0.53 ∧ 0.5013 ≤ arctan 0.548 ∧
    arctan 1.09 ≤ 0.83 := by
  have a := (atan_of_chk (S := 1000000000) (n := 3094) (d := 10000) (a := 3) (b := 100) (e := 10)
    (by norm_num) (by decide +kernel)).1
  have b := (atan_of_chk (S := 1000000000) (n := 585) (d := 1000) (a := 0) (b := 53) (e := 100)
    (by norm_num) (by decide +kernel)).2
  have c := (atan_of_chk (S := 1000000000) (n := 548) (d := 1000) (a := 5013) (b := 100000)
    (e := 10000) (by norm_num) (by decide +kernel)).1
  have d := (atan_of_chk (S := 1000000000) (n := 109) (d := 100) (a := 0) (b := 83) (e := 100)
    (by norm_num) (by decide +kernel)).2
  norm_num at a b c d ⊢
  exact ⟨a, b, c, d⟩

/-- The table of Section 3 at the printed points `(h, x)`. -/
theorem circle_table : cubeG 0.63 0.3 ≤ 0.193 ∧ 0.280 ≤ cubeG 0.83 0.53 ∧
    cubeG 0.63 0.501 ≤ 0.610 ∧ 0.940 ≤ cubeG 0.75 0.83 := by
  obtain ⟨f1, f2, f3, f4⟩ := atan_facts
  have b (T : ℝ) := arctan_lt_pi_div_two T
  have pa := pi_gt_three
  exact ⟨(cubeG_mono (by norm_num) (by norm_num) (by norm_num) f1 (b _)).trans test1,
    test2.trans (cubeG_mono (by norm_num) (by norm_num) (arctan_nonneg.2 (by norm_num)) f2
      (by norm_num; linarith)),
    (cubeG_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num at f3 ⊢; linarith)
      (b _)).trans test3,
    test4.trans (cubeG_mono (by norm_num) (by norm_num) (arctan_nonneg.2 (by norm_num)) f4
      (by norm_num; linarith))⟩

set_option maxHeartbeats 1000000 in
/-- The table: a nonpositive angle against either partner. In units of `h (1-h²)` the loss is
at most `2.251 G` and the gain at least `1.77 G'`, respectively `1.6`. -/
theorem neg_pair {h x₁ x₂ x₃ : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃)
    (n : x₁ ≤ 0) (T2 : circT h x₂ ≤ 0.686) (T3 : circT h x₃ ≤ 0.686) :
    2.251 * cubeG h (-x₁) < 1.6 ∧ 2.251 * cubeG h (-x₁) < 1.77 * cubeG h x₂ ∧
      0 ≤ cubeG h (-x₁) ∧ 0.8 < sin (2 * x₂) ∧ 0 < x₂ := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have u2 := comp_le_of_dot hh h1 H.2.1 T2
  have u3 := comp_le_of_dot hh h1 H.2.2.1 T3
  obtain ⟨f1, f2, f3, f4⟩ := atan_facts
  have pa := pi_gt_d4
  have pb := pi_lt_d4
  have sm := H.2.2.2
  set s := -x₁ with hs
  have s0 : 0 ≤ s := by linarith
  have s1 : s ≤ 0.5013 := by norm_num at *; linarith
  have x2l : s + 0.53 ≤ x₂ := by norm_num at *; linarith
  have x2p : x₂ < π / 2 := (abs_lt.1 H.2.1).2
  have at0 (T : ℝ) : arctan T < π / 2 := arctan_lt_pi_div_two T
  have sin2 : 0.8 < sin (2 * x₂) := by
    have := one_sub_sq_div_two_le_cos (x := 2 * x₂ - π / 2)
    rw [cos_sub_pi_div_two] at this
    have a1 : -0.52 ≤ 2 * x₂ - π / 2 := by norm_num at *; linarith
    have a2 : 2 * x₂ - π / 2 ≤ 0.52 := by norm_num at *; linarith
    nlinarith
  have Gnn : 0 ≤ cubeG h s :=
    div_nonneg (curvJ_third_nonneg hh h1 s0 (by norm_num at *; linarith)) (by positivity)
  -- the larger of the two partners bounds the height
  have hp : 0.314 ≤ (1 - h ^ 2) * (1 - sin s) := by
    have key (m : ℝ) (Tm : circT h m ≤ 0.686) (lo : (π / 2 + s) / 2 ≤ m) (hi : m ≤ 1.036) :
        0.314 ≤ (1 - h ^ 2) * (1 - sin s) := by
      have c : cos (2 * m) ≤ cos (π / 2 + s) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by norm_num at *; linarith) (by linarith)
      rw [add_comm, cos_add_pi_div_two, cos_two_mul] at c
      have Tm' : 1 - 2 * (1 - h ^ 2) * cos m ^ 2 ≤ 0.686 := Tm
      nlinarith
    rcases le_total x₂ x₃ with g | g
    · exact key x₃ T3 (by linarith) u3
    · exact key x₂ T2 (by linarith) u2
  have ss0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by norm_num at *; linarith)
  have p1 : (0.63 : ℝ) < 1 := by norm_num
  rcases le_or_gt s 0.3 with c | c
  · have g1 : cubeG h s ≤ 0.193 :=
      (cubeG_mono hh h1 s0 (c.trans f1) (at0 _)).trans
        ((curvJ_third_div_anti le_rfl hh h1 (by linarith) (at0 _)).trans test1)
    have hu : h ≤ 0.83 := by nlinarith
    have g2 : 0.280 ≤ cubeG h x₂ := by
      refine test2.trans ((curvJ_third_div_anti hh hu (by norm_num)
        (arctan_nonneg.2 (by norm_num)) (at0 _)).trans ?_)
      exact cubeG_mono hh h1 (arctan_nonneg.2 (by norm_num)) (by linarith) x2p
    refine ⟨by norm_num at *; linarith, by norm_num at *; linarith, Gnn, sin2, by linarith⟩
  · have g1 : cubeG h s ≤ 0.610 :=
      (cubeG_mono hh h1 s0 (s1.trans f3) (at0 _)).trans
        ((curvJ_third_div_anti le_rfl hh h1 (by linarith) (at0 _)).trans test3)
    have sl : 0.293 ≤ sin s := by
      have a := sin_gt_sub_cube (x := 0.3) (by norm_num)
      have b : sin 0.3 ≤ sin s :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by norm_num at *; linarith) c.le
      norm_num at a b ⊢; linarith
    have hu : h ≤ 0.75 := by nlinarith
    have g2 : 0.940 ≤ cubeG h x₂ := by
      refine test4.trans ((curvJ_third_div_anti hh hu (by norm_num)
        (arctan_nonneg.2 (by norm_num)) (at0 _)).trans ?_)
      exact cubeG_mono hh h1 (arctan_nonneg.2 (by norm_num)) (by linarith) x2p
    refine ⟨by norm_num at *; linarith, by norm_num at *; linarith, Gnn, sin2, by linarith⟩

/-! ### The edge term `min(K, λ(1+t)^{1/3}) b` -/

/-- `K - C(t)` with `C = [K - λ(1+t)^{1/3}]₊` -/
noncomputable def cubeEdge (K l t : ℝ) : ℝ := K - max (K - l * (1 + t) ^ (1/3 : ℝ)) 0

theorem cubeEdge_eq_min (K l t : ℝ) : cubeEdge K l t = min K (l * (1 + t) ^ (1/3 : ℝ)) := by
  unfold cubeEdge
  rcases le_total K (l * (1 + t) ^ (1/3 : ℝ)) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

theorem continuous_cubeEdge (K l : ℝ) : Continuous (cubeEdge K l) := by
  unfold cubeEdge
  have : Continuous fun t : ℝ => (1 + t) ^ (1/3 : ℝ) :=
    (continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by norm_num)
  fun_prop

theorem circB_pos {h x : ℝ} (h0 : 0 < h) (x0 : 0 < x) (x1 : x < π / 2) : 0 < circB h x :=
  arctan_pos.2 (div_pos (tan_pos_of_pos_of_lt_pi_div_two x0 x1) h0)

/-- positive angle: either branch -/
theorem cubeEdge_curv_pos {h x K l : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    CurvGe (edgeTerm (cubeEdge K l) (fun _ => 0) h) x (l * curvJ (1/3) h x) ∨
    CurvGe (edgeTerm (cubeEdge K l) (fun _ => 0) h) x (K * curvJ 0 h x) := by
  have ax : |x| < π / 2 := abs_lt.2 ⟨by linarith, x1⟩
  have near : ∀ᶠ y in 𝓝 x, 0 < circB h y := by
    filter_upwards [Ioo_mem_nhds x0 x1] with y hy
    exact circB_pos h0 hy.1 hy.2
  rcases le_total K (l * (1 + circT h x) ^ (1/3 : ℝ)) with g | g
  · right
    have := branchCurv (cubeEdge K l) (fun _ => 0) h x 0 K 0 0 0 h0 h1 ax
      (by simp only [edgeTerm, cubeEdge_eq_min, min_eq_left g]; ring) (by
        filter_upwards [near] with y hy
        simp only [edgeTerm, cubeEdge_eq_min]
        have := mul_le_mul_of_nonneg_right (min_le_left K (l * (1 + circT h y) ^ (1/3 : ℝ))) hy.le
        linarith)
    simpa using this
  · left
    have := branchCurv (cubeEdge K l) (fun _ => 0) h x l 0 (1/3) 0 0 h0 h1 ax
      (by simp only [edgeTerm, cubeEdge_eq_min, min_eq_right g]; ring) (by
        filter_upwards [near] with y hy
        simp only [edgeTerm, cubeEdge_eq_min]
        have := mul_le_mul_of_nonneg_right (min_le_right K (l * (1 + circT h y) ^ (1/3 : ℝ))) hy.le
        linarith)
    simpa using this

/-- any angle below the switch -/
theorem cubeEdge_curv_low {h x K l τ : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2)
    (l0 : 0 ≤ l) (sw : l * (1 + τ) ^ (1/3 : ℝ) ≤ K) (t : circT h x < τ) :
    CurvGe (edgeTerm (cubeEdge K l) (fun _ => 0) h) x (l * curvJ (1/3) h x) := by
  have eq (y : ℝ) (hy : circT h y < τ) :
      cubeEdge K l (circT h y) = l * (1 + circT h y) ^ (1/3 : ℝ) := by
    rw [cubeEdge_eq_min, min_eq_right]
    refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (by norm_num)) l0) sw
    · linarith [circT_gt h0 h1 y]
    · linarith
  have := branchCurv (cubeEdge K l) (fun _ => 0) h x l 0 (1/3) 0 0 h0 h1 hx
    (by simp only [edgeTerm, eq x t]; ring) (by
      have : ∀ᶠ y in 𝓝 x, circT h y < τ :=
        (isOpen_lt (continuous_circT h) continuous_const).mem_nhds t
      filter_upwards [this] with y hy
      simp only [edgeTerm, eq y hy]
      exact le_of_eq (by ring))
  simpa using this

theorem curvJ_zero_eq (h x : ℝ) :
    curvJ 0 h x = h * (1 - h ^ 2) * (sin (2 * x) / circS h x ^ 2) := by
  unfold curvJ; rw [rpow_zero]; ring

theorem circS_le_one {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) : circS h x ≤ 1 := by
  have : 0 < 1 - h ^ 2 := by nlinarith
  unfold circS; nlinarith [sin_sq_le_one x]

/-- Pair concavity for two edges of this kind. The third edge only needs its cap. -/
theorem pairCurv_cube {c₁ c₂ c₃ K₁ K₂ l₁ l₂ : ℝ} (hc1 : c₁ ≤ 0.686) (hc2 : c₂ ≤ 0.686)
    (hc3 : c₃ ≤ 0.686) (hK1 : 2 ≤ K₁) (hK2 : 2 ≤ K₂) (hl1 : 1.77 ≤ l₁) (hl1' : l₁ ≤ 2.251)
    (hl2 : 1.77 ≤ l₂) (hl2' : l₂ ≤ 2.251) (sw1 : l₁ * (1 + 0.34) ^ (1/3 : ℝ) ≤ K₁)
    (sw2 : l₂ * (1 + 0.34) ^ (1/3 : ℝ) ≤ K₂) (n1 : c₂ + c₃ - 1 ≤ 0.34) (n2 : c₃ + c₁ - 1 ≤ 0.34) :
    PairCurv 0.63 c₁ c₂ c₃ (cubeEdge K₁ l₁) (cubeEdge K₂ l₂) (fun _ => 0) (fun _ => 0) := by
  -- one nonpositive angle
  have main {c₂ c₃ K₁ K₂ l₁ l₂ : ℝ} (hc2 : c₂ ≤ 0.686) (hc3 : c₃ ≤ 0.686) (hK2 : 2 ≤ K₂)
      (hl1 : 1.77 ≤ l₁) (hl1' : l₁ ≤ 2.251) (hl2 : 1.77 ≤ l₂)
      (sw1 : l₁ * (1 + 0.34) ^ (1/3 : ℝ) ≤ K₁) (n1 : c₂ + c₃ - 1 ≤ 0.34) {h x₁ x₂ x₃ : ℝ}
      (hh : 0.63 ≤ h) (h1 : h < 1) (H : IsComp x₁ x₂ x₃) (T2 : circT h x₂ < c₂)
      (T3 : circT h x₃ ≤ c₃) (n : x₁ ≤ 0) :
      ∃ κ₁ κ₂, CurvGe (edgeTerm (cubeEdge K₁ l₁) (fun _ => 0) h) x₁ κ₁ ∧
        CurvGe (edgeTerm (cubeEdge K₂ l₂) (fun _ => 0) h) x₂ κ₂ ∧ 0 < κ₁ + κ₂ := by
    have h0 : 0 < h := by linarith
    have p0 : 0 < 1 - h ^ 2 := by nlinarith
    obtain ⟨a1, a2, a3, a4, a5⟩ := neg_pair hh h1 H n (by linarith) (by linarith)
    have t1 : circT h x₁ < 0.34 := by
      have i := circT_id (h := h) H
      have : sin x₁ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le n
        (by linarith [(abs_lt.1 H.1).1, pi_pos])
      have : 4 * (1 - h ^ 2) * sin x₁ * cos x₂ * cos x₃ ≤ 0 := by
        have q := mul_pos (mul_pos (mul_pos four_pos p0) (cos_pos_of_abs H.2.1))
          (cos_pos_of_abs H.2.2.1)
        nlinarith
      linarith
    have C1 := cubeEdge_curv_low (K := K₁) h0 h1 H.1 (by linarith) sw1 t1
    have J1 : curvJ (1/3) h x₁ = -(h * (1 - h ^ 2) * cubeG h (-x₁)) := by
      rw [← curvJ_eq_cubeG h0 h1, curvJ_neg, neg_neg]
    have hp0 : 0 < h * (1 - h ^ 2) := by positivity
    have L : l₁ * cubeG h (-x₁) ≤ 2.251 * cubeG h (-x₁) := mul_le_mul_of_nonneg_right hl1' a3
    rcases cubeEdge_curv_pos (K := K₂) (l := l₂) h0 h1 a5 (abs_lt.1 H.2.1).2 with C2 | C2
    · refine ⟨_, _, C1, C2, ?_⟩
      have G0 : 0 ≤ cubeG h x₂ := by nlinarith
      have L2 : 1.77 * cubeG h x₂ ≤ l₂ * cubeG h x₂ := mul_le_mul_of_nonneg_right hl2 G0
      rw [J1, curvJ_eq_cubeG h0 h1]
      have : 0 < h * (1 - h ^ 2) * (l₂ * cubeG h x₂ - l₁ * cubeG h (-x₁)) :=
        mul_pos hp0 (by linarith)
      linarith
    · refine ⟨_, _, C1, C2, ?_⟩
      have S0 := circS_pos h0 h1 x₂
      have S1 := circS_le_one h0 h1 x₂
      have q : 0.8 ≤ sin (2 * x₂) / circS h x₂ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have q2 : 1.6 ≤ K₂ * (sin (2 * x₂) / circS h x₂ ^ 2) := by nlinarith
      rw [J1, curvJ_zero_eq]
      have : 0 < h * (1 - h ^ 2) * (K₂ * (sin (2 * x₂) / circS h x₂ ^ 2) -
        l₁ * cubeG h (-x₁)) := mul_pos hp0 (by linarith)
      linarith
  intro h x₁ x₂ x₃ hh h1 H T1 T2 T3
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  rcases le_or_gt x₁ 0 with n | p
  · exact main hc2 hc3 hK2 hl1 hl1' hl2 sw1 n1 hh h1 H T2 T3 n
  rcases le_or_gt x₂ 0 with n | p'
  · obtain ⟨a, b, A, B, C⟩ := main hc1 hc3 hK1 hl2 hl2' hl1 sw2 (by linarith) hh h1
      (x₁ := x₂) (x₂ := x₁) (x₃ := x₃)
      ⟨H.2.1, H.1, H.2.2.1, by linarith [H.2.2.2]⟩ T1 T3 n
    exact ⟨b, a, B, A, by linarith⟩
  · have pos {K l x : ℝ} (hK : 2 ≤ K) (hl : 1.77 ≤ l) (x0 : 0 < x) (x1 : x < π / 2) :
        ∃ κ, CurvGe (edgeTerm (cubeEdge K l) (fun _ => 0) h) x κ ∧ 0 < κ := by
      rcases cubeEdge_curv_pos (K := K) (l := l) h0 h1 x0 x1 with C | C
      · refine ⟨_, C, mul_pos (by linarith) ?_⟩
        have := curvJ_third_strictMono hh h1 ⟨le_rfl, by linarith⟩ ⟨x0.le, x1⟩ x0
        rwa [curvJ_zero] at this
      · refine ⟨_, C, mul_pos (by linarith) ?_⟩
        rw [curvJ_zero_eq]
        have := circS_pos h0 h1 x
        have : 0 < sin (2 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        positivity
    obtain ⟨a, A, a0⟩ := pos hK1 hl1 p (abs_lt.1 H.1).2
    obtain ⟨b, B, b0⟩ := pos hK2 hl2 p' (abs_lt.1 H.2.1).2
    exact ⟨a, b, A, B, by linarith⟩

end KeplerHand
