module

public import KeplerHand.ThreeRows.Cols
public import KeplerHand.Contracts.ThreeRows

/-! Chapter 10, Sections 2 and 3: the inequalities at one fixed position. -/

@[expose] public section

namespace KeplerHand.ThreeRows

/-- The affine function `L(p,q)` of `q`, multiplied by `Q - 1 = 1.714 - p`. -/
def LL (p q : ℝ) : ℝ :=
  (2.714 - p - q) * ((2.35 - 1.35 * p) * (p - 1)) + (q - 1) * ((2.25 - 1.19 * p) * (2 * p - 2.714))

theorem err_le {x e : ℝ} (he : |e| ≤ 0.0005) : -(|x| * 0.0005) ≤ x * e := by
  have h1 : |x * e| ≤ |x| * 0.0005 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg x)
  linarith [neg_abs_le (x * e)]

/-- Replacing the exact entries by the table costs at most `.003`. -/
theorem row_exact {K a l L d e e' f B m v b t u r h v' b' t' u' r' h' : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hB0 : 0 ≤ B) (hB : B ≤ 1) (he : |e'| ≤ |e|)
    (hs : K + a + |l| + |L| + |d| + |e| + |f| ≤ 6)
    (hr : Row K a l L d e' f B m v b t u r h)
    (hv : |v' - v| ≤ 0.0005) (hb : |b' - b| ≤ 0.0005) (ht : |t' - t| ≤ 0.0005)
    (hu : |u' - u| ≤ 0.0005) (hrr : |r' - r| ≤ 0.0005) (hh : |h' - h| ≤ 0.0005) :
    m - 0.003 ≤ K * b' + a * t' + v' * L + B * ((0.5 + v') * (d + e') + f * h') ∧
    m - 0.003 ≤ K * u' + a * r' - (1.214 - v') * l + v' * L
      + B * ((0.5 + v') * (d + e') + f * h') := by
  have k1 := err_le (x := K) hb
  have k2 := err_le (x := a) ht
  have k3 := err_le (x := K) hu
  have k4 := err_le (x := a) hrr
  have k5 := err_le (x := L) hv
  have k6 := err_le (x := l) hv
  have k7 := err_le (x := d) hv
  have k8 := err_le (x := e') hv
  have k9 := err_le (x := f) hh
  rw [abs_of_nonneg hK] at k1 k3
  rw [abs_of_nonneg ha] at k2 k4
  have k10 : -((|d| + |e| + |f|) * 0.0005) ≤
      B * (d * (v' - v) + e' * (v' - v) + f * (h' - h)) := by
    have h0 : -((|d| + |e| + |f|) * 0.0005) ≤ d * (v' - v) + e' * (v' - v) + f * (h' - h) := by
      linarith
    have h1 : 0 ≤ (|d| + |e| + |f|) * 0.0005 := by positivity
    nlinarith
  obtain ⟨r1, r2⟩ := hr
  have := abs_nonneg l
  constructor <;> nlinarith

theorem bern_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ om0 z ∧ 0 ≤ om1 z ∧ 0 ≤ om2 z ∧ 0 ≤ om3 z ∧ 0 ≤ om4 z ∧ 0 ≤ om5 z := by
  have h2 : 0 ≤ 1 - z := by linarith
  unfold om0 om1 om2 om3 om4 om5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- The two endpoint values `T` of Section 3 at `p`, with `e'` the active kink coefficient. -/
noncomputable def TT (K a l L d e' f B p q X Y : ℝ) : ℝ :=
  K * X + a * Y - l * (q - 1) + L * (p - 1 / 2) + B * (p * (d + e' + 2 * f * max (p - 16/27) 0))

theorem right_part {K a l L d e f B m p : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (hs : K + a + |l| + |L| + |d| + |e| + |f| ≤ 6) (hr : Rows K a l L d e f B m)
    (hp : 16 / 27 ≤ p) (hp' : p ≤ 1.207) :
    m - 0.003 ≤ TT K a l L d e f B p 1 (p * (1 - p) / (2 * (2 - p)))
      ((p-16/27)*(2*p-(p-16/27)/2)*((2.35-1.35*p)*(p-1))) ∧
    m - 0.003 ≤ TT K a l L d e f B p (2.714 - p) (p * (2.714 - 2 * p) / (2 * (2 - p)))
      ((p-16/27)*(2*p-(p-16/27)/2)*((2.25-1.19*p)*(2*p-2.714))) := by
  obtain ⟨z, hz⟩ : ∃ z, p = 16/27 + z*(1.207-16/27) :=
    ⟨(p - 16/27) / (1.207 - 16/27), by field_simp; ring⟩
  have z0 : 0 ≤ z := by by_contra h; push Not at h; nlinarith
  have z1 : z ≤ 1 := by by_contra h; push Not at h; nlinarith
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := bern_nonneg z0 z1
  have c1 := col_one z p hz
  have cv := col_v z p hz
  have cb := col_b z p hz
  have ct := col_t z p hz
  have cu := col_u z p hz
  have cr := col_r z p hz
  have cH := col_H z p hz
  have h2 : 0 < 2 - p := by linarith
  obtain ⟨-, -, r1, r2, r3, r4, r5, r6⟩ := hr
  have q1 := row_exact (v' := (5/54)) (b' := (44/513)) (t' := (0/1)) (u' := (20639/64125)) (r' := (0/1)) (h' := (0/1)) hK ha hB0 hB le_rfl hs r1 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q2 := row_exact (v' := (709273/3121398)) (b' := (37955/445914)) (t' := (-1719682096/17066243565)) (u' := (82289351/222957000)) (r' := (-108533208085516/287992860159375)) (h' := (20172224/126416619)) hK ha hB0 hB le_rfl hs r2 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q3 := row_exact (v' := (1010147693/2822796000)) (b' := (384341693/5645592000)) (t' := (-5268731744071/41156365680000)) (u' := (1111623521/2822796000)) (r' := (-5320727759774139349/8334164050200000000)) (h' := (23199368131/57161619000)) hK ha hB0 hB le_rfl hs r3 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q4 := row_exact (v' := (3657872237/7572582000)) (b' := (436745237/15145164000)) (t' := (-9137871681049921/220816491120000000)) (u' := (2938393463/7572582000)) (r' := (-119944637703715952507/184013742600000000000)) (h' := (655879010987/904689000000)) hK ha hB0 hB le_rfl hs r4 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q5 := row_exact (v' := (74261231/123644000)) (b' := (-10272769/247288000)) (t' := (296684241876433/3520956093750000)) (u' := (41976323/123644000)) (r' := (-4602420175844181412267/9013647600000000000000)) (h' := (101598550817/92733000000)) hK ha hB0 hB le_rfl hs r5 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q6 := row_exact (v' := (707/1000)) (b' := (-249849/1586000)) (t' := (625544870738639/3240000000000000)) (u' := (3621/15860)) (r' := (-153562373843021/486000000000000)) (h' := (20022923/13500000)) hK ha hB0 hB le_rfl hs r6 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have hy : max (p - 16/27) 0 = p - 16/27 := max_eq_left (by linarith)
  unfold TT
  rw [hy]
  constructor
  · have s0 := mul_nonneg o0 (sub_nonneg.2 q1.1)
    have s1 := mul_nonneg o1 (sub_nonneg.2 q2.1)
    have s2 := mul_nonneg o2 (sub_nonneg.2 q3.1)
    have s3 := mul_nonneg o3 (sub_nonneg.2 q4.1)
    have s4 := mul_nonneg o4 (sub_nonneg.2 q5.1)
    have s5 := mul_nonneg o5 (sub_nonneg.2 q6.1)
    have e1 : (2 - p) * (p * (1 - p) / (2 * (2 - p))) = p * (1 - p) / 2 := by field_simp
    rw [cb] at e1
    generalize p * (1 - p) / (2 * (2 - p)) = X at e1 ⊢
    refine le_of_mul_le_mul_left ?_ h2
    refine le_of_sub_nonneg ?_
    refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg s0 s1) s2) s3) s4) s5) ?_
    linear_combination (-(m - 0.003) + B * (1/2) * (d + e)) * (-c1) - K * e1 - a * ct - (L + B * (d + e)) * cv - B * f * cH
  · have s0 := mul_nonneg o0 (sub_nonneg.2 q1.2)
    have s1 := mul_nonneg o1 (sub_nonneg.2 q2.2)
    have s2 := mul_nonneg o2 (sub_nonneg.2 q3.2)
    have s3 := mul_nonneg o3 (sub_nonneg.2 q4.2)
    have s4 := mul_nonneg o4 (sub_nonneg.2 q5.2)
    have s5 := mul_nonneg o5 (sub_nonneg.2 q6.2)
    have e1 : (2 - p) * (p * (2.714 - 2 * p) / (2 * (2 - p))) = p * (2.714 - 2 * p) / 2 := by field_simp
    rw [cu] at e1
    generalize p * (2.714 - 2 * p) / (2 * (2 - p)) = X at e1 ⊢
    refine le_of_mul_le_mul_left ?_ h2
    refine le_of_sub_nonneg ?_
    refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg s0 s1) s2) s3) s4) s5) ?_
    linear_combination (-(m - 0.003) + B * (1/2) * (d + e) - 1.214 * l) * (-c1) - K * e1 - a * cr - (L + l + B * (d + e)) * cv - B * f * cH

/-- `p ≤ c`: only the two ends count. -/
theorem left_part {K a l L d e f B m p : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (hs : K + a + |l| + |L| + |d| + |e| + |f| ≤ 6) (hr : Rows K a l L d e f B m)
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 16 / 27) :
    m - 0.003 ≤ TT K a l L d 0 f B p 1 (p * (1 - p) / (2 * (2 - p))) 0 ∧
    m - 0.003 ≤ TT K a l L d 0 f B p (2.714 - p) (p * (2.714 - 2 * p) / (2 * (2 - p))) 0 := by
  obtain ⟨r0, r1, -⟩ := hr
  have q0 := row_exact (v' := 0) (b' := 1/12) (t' := 0) (u' := 0.5 * 1.714 / 3) (r' := 0) (h' := 0) hK ha hB0 hB (by simp) hs r0 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  have q1 := row_exact (v' := (5/54)) (b' := (44/513)) (t' := 0) (u' := (20639/64125)) (r' := 0) (h' := 0) hK ha hB0 hB (by simp) hs r1 (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  obtain ⟨z, hz⟩ : ∃ z, p = 1/2 + z*(5/54) := ⟨(p - 1/2) / (5/54), by field_simp; ring⟩
  have z0 : 0 ≤ z := by linarith
  have z1 : 0 ≤ 1 - z := by linarith
  have h2 : 0 < 2 - p := by linarith
  have hy : max (p - 16/27) 0 = 0 := max_eq_right (by linarith)
  have x1 : (1 - z) * (1/12) + z * (44/513) ≤ p * (1 - p) / (2 * (2 - p)) := by
    rw [le_div_iff₀ (by linarith), hz]; nlinarith [mul_nonneg z0 z1, mul_nonneg z0 (mul_nonneg z0 z1)]
  have x2 : (1 - z) * (0.5 * 1.714 / 3) + z * (20639/64125) ≤ p * (2.714 - 2 * p) / (2 * (2 - p)) := by
    rw [le_div_iff₀ (by linarith), hz]; nlinarith [mul_nonneg z0 z1, mul_nonneg z0 (mul_nonneg z0 z1)]
  have y1 := mul_le_mul_of_nonneg_left x1 hK
  have y2 := mul_le_mul_of_nonneg_left x2 hK
  unfold TT
  rw [hy]
  constructor
  · have s0 := mul_nonneg z1 (sub_nonneg.2 q0.1)
    have s1 := mul_nonneg z0 (sub_nonneg.2 q1.1)
    generalize p * (1 - p) / (2 * (2 - p)) = X at *
    subst hz
    linarith
  · have s0 := mul_nonneg z1 (sub_nonneg.2 q0.2)
    have s1 := mul_nonneg z0 (sub_nonneg.2 q1.2)
    generalize p * (2.714 - 2 * p) / (2 * (2 - p)) = X at *
    subst hz
    linarith

/-- The lower bound for `T` at the actual `q`, for any value `Y` between. -/
theorem corner_bound {K a l L d e f B m p q : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (hs : K + a + |l| + |L| + |d| + |e| + |f| ≤ 6) (hr : Rows K a l L d e f B m)
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 1.207) (hq : 1 ≤ q) (hq' : q ≤ 2.714 - p) :
    m - 0.003 ≤ TT K a l L d (if 16/27 < p then e else 0) f B p q (p * (q - p) / (2 * (2 - p)))
      (max (p-16/27) 0 * (2*p - max (p-16/27) 0/2) * (LL p q / (1.714 - p))) := by
  have hQ : 0 < 1.714 - p := by linarith
  have h2 : 0 < 2 - p := by linarith
  have key : ∀ e' : ℝ, 
      (m - 0.003 ≤ TT K a l L d e' f B p 1 (p * (1 - p) / (2 * (2 - p)))
        (max (p-16/27) 0 * (2*p - max (p-16/27) 0/2) * ((2.35-1.35*p)*(p-1))) ∧
      m - 0.003 ≤ TT K a l L d e' f B p (2.714 - p) (p * (2.714 - 2 * p) / (2 * (2 - p)))
        (max (p-16/27) 0 * (2*p - max (p-16/27) 0/2) * ((2.25-1.19*p)*(2*p-2.714)))) →
      m - 0.003 ≤ TT K a l L d e' f B p q (p * (q - p) / (2 * (2 - p)))
      (max (p-16/27) 0 * (2*p - max (p-16/27) 0/2) * (LL p q / (1.714 - p))) := by
    rintro e' ⟨h1, h3⟩
    have s0 := mul_nonneg (sub_nonneg.2 hq') (sub_nonneg.2 h1)
    have s1 := mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 h3)
    refine le_of_mul_le_mul_left ?_ hQ
    refine le_of_sub_nonneg (le_of_le_of_eq (add_nonneg s0 s1) ?_)
    unfold TT LL
    generalize max (p-16/27) 0 = y
    field_simp
    ring
  split_ifs with h
  · refine key e ?_
    rw [max_eq_left (by linarith : (0:ℝ) ≤ p - 16/27)]
    exact right_part hK ha hB0 hB hs hr h.le hp'
  · push Not at h
    refine key 0 ?_
    have := left_part hK ha hB0 hB hs hr hp h
    rw [max_eq_right (by linarith : p - 16/27 ≤ 0)]
    simpa using this

end KeplerHand.ThreeRows
