module

public import KeplerHand.Trig.Ratio

/-! "Arbitrary accuracy by halving" (`angle-ratio.tex`), `δ = α - A_*`, `X = 1 - cos(δ/m)`,
`h_± = (X ± 2√2 sin(δ/m))/4`, `Rrat = R`. The enclosure `m R(h₊) ≤ δ/√2 ≤ -m R(h₋)` itself is
`KeplerHand.angleHalving` (`Trig/Ratio.lean`). In the order of the paper:

* "Both `A_* ± δ/m` belong to `[0,π]`": `shift_mem`.
* the displayed width, as an equality: `width_eq`; both printed inequalities: `width_le`, `width_le'`;
  the chain in one statement: `width_chain`.
* "`1089X²-1408X+576 > 0`": `den_pos`; "`6534X²-6567X+1672 > 0` by the discriminant": `disc_pos`,
  with the reduction `first_ineq_iff`.
* the start from `z = cot α`: `start_cot`.
* the halving map `(C,S) ↦ (C', S/(2C'))`, `C' = √((1+C)/2)`: `halve_cos_sin`; repeated: `halve_iterate`.
* "With `m = 2^8` the width for `δ` is below `5.1·10⁻⁷` since `|δ| < 2`": `abs_delta_lt_two`,
  `width_256`. The displayed interval encloses `δ/√2`, so the width for `δ` is `√2` times the
  displayed one; `delta_enclosure` is the enclosure of `δ` with that width. -/

@[expose] public section

open Real
namespace KeplerHand.TrigHalving

theorem den_pos (X : ℝ) : 0 < 1089 * X ^ 2 - 1408 * X + 576 := by
  nlinarith [sq_nonneg (1089 * X - 704)]

theorem disc_pos (X : ℝ) : 0 < 6534 * X ^ 2 - 6567 * X + 1672 := by
  nlinarith [sq_nonneg (13068 * X - 6567)]

/-- The first printed inequality (without the factor `mX²`) is the quadratic inequality. -/
theorem first_ineq_iff (X : ℝ) :
    (1784 - 1881 * X) / (4 * (1089 * X ^ 2 - 1408 * X + 576)) ≤ 3 / 2 ↔
      0 ≤ 6534 * X ^ 2 - 6567 * X + 1672 := by
  have := den_pos X
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- "Both `A_* ± δ/m` belong to `[0,π]`." -/
theorem shift_mem {α m : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) (hm : 2 ≤ m) :
    Astar + (α - Astar) / m ∈ Set.Icc 0 π ∧ Astar - (α - Astar) / m ∈ Set.Icc 0 π := by
  have hm0 : 0 < m := by linarith
  have a1 := trig_Astar_lt
  have a2 := trig_Astar_gt
  have hπ := Real.pi_pos
  have lo : -(Astar / 2) ≤ (α - Astar) / m := by rw [le_div_iff₀ hm0]; nlinarith
  have hi : (α - Astar) / m ≤ (π - Astar) / 2 := by rw [div_le_iff₀ hm0]; nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem Rrat_eq' (h : ℝ) :
    Rrat h = h - 3 / 2 * (h ^ 2 / (6 + 11 * h)) := by
  unfold Rrat
  rw [show 4 * (1 + 11 * h / 6) = 2 / 3 * (6 + 11 * h) by ring]
  field_simp

/-- The displayed width. It holds for every real `e = δ/m` and every `m`. -/
theorem width_eq (m e : ℝ) :
    -(m * Rrat (((1 - cos e) - 2 * √2 * sin e) / 4))
        - m * Rrat (((1 - cos e) + 2 * √2 * sin e) / 4)
      = m * (1 - cos e) ^ 2 * (1784 - 1881 * (1 - cos e))
        / (4 * (1089 * (1 - cos e) ^ 2 - 1408 * (1 - cos e) + 576)) := by
  have hp : (√2 * sin e) ^ 2 = 2 * ((1 - cos e) * (2 - (1 - cos e))) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sin_sq]; ring
  have hw1 : 0 < 6 + 11 * (((1 - cos e) - 2 * √2 * sin e) / 4) := by
    have := trig_hval_mem (Astar - e)
    rw [Real.cos_sub, trig_cos_Astar, trig_sin_Astar] at this
    linarith
  have hw2 : 0 < 6 + 11 * (((1 - cos e) + 2 * √2 * sin e) / 4) := by
    have := trig_hval_mem (Astar + e)
    rw [Real.cos_add, trig_cos_Astar, trig_sin_Astar] at this
    linarith
  rw [mul_assoc 2 √2] at hw1 hw2 ⊢
  generalize 1 - cos e = X at *
  generalize √2 * sin e = p at *
  have hQ := den_pos X
  have hN : ((X - 2 * p) / 4) ^ 2 * (6 + 11 * ((X + 2 * p) / 4))
      + (6 + 11 * ((X - 2 * p) / 4)) * ((X + 2 * p) / 4) ^ 2
      = ((X ^ 2 + 4 * (2 * (X * (2 - X)))) * (24 + 11 * X) - 88 * X * (2 * (X * (2 - X)))) / 32 := by
    rw [← hp]; ring
  have hD : (6 + 11 * ((X - 2 * p) / 4)) * (6 + 11 * ((X + 2 * p) / 4))
      = (1089 * X ^ 2 - 1408 * X + 576) / 16 := by
    linear_combination (-121 / 4) * hp
  have key : ((X - 2 * p) / 4) ^ 2 / (6 + 11 * ((X - 2 * p) / 4))
      + ((X + 2 * p) / 4) ^ 2 / (6 + 11 * ((X + 2 * p) / 4))
      = (((X ^ 2 + 4 * (2 * (X * (2 - X)))) * (24 + 11 * X) - 88 * X * (2 * (X * (2 - X)))) / 32)
        / ((1089 * X ^ 2 - 1408 * X + 576) / 16) := by
    rw [div_add_div _ _ hw1.ne' hw2.ne', hN, hD]
  rw [Rrat_eq', Rrat_eq']
  have e1 : ∀ a b : ℝ, -(m * ((X - 2 * p) / 4 - 3 / 2 * a)) - m * ((X + 2 * p) / 4 - 3 / 2 * b)
      = m * (3 / 2 * (a + b) - X / 2) := by intro a b; ring
  rw [e1, key]
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = 1089 * X ^ 2 - 1408 * X + 576 := ⟨_, rfl⟩
  rw [← hQ'] at hQ ⊢
  have := hQ.ne'
  field_simp
  rw [hQ']
  ring

theorem width_le {m : ℝ} (hm : 0 ≤ m) (X : ℝ) :
    m * X ^ 2 * (1784 - 1881 * X) / (4 * (1089 * X ^ 2 - 1408 * X + 576)) ≤ 3 / 2 * m * X ^ 2 := by
  have := mul_le_mul_of_nonneg_left ((first_ineq_iff X).2 (disc_pos X).le)
    (mul_nonneg hm (sq_nonneg X))
  calc _ = m * X ^ 2 * ((1784 - 1881 * X) / (4 * (1089 * X ^ 2 - 1408 * X + 576))) := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem width_le' {m : ℝ} (hm : 0 < m) (δ : ℝ) :
    3 / 2 * m * (1 - cos (δ / m)) ^ 2 ≤ 3 * δ ^ 4 / (8 * m ^ 3) := by
  have h1 : 1 - cos (δ / m) ≤ (δ / m) ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ / m)]
  have h0 : 0 ≤ 1 - cos (δ / m) := by linarith [Real.cos_le_one (δ / m)]
  calc _ ≤ 3 / 2 * m * ((δ / m) ^ 2 / 2) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

/-- The whole display. The upper end minus the lower end of the interval of `angleHalving`. No range
of `α` is needed for the width; the range is used in `angleHalving` for the enclosure. -/
theorem width_chain {m : ℝ} (hm : 0 < m) (α : ℝ) :
    let e := (α - Astar) / m
    let X := 1 - cos e;
    -(m * Rrat ((X - 2 * √2 * sin e) / 4)) - m * Rrat ((X + 2 * √2 * sin e) / 4)
        = m * X ^ 2 * (1784 - 1881 * X) / (4 * (1089 * X ^ 2 - 1408 * X + 576)) ∧
      m * X ^ 2 * (1784 - 1881 * X) / (4 * (1089 * X ^ 2 - 1408 * X + 576)) ≤ 3 / 2 * m * X ^ 2 ∧
      3 / 2 * m * X ^ 2 ≤ 3 * (α - Astar) ^ 4 / (8 * m ^ 3) :=
  ⟨width_eq m _, width_le hm.le _, width_le' hm _⟩

/-- The start from `z = cot α`. -/
theorem start_cot {α z : ℝ} (h0 : 0 < α) (h1 : α < π) (hz : z = cos α / sin α) :
    cos (α - Astar) = (z + 2 * √2) / (3 * √(1 + z ^ 2)) ∧
      sin (α - Astar) = (1 - 2 * √2 * z) / (3 * √(1 + z ^ 2)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hr : √(1 + z ^ 2) = 1 / sin α := by
    rw [show 1 + z ^ 2 = (1 / sin α) ^ 2 by
      rw [hz]; field_simp; linarith [Real.sin_sq_add_cos_sq α]]
    exact Real.sqrt_sq (by positivity)
  rw [(angleShift α).1, (angleShift α).2, hr, hz]
  constructor <;> field_simp

/-- One step of the paper's recursion. -/
noncomputable def halve (q : ℝ × ℝ) : ℝ × ℝ := (√((1 + q.1) / 2), q.2 / (2 * √((1 + q.1) / 2)))

theorem halve_cos_sin {t : ℝ} (ht : |t| < π) :
    halve (cos t, sin t) = (cos (t / 2), sin (t / 2)) := by
  rw [abs_lt] at ht
  have hc : 0 < cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : √((1 + cos t) / 2) = cos (t / 2) := (Real.cos_half ht.1.le ht.2.le).symm
  have h2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← Real.sin_two_mul]; ring_nf
  unfold halve
  simp only [h1, h2, Prod.mk.injEq, true_and]
  field_simp

theorem halve_iterate {t : ℝ} (ht : |t| < π) (n : ℕ) :
    halve^[n] (cos t, sin t) = (cos (t / 2 ^ n), sin (t / 2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : |t / 2 ^ n| < π := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      exact lt_of_le_of_lt (div_le_self (abs_nonneg t) (one_le_pow₀ (by norm_num))) ht
    rw [Function.iterate_succ_apply', ih, halve_cos_sin h, pow_succ, div_div]

theorem abs_delta_lt_two {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) : |α - Astar| < 2 := by
  have a1 := trig_Astar_lt
  have a2 := trig_Astar_gt
  have hπ := Real.pi_lt_d2
  have hπ' := Real.pi_gt_d2
  -- `cos (π - 2) > 1/3`, hence `A_* > π - 2`
  have h3 : π - 2 < Astar := by
    have hc : 1 / 3 < cos (π - 2) := by
      have := Real.one_sub_sq_div_two_le_cos (x := π - 2)
      norm_num at hπ hπ'
      nlinarith
    have h : arccos (cos (π - 2)) = π - 2 := Real.arccos_cos (by linarith) (by linarith)
    unfold Astar
    rw [← h]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
      ⟨by linarith, Real.cos_le_one _⟩ hc
  rw [abs_lt]
  norm_num at hπ
  constructor <;> linarith

/-- Enclosure of `δ` itself: multiply `angleHalving` by `√2`. The width carries the factor `√2`. -/
theorem delta_enclosure {α m : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) (hm : 2 ≤ m) :
    let e := (α - Astar) / m
    let X := 1 - cos e
    let lo := √2 * (m * Rrat ((X + 2 * √2 * sin e) / 4))
    let hi := √2 * -(m * Rrat ((X - 2 * √2 * sin e) / 4))
    lo ≤ α - Astar ∧ α - Astar ≤ hi ∧ hi - lo ≤ √2 * (3 * (α - Astar) ^ 4 / (8 * m ^ 3)) := by
  intro e X lo hi
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * ((α - Astar) / √2) = α - Astar := by field_simp
  have H := angleHalving α m h0 h1 hm
  have W := width_chain (by linarith : 0 < m) α
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs]; exact mul_le_mul_of_nonneg_left H.1 h2.le
  · rw [← hs]; exact mul_le_mul_of_nonneg_left H.2 h2.le
  · have := mul_le_mul_of_nonneg_left (W.1.le.trans (W.2.1.trans W.2.2)) h2.le
    calc hi - lo = _ := by simp only [hi, lo]; ring
      _ ≤ _ := this

/-- `m = 2^8`: the width for `δ` is below `5.1·10⁻⁷`. -/
theorem width_256 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) :
    let e := (α - Astar) / 2 ^ 8
    let X := 1 - cos e
    let lo := √2 * (2 ^ 8 * Rrat ((X + 2 * √2 * sin e) / 4))
    let hi := √2 * -(2 ^ 8 * Rrat ((X - 2 * √2 * sin e) / 4))
    lo ≤ α - Astar ∧ α - Astar ≤ hi ∧ hi - lo < 5.1e-7 := by
  intro e X lo hi
  have H := delta_enclosure h0 h1 (m := 2 ^ 8) (by norm_num)
  refine ⟨H.1, H.2.1, lt_of_le_of_lt H.2.2 ?_⟩
  have hd : (α - Astar) ^ 4 ≤ 2 ^ 4 := by
    rw [← (by decide : Even 4).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_lt_two h0 h1).le 4
  have h2 : √2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  calc √2 * (3 * (α - Astar) ^ 4 / (8 * (2 ^ 8) ^ 3))
      ≤ 1.4143 * (3 * 2 ^ 4 / (8 * (2 ^ 8) ^ 3)) := by gcongr
    _ < 5.1e-7 := by norm_num

end KeplerHand.TrigHalving
