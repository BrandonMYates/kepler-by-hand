module

public import KeplerHand.Ch20.Edge4

/-! Chapter 20, subsection "Combining the estimates", and the lemma of the chapter. -/

@[expose] public section

namespace KeplerHand.Ch20
open KeplerHand.Long Set Finset

/-! ### The scalar products with the rows of the table -/

/-- `∑ W_i (U, V, Z)_i` as a polynomial in `f` -/
theorem row_sum (T : Tab) (hT : T.ok = true) (W : Fin 3 → ℝ) (f : ℝ) :
    ∑ i, W i * ev (T.P i) f = ∑ j ∈ range (T.n + 1),
      bas T.n j f * (W 0 * T.Uj j + W 1 * T.Vj j + W 2 * T.Zj j) := by
  simp only [Tab.ok, Bool.and_eq_true] at hT
  rw [Fin.sum_univ_three]
  change W 0 * ev T.U f + W 1 * ev T.V f + W 2 * ev T.Z f = _
  rw [ev_bern hT.1.1, ev_bern hT.1.2, ev_bern hT.2, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold Tab.Uj Tab.Vj Tab.Zj; ring

/-- A row from the table has nonnegative scalar product with `W` when `W₁ ≤ .8 (W₂+W₃)`. -/
theorem row_good {T : Tab} {j₀ j : ℕ} (h : T.good j₀) (hj : j < T.n + 1) (hj₀ : j₀ ≤ j)
    {W : Fin 3 → ℝ} (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) :
    0 ≤ W 0 * T.Uj j + W 1 * T.Vj j + W 2 * T.Zj j := by
  obtain ⟨g1, g2⟩ := h j hj hj₀
  have hV : (T.m j : ℝ) ≤ T.Vj j := by exact_mod_cast min_le_left _ _
  have hZ : (T.m j : ℝ) ≤ T.Zj j := by exact_mod_cast min_le_right _ _
  have g1' : (0 : ℝ) < T.m j := by exact_mod_cast g1
  have g2' : (0 : ℝ) < T.m j + 4 / 5 * T.Uj j := by
    have : (0 : ℝ) < ((T.m' j : ℚ) : ℝ) := by exact_mod_cast g2
    unfold Tab.m' at this; push_cast at this; exact this
  have a1 := mul_le_mul_of_nonneg_left hV (hW 1)
  have a2 := mul_le_mul_of_nonneg_left hZ (hW 2)
  have hs : 0 ≤ W 1 + W 2 := add_nonneg (hW 1) (hW 2)
  rcases le_or_gt 0 (T.Uj j : ℝ) with hU | hU
  · have := mul_nonneg (hW 0) hU
    have := mul_nonneg hs g1'.le
    linarith
  · have := mul_le_mul_of_nonpos_right h1 hU.le
    have := mul_nonneg hs g2'.le
    linarith

/-- All rows good: the angular sum has nonpositive fourth derivative. -/
theorem sum_nonneg_of_good {T : Tab} (hT : T.ok = true) (h : T.good 0) {W : Fin 3 → ℝ}
    (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ i, W i * ev (T.P i) f := by
  rw [row_sum T hT]
  exact sum_nonneg fun j hj => mul_nonneg (bas_nonneg _ _ hf.1 hf.2)
    (row_good h (mem_range.1 hj) (Nat.zero_le _) hW h1)

/-- With the two omitted rows: the possible loss is `A₁/2` times those rows. -/
theorem sum_ge_of_omitted {T : Tab} (hT : T.ok = true) (h : T.good 2) {B2 : ℚ}
    (ho : T.omitted B2) (hn : 1 ≤ T.n) {W : Fin 3 → ℝ} {A₁ B0 : ℝ} (hB0 : 0 ≤ B0)
    (hB2 : (B2 : ℝ) = B0 ^ 2) (hA : 0 ≤ A₁)
    (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) (h2 : W 2 ≤ 0.95 * W 0 + W 1 + A₁ / 2)
    {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    -(A₁ / 2 * B0 * (0.5 * bas T.n 0 f + 0.271 * bas T.n 1 f)) ≤ ∑ i, W i * ev (T.P i) f := by
  have om : ∀ j < 2, ∀ q : ℝ, 0 ≤ q → ((if j = 0 then 1 / 2 else 271 / 1000 : ℚ) : ℝ) = q →
      -(A₁ / 2 * B0 * q) ≤ W 0 * T.Uj j + W 1 * T.Vj j + W 2 * T.Zj j := by
    intro j hj q hq0 hq
    obtain ⟨o1, o2, o3, o4⟩ := ho j hj
    have o1' : (0 : ℝ) ≤ T.Uj j + 95 / 100 * T.Zj j := by
      have : (0 : ℝ) ≤ ((T.Uj j + 95 / 100 * T.Zj j : ℚ) : ℝ) := by exact_mod_cast o1
      push_cast at this; exact this
    have o2' : (0 : ℝ) ≤ T.Vj j + T.Zj j := by exact_mod_cast o2
    have o3' : (T.Zj j : ℝ) ≤ 0 := by exact_mod_cast o3
    have o4' : (T.Zj j : ℝ) ^ 2 ≤ (q * B0) ^ 2 := by
      rw [mul_pow, ← hB2, ← hq]; exact_mod_cast o4
    have o5 : -(T.Zj j : ℝ) ≤ q * B0 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [neg_sq]; exact o4'
    have b1 := mul_nonneg (hW 0) o1'
    have b2 := mul_nonneg (hW 1) o2'
    have b3 := mul_le_mul_of_nonpos_right h2 o3'
    have b4 := mul_le_mul_of_nonneg_left o5 (by positivity : 0 ≤ A₁ / 2)
    linarith
  rw [row_sum T hT]
  have h2n : 2 ≤ T.n + 1 := by omega
  rw [← sum_range_add_sum_Ico _ h2n]
  have r1 : 0 ≤ ∑ j ∈ Finset.Ico 2 (T.n + 1),
      bas T.n j f * (W 0 * T.Uj j + W 1 * T.Vj j + W 2 * T.Zj j) :=
    sum_nonneg fun j hj => mul_nonneg (bas_nonneg _ _ hf.1 hf.2)
      (row_good h (Finset.mem_Ico.1 hj).2 (Finset.mem_Ico.1 hj).1 hW h1)
  have r0 := mul_le_mul_of_nonneg_left (om 0 (by norm_num) 0.5 (by norm_num) (by norm_num))
    (bas_nonneg T.n 0 hf.1 hf.2)
  have r2 := mul_le_mul_of_nonneg_left (om 1 (by norm_num) 0.271 (by norm_num) (by norm_num))
    (bas_nonneg T.n 1 hf.1 hf.2)
  rw [sum_range_succ, sum_range_succ, sum_range_zero]
  linarith

/-! ### The comparison `B_*(f) ≥ (1-f)⁴ B_*(0)` -/

/-- `(1-f)^5 (1+5f) ≤ 1` -/
theorem five {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : (1 - f) ^ 5 * (1 + 5 * f) ≤ 1 := by
  have e : 1 - (1 - f) ^ 5 * (1 + 5 * f) = f ^ 2 * (15 - 40 * f + 45 * f ^ 2 - 24 * f ^ 3
      + 5 * f ^ 4) := by ring
  have : 0 ≤ 15 - 40 * f + 45 * f ^ 2 - 24 * f ^ 3 + 5 * f ^ 4 := by
    have hy : 0 ≤ 1 - f := by linarith
    have e2 : 15 - 40 * f + 45 * f ^ 2 - 24 * f ^ 3 + 5 * f ^ 4 = 15 * (1 - f) ^ 4
        + 20 * f * (1 - f) ^ 3 + 15 * f ^ 2 * (1 - f) ^ 2 + 6 * f ^ 3 * (1 - f) + f ^ 4 := by ring
    rw [e2]; positivity
  nlinarith [mul_nonneg (sq_nonneg f) this]

/-- `1 - q f ≥ (1-f)^q` for `0 ≤ q ≤ 1` -/
theorem bernoulli {q f : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hf1 : f ≤ 1) :
    (1 - f) ^ q ≤ 1 - q * f := by
  have := rpow_one_add_le_one_add_mul_self (s := -f) (by linarith) hq0 hq1
  calc (1 - f) ^ q = (1 + -f) ^ q := by ring_nf
    _ ≤ 1 + q * -f := this
    _ = _ := by ring

theorem Bs_ge {N : Nd} (hN : N.Pos) {h i k : ℕ} (hl : 0 ≤ N.l)
    (hD : ∀ f ∈ Set.Icc (0 : ℝ) 1, ev N.DL 0 * (1 - 0.4 * f) ≤ ev N.DL f)
    (hS : ∀ f ∈ Set.Icc (0 : ℝ) 1, ev N.SL 0 * (1 - 0.43 * f) ≤ ev N.SL f)
    (hx : (0.4 : ℝ) * h + 0.2 + 0.43 * i ≤ 4) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    (1 - f) ^ 4 * Bs N h i k 0 ≤ Bs N h i k f := by
  have z0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  obtain ⟨D0, S0, p0⟩ := hN 0 z0
  rcases hf.2.eq_or_lt with rfl | hlt
  · simpa using (Bs_pos hN h i k hf).le
  have hy : 0 < 1 - f := by linarith
  have hy1 : 1 - f ≤ 1 := by linarith [hf.1]
  have d : ev N.DL 0 * (1 - f) ^ (0.4 : ℝ) ≤ ev N.DL f :=
    (mul_le_mul_of_nonneg_left (bernoulli (by norm_num) (by norm_num) hf.2) D0.le).trans (hD f hf)
  have s : ev N.SL 0 * (1 - f) ^ (0.43 : ℝ) ≤ ev N.SL f :=
    (mul_le_mul_of_nonneg_left (bernoulli (by norm_num) (by norm_num) hf.2) S0.le).trans (hS f hf)
  have p : ev N.pL 0 ≤ ev N.pL f := by
    simp [Nd.pL]
    exact mul_nonneg hf.1 (by exact_mod_cast hl)
  have hd := Real.rpow_pos_of_pos hy 0.4
  have hs := Real.rpow_pos_of_pos hy 0.43
  have e : (1 - f) ^ 4 ≤ ((1 - f) ^ (0.4 : ℝ)) ^ h * √((1 - f) ^ (0.4 : ℝ)) *
      ((1 - f) ^ (0.43 : ℝ)) ^ i := by
    have e1 : ((1 - f) ^ (0.4 : ℝ)) ^ h * √((1 - f) ^ (0.4 : ℝ)) * ((1 - f) ^ (0.43 : ℝ)) ^ i =
        (1 - f) ^ ((0.4 : ℝ) * h + 0.2 + 0.43 * i) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
        ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le, ← Real.rpow_add hy, ← Real.rpow_add hy]
      norm_num
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by exact_mod_cast hx)
  calc (1 - f) ^ 4 * Bs N h i k 0 ≤ (((1 - f) ^ (0.4 : ℝ)) ^ h * √((1 - f) ^ (0.4 : ℝ)) *
      ((1 - f) ^ (0.43 : ℝ)) ^ i) * Bs N h i k 0 :=
        mul_le_mul_of_nonneg_right e (Bs_pos hN h i k z0).le
    _ = (ev N.DL 0 * (1 - f) ^ (0.4 : ℝ)) ^ h * √(ev N.DL 0 * (1 - f) ^ (0.4 : ℝ)) *
        (ev N.SL 0 * (1 - f) ^ (0.43 : ℝ)) ^ i * ev N.pL 0 ^ k := by
      unfold Bs
      rw [Real.sqrt_mul D0.le, mul_pow, mul_pow]; ring
    _ ≤ Bs N h i k f := by
      have D1 := (hN f hf).1.le
      have S1 := (hN f hf).2.1.le
      have p1 := (hN f hf).2.2.le
      unfold Bs
      gcongr

/-- `(1-f)^(n-1) (1 - f + .542 n f) ≤ (1-f)^4` for `10 ≤ n ≤ 11` -/
theorem rows_le {n : ℕ} (hn : n = 10 ∨ n = 11) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    0.5 * bas n 0 f + 0.271 * bas n 1 f ≤ (1 - f) ^ 4 / 2 := by
  have hy : 0 ≤ 1 - f := by linarith [hf.2]
  have h5 := five hf.1 hf.2
  have h4 : 0 ≤ (1 - f) ^ 4 := by positivity
  have h55 : 0 ≤ (1 - f) ^ 5 := by positivity
  have m : (1 - f) ^ 4 * ((1 - f) ^ 5 * (1 + 5 * f)) ≤ (1 - f) ^ 4 := by nlinarith
  have h9 : 0 ≤ (1 - f) ^ 9 := by positivity
  rcases hn with rfl | rfl
  · have e : 0.5 * bas 10 0 f + 0.271 * bas 10 1 f = (1 - f) ^ 9 * (1 + 4.42 * f) / 2 := by
      simp [bas]; ring
    rw [e]
    nlinarith [mul_nonneg h9 hf.1]
  · have e : 0.5 * bas 11 0 f + 0.271 * bas 11 1 f =
        (1 - f) ^ 10 * (1 + 4.962 * f) / 2 := by
      simp [bas]; ring
    have h10 : (1 - f) ^ 10 ≤ (1 - f) ^ 9 := by
      rw [pow_succ]; nlinarith [hf.1]
    rw [e]
    have : 0 ≤ 1 + 4.962 * f := by linarith [hf.1]
    nlinarith [mul_nonneg h9 hf.1, mul_le_mul_of_nonneg_right h10 this]

/-- At `A, OA` the possible positive fourth derivative of the angular sum is at most `A₁/4`. -/
theorem loss_le {T : Tab} {N : Nd} (hN : N.Pos) {h i k : ℕ} (hT : T.ok = true) (hg : T.good 2)
    {B2 : ℚ} (ho : T.omitted B2) (hn : T.n = 10 ∨ T.n = 11)
    (hB2 : (B2 : ℝ) = Bs N h i k 0 ^ 2)
    (hB : ∀ f ∈ Set.Icc (0 : ℝ) 1, (1 - f) ^ 4 * Bs N h i k 0 ≤ Bs N h i k f)
    {W : Fin 3 → ℝ} {A₁ : ℝ} (hA : 0 ≤ A₁)
    (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) (h2 : W 2 ≤ 0.95 * W 0 + W 1 + A₁ / 2)
    {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, W j * (-(ev (T.P j) f) / Bs N h i k f) ≤ A₁ / 4 := by
  have hB0 := (Bs_pos hN h i k (f := 0) (by simp)).le
  have hBf := Bs_pos hN h i k hf
  have k1 := sum_ge_of_omitted hT hg ho (by omega) hB0 hB2 hA hW h1 h2 hf
  have k2 := mul_le_mul_of_nonneg_left (rows_le hn hf) (by positivity : 0 ≤ A₁ / 2 * Bs N h i k 0)
  have k3 := mul_le_mul_of_nonneg_left (hB f hf) (by positivity : 0 ≤ A₁ / 4)
  have e : ∑ j, W j * (-(ev (T.P j) f) / Bs N h i k f) =
      -(∑ j, W j * ev (T.P j) f) / Bs N h i k f := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, div_le_iff₀ hBf]
  linarith

theorem Bs0_sq (N : Nd) (h i k : ℕ) (hD : 0 < ev N.DL 0) :
    Bs N h i k 0 ^ 2 = ev N.DL 0 ^ (2 * h + 1) * (ev N.SL 0 ^ i) ^ 2 * (ev N.pL 0 ^ k) ^ 2 := by
  unfold Bs
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD.le]; ring
theorem ev_zero (l : List ℚ) : ev l 0 = l.getD 0 0 := by cases l <;> simp

theorem loss_A {W : Fin 3 → ℝ} {A₁ : ℝ} (hA : 0 ≤ A₁)
    (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) (h2 : W 2 ≤ 0.95 * W 0 + W 1 + A₁ / 2)
    {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, W j * (-(ev (tA.P j) f) / Bs nA 3 4 4 f) ≤ A₁ / 4 := by
  refine loss_le pos_A ok_A good_A omitted_A (Or.inr rfl) ?_ (fun f hf => ?_) hA hW h1 h2 hf
  · rw [Bs0_sq _ _ _ _ (pos_A 0 (by simp)).1, ev_zero, ev_zero, ev_zero]; push_cast; ring
  · refine Bs_ge pos_A (by norm_num [nA]) (fun f hf => ?_) (fun f hf => ?_) (by norm_num) hf
    · rw [ev_DL, ev_DL, ev_tL, ev_tL]
      simp only [nA, gramD]; push_cast; nlinarith [hf.1, hf.2, mul_nonneg hf.1 (sub_nonneg.2 hf.2)]
    · rw [ev_SL, ev_SL, ev_tL, ev_tL]
      simp only [nA]; push_cast; linarith [hf.1]
theorem loss_OA {W : Fin 3 → ℝ} {A₁ : ℝ} (hA : 0 ≤ A₁)
    (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2)) (h2 : W 2 ≤ 0.95 * W 0 + W 1 + A₁ / 2)
    {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, W j * (-(ev (tOA.P j) f) / Bs nO 4 5 0 f) ≤ A₁ / 4 := by
  refine loss_le pos_O ok_OA good_OA omitted_OA (Or.inl rfl) ?_ (fun f hf => ?_) hA hW h1 h2 hf
  · rw [Bs0_sq _ _ _ _ (pos_O 0 (by simp)).1, ev_zero, ev_zero]; push_cast; ring
  · refine Bs_ge pos_O (by norm_num [nO]) (fun f hf => ?_) (fun f hf => ?_) (by norm_num) hf
    · rw [ev_DL, ev_DL, ev_tL, ev_tL]
      simp only [nO, gramD]; push_cast; nlinarith [hf.1, hf.2, mul_nonneg hf.1 (sub_nonneg.2 hf.2)]
    · rw [ev_SL, ev_SL, ev_tL, ev_tL]
      simp only [nO]; push_cast; linarith [hf.1]

theorem gain {T : Tab} {N : Nd} (hN : N.Pos) {h i k : ℕ} (hT : T.ok = true) (hg : T.good 0)
    {W : Fin 3 → ℝ} (hW : ∀ i, 0 ≤ W i) (h1 : W 0 ≤ 0.8 * (W 1 + W 2))
    {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, W j * (-(ev (T.P j) f) / Bs N h i k f) ≤ 0 := by
  have hBf := Bs_pos hN h i k hf
  have e : ∑ j, W j * (-(ev (T.P j) f) / Bs N h i k f) =
      -(∑ j, W j * ev (T.P j) f) / Bs N h i k f := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (sum_nonneg_of_good hT hg hW h1 hf)) hBf.le

/-! ### Mixed entries: the lift terms use the derivatives at `O` -/

/-- `α₁'''' at O ≤ α₁'''' at OP` by the sign of `(HZ)''''` -/
theorem O_le_mix {β : ℚ} (hβ : 0 ≤ β) (u v u' v' : ℚ) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    -(ev (tO.P 0) f) / Bs nO 3 4 0 f ≤ -(ev ((tM β u v u' v').P 0) f) / Bs nO 4 5 0 f := by
  have hh : 0 ≤ ev h4 f := by
    rw [ev_bern h4_ok.1]
    refine sum_nonneg fun j hj => mul_nonneg (bas_nonneg _ _ hf.1 hf.2) ?_
    have := h4_ok.2 j (mem_range.1 hj)
    exact_mod_cast le_trans (by norm_num) this
  have e : -(ev ((tM β u v u' v').P 0) f) / Bs nO 4 5 0 f =
      -(ev (tO.P 0) f) / Bs nO 3 4 0 f + β * ev h4 f / Bs nO 4 0 0 f := by
    obtain ⟨hD, hS, hp⟩ := pos_O f hf
    have := Real.sqrt_pos.2 hD
    simp [Tab.P, tM, Bs]
    field_simp
    ring
  rw [e]
  have := (Bs_pos pos_O 4 0 0 hf).le
  have : (0 : ℝ) ≤ β := by exact_mod_cast hβ
  have : 0 ≤ β * ev h4 f / Bs nO 4 0 0 f := by positivity
  linarith

/-- the last two fourth derivatives at `O` are nonpositive -/
theorem O_nonpos {i : Fin 3} (hi : i ≠ 0) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    -(ev (tO.P i) f) / Bs nO 3 4 0 f ≤ 0 := by
  have h := gain (h := 3) (i := 4) (k := 0) pos_O ok_O good_O (W := Pi.single i 1)
    (fun j => by by_cases h : j = i <;> simp [h])
    (by fin_cases i <;> simp at hi ⊢ <;> norm_num) hf
  simpa [Pi.single_apply] using h

/-! ### The lemma of Chapter 20 -/

theorem lf_mem (n i : Fin 3) : (lf n i 1 0 = 0 ∨ lf n i 1 0 = 1) ∧
    (lf n i 0 1 = 0 ∨ lf n i 0 1 = 1) := by
  fin_cases n <;> fin_cases i <;> simp [lf]

theorem D4.fourth {F G : ℝ → ℝ} (h : D4 F G) (hG : ∀ f ∈ Set.Icc (0 : ℝ) 1, G f ≤ 0) :
    Fourth F := by
  obtain ⟨a, b, d, h⟩ := h
  exact ⟨a, b, d, G, fun f hf => ⟨(h f hf).1, (h f hf).2.1, (h f hf).2.2.1, (h f hf).2.2.2, hG f hf⟩⟩

theorem D4.sum {F G : Fin 3 → ℝ → ℝ} (h : ∀ i, D4 (F i) (G i)) (W : Fin 3 → ℝ) :
    D4 (fun f => ∑ i, W i * F i f) (fun f => ∑ i, W i * G i f) := by
  simp only [Fin.sum_univ_three]
  exact (((h 0).smul _).add ((h 1).smul _)).add ((h 2).smul _)

/-- the combination at an ordinary or mixed entry, once the angular sum is estimated -/
theorem finish {F G E GE : ℝ → ℝ} {A₁ q : ℝ} (hF : D4 F G) (hE : D4 E GE) (hA : 0 ≤ A₁)
    (h1 : ∀ f ∈ Set.Icc (0 : ℝ) 1, G f ≤ A₁ * q) (h2 : ∀ f ∈ Set.Icc (0 : ℝ) 1, GE f ≤ -q) :
    Fourth fun f => F f + A₁ * E f :=
  (hF.add (hE.smul A₁)).fourth fun f hf => by
    have := mul_le_mul_of_nonneg_left (h2 f hf) hA
    have := h1 f hf
    linarith

theorem fourthNonpos : FourthNonpos := by
  intro w s A₁ n I hw hs hA h1 h2
  have h1' : w 0 + 0.26 * s 0 ≤ 0.8 * (w 1 + w 2) := h1
  -- ordinary entries, with weights `W_i = w_i + s_i u_i`
  have ordW : ∀ c : Fin 3 → ℝ, (∀ i, c i = 0 ∨ c i = 1) →
      (∀ i, 0 ≤ w i + s i * 0.26 * c i) ∧
      (w 0 + s 0 * 0.26 * c 0 ≤
        0.8 * ((w 1 + s 1 * 0.26 * c 1) + (w 2 + s 2 * 0.26 * c 2))) ∧
      (w 2 + s 2 * 0.26 * c 2 ≤
        0.95 * (w 0 + s 0 * 0.26 * c 0) + (w 1 + s 1 * 0.26 * c 1) + A₁ / 2) := by
    intro c hc
    have q : ∀ i, 0 ≤ s i * 0.26 * c i ∧ s i * 0.26 * c i ≤ 0.26 * s i := fun i => by
      have := hs i
      rcases hc i with h | h <;> rw [h] <;> constructor <;> linarith
    exact ⟨fun i => add_nonneg (hw i) (q i).1, by linarith [q 0, q 1, q 2],
      by linarith [q 0, q 1, q 2]⟩
  -- mixed entries: `W₁ = w₁ + s₁ u₁`, `W₂ = w₂`, `W₃ = w₃`
  have mixW : ∀ c : Fin 3 → ℝ, (∀ i, c i = 0 ∨ c i = 1) →
      ∀ W : Fin 3 → ℝ, W = ![w 0 + s 0 * 0.26 * (c 0 / 2), w 1, w 2] →
      (∀ i, 0 ≤ W i) ∧ W 0 ≤ 0.8 * (W 1 + W 2) ∧ W 2 ≤ 0.95 * W 0 + W 1 + A₁ / 2 := by
    intro c hc W hWd
    have q0 : 0 ≤ s 0 * 0.26 * (c 0 / 2) ∧ s 0 * 0.26 * (c 0 / 2) ≤ 0.26 * s 0 := by
      have := hs 0
      rcases hc 0 with h | h <;> rw [h] <;> constructor <;> linarith
    have := hs 2
    subst hWd
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact add_nonneg (hw 0) q0.1
      · exact hw 1
      · exact hw 2
    · simp; linarith
    · simp; linarith
  have mix_le : ∀ (β u v u' v' : ℚ), 0 ≤ β → ∀ c : Fin 3 → ℝ, (∀ i, c i = 0 ∨ c i = 1) →
      ∀ f ∈ Set.Icc (0 : ℝ) 1,
      (∑ i, w i * (-(ev ((tM β u v u' v').P i) f) / Bs nO 4 5 0 f)) +
        ∑ i, s i * 0.26 * (c i / 2) * (-(ev (tO.P i) f) / Bs nO 3 4 0 f) ≤
      ∑ i, (![w 0 + s 0 * 0.26 * (c 0 / 2), w 1, w 2] : Fin 3 → ℝ) i *
        (-(ev ((tM β u v u' v').P i) f) / Bs nO 4 5 0 f) := by
    intro β u v u' v' hβ c hc f hf
    have q : ∀ i, 0 ≤ s i * 0.26 * (c i / 2) := fun i => by
      have := hs i
      rcases hc i with h | h <;> rw [h] <;> linarith
    have a0 := mul_le_mul_of_nonneg_left (O_le_mix hβ u v u' v' hf) (q 0)
    have a1 := mul_nonpos_of_nonneg_of_nonpos (q 1) (O_nonpos (i := 1) (by decide) hf)
    have a2 := mul_nonpos_of_nonneg_of_nonpos (q 2) (O_nonpos (i := 2) (by decide) hf)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  obtain ⟨GE, hE, hE0, hE1⟩ := entU_D4 I
  fin_cases I
  · have hF := D4.sum dev_O w
    refine finish (q := 0) (hF.congr (fun f => ?_) fun _ _ => rfl) hE hA (fun f hf => ?_)
      (by simpa using hE0)
    · simp [entW, ent, Fin.sum_univ_three]
    · rw [mul_zero]
      exact gain pos_O ok_O good_O hw (by linarith [hs 0]) hf
  · obtain ⟨c1, c2, c3⟩ := ordW (fun i => lf n i 1 0) fun i => (lf_mem n i).1
    refine finish (q := 1 / 4) ((D4.sum dev_A _).congr (fun f => ?_) fun _ _ => rfl) hE hA
      (fun f hf => (loss_A (W := fun i => w i + s i * 0.26 * lf n i 1 0) hA c1 c2 c3 hf).trans
        (by linarith)) (hE1 (Or.inl rfl))
    simp [entW, ent, Fin.sum_univ_three]; ring
  · obtain ⟨c1, c2, c3⟩ := ordW (fun i => lf n i 0 1) fun i => (lf_mem n i).2
    refine finish (q := 0) ((D4.sum dev_B fun i => w i + s i * 0.26 * lf n i 0 1).congr (fun f => ?_) fun _ _ => rfl) hE hA
      (fun f hf => ?_) (by simpa using hE0)
    · simp [entW, ent, Fin.sum_univ_three]; ring
    · rw [mul_zero]; exact gain pos_B ok_B good_B c1 c2 hf
  · obtain ⟨c1, c2, c3⟩ := mixW (fun i => lf n i 1 0) (fun i => (lf_mem n i).1) _ rfl
    refine finish (q := 1 / 4) (((D4.sum ent_OA w).add
      (D4.sum dev_O fun i => s i * 0.26 * (lf n i 1 0 / 2))).congr (fun f => ?_) fun _ _ => rfl)
      hE hA (fun f hf => (mix_le _ _ _ _ _ (by norm_num) _ (fun i => (lf_mem n i).1) f hf).trans
        ((loss_OA hA c1 c2 c3 hf).trans (by linarith))) (hE1 (Or.inr rfl))
    simp [entW, ent, Fin.sum_univ_three]; ring
  · obtain ⟨c1, c2, c3⟩ := mixW (fun i => lf n i 0 1) (fun i => (lf_mem n i).2) _ rfl
    refine finish (q := 0) (((D4.sum ent_OB w).add
      (D4.sum dev_O fun i => s i * 0.26 * (lf n i 0 1 / 2))).congr (fun f => ?_) fun _ _ => rfl)
      hE hA (fun f hf => (mix_le _ _ _ _ _ (by norm_num) _ (fun i => (lf_mem n i).2) f hf).trans ?_)
      (by simpa using hE0)
    · simp [entW, ent, Fin.sum_univ_three]; ring
    · rw [mul_zero]; exact gain pos_O ok_OB good_OB c1 c2 hf

end KeplerHand.Ch20
