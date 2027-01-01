module

public import KeplerHand.Ch18Edge
public import KeplerHand.Ch17.Calc
public import KeplerHand.Contracts.Ch9Data

/-! Section 19 ("A quadratic correction for the edge"), as printed: the definitions in the
parameter `λ` (here `l`), the two lemmas, each step of their proofs and the five entries.
`K = 11/27`, `c = 16/27`. The arguments `a b` are the lift parameters. Nothing depends on this file. -/

@[expose] public section

namespace KeplerHand.Ch19Printed
open KeplerHand.Long KeplerHand.Ch18 Set

noncomputable def v (a b : ℝ) : ℝ := 0.13 * a + 0.26 * b
noncomputable def d (a : ℝ) : ℝ := 0.13 * a
noncomputable def g (a b : ℝ) : ℝ := 1 - v a b
/-- `p = c + λ g`, as a function of `λ` and `g` -/
noncomputable def pg (l y : ℝ) : ℝ := 16 / 27 + l * y
noncomputable def p (l a b : ℝ) : ℝ := pg l (g a b)
noncomputable def p0 (l : ℝ) : ℝ := 16 / 27 + l
noncomputable def t (l a b : ℝ) : ℝ := 1 - p l a b
noncomputable def X (a b : ℝ) : ℝ := 1 / 2 * (1 + v a b + d a)
noncomputable def Y (a b : ℝ) : ℝ := 1 / 2 * (1 + v a b - d a)
/-- the edge term `U`, first form -/
noncomputable def U (l a b : ℝ) : ℝ :=
  -((11 / 27 - t l a b) ^ 2 * (1 + t l a b - X a b - Y a b) /
    √(2 * p l a b * (1 - X a b) * (1 - Y a b)))
/-- `H(g) = g √p - g²/√p` -/
noncomputable def H (l y : ℝ) : ℝ := y * √(pg l y) - y ^ 2 / √(pg l y)
/-- `Û = √2 λ² (H(g) + (λ-K)/(2√p₀) d²)` -/
noncomputable def Uh (l a b : ℝ) : ℝ :=
  √2 * l ^ 2 * (H l (g a b) + (l - 11 / 27) / (2 * √(p0 l)) * d a ^ 2)
/-- `U*_{OA} = Û(O) + ½ d/dx Û(xA)` at `x = 0` -/
noncomputable def UOA (l : ℝ) : ℝ := Uh l 0 0 + 1 / 2 * deriv (fun x => Uh l x 0) 0
/-- `U*_{OB} = Û(O) + ½ d/dx Û(xB)` at `x = 0` -/
noncomputable def UOB (l : ℝ) : ℝ := Uh l 0 0 + 1 / 2 * deriv (fun x => Uh l 0 x) 0

/-! ### The dictionary and the range -/

theorem g_eq (a b : ℝ) : g a b = 1 - 0.13 * (a + 2 * b) := by unfold g v; ring
/-- These are the dots of the long side: `X, Y, t` at `λ = .6 f`. -/
theorem dots (a b f : ℝ) : X a b = lX a b ∧ Y a b = lY b ∧ t (0.6 * f) a b = lt a b f := by
  unfold X Y t p pg g v d lX lY lt; refine ⟨?_, ?_, ?_⟩ <;> ring
theorem U_eq_edgeU (l a b : ℝ) : U l a b = edgeU a b (l / 0.6) := by
  obtain ⟨hX, hY, ht⟩ := dots a b (l / 0.6)
  rw [show 0.6 * (l / 0.6) = l by ring] at ht
  unfold U edgeU
  rw [← ht, ← hX, ← hY, ← neg_div, show 1 - t l a b = p l a b by unfold t; ring]
  congr 1; ring
theorem H_eq (l y : ℝ) : H l y = eH l y := rfl
theorem Uh_eq (l a b : ℝ) : Uh l a b = √2 * l ^ 2 * eF l a b := by
  unfold Uh eF kap
  rw [H_eq, g_eq, show √(p0 l) = wS l 1 by unfold p0 wS; rw [mul_one]]; rfl

section range
variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
include ha hb hab
/-- "In particular `0 ≤ d ≤ v` and `d < g`." -/
theorem range : 0 ≤ d a ∧ d a ≤ v a b ∧ d a < g a b := by
  unfold g v d; refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem g_bd : 0.74 ≤ g a b ∧ g a b ≤ 1 := by unfold g v; constructor <;> linarith
end range

/-- `d < g` keeps the radicand positive -/
theorem z_lt {y e : ℝ} (hy : 0 < y) (he : 0 ≤ e) (hey : e < y) : e ^ 2 / y ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ hey he two_ne_zero

/-- The second form of `U`: `√2 λ² g(p-g) / (√p √(1-d²/g²))`. -/
theorem U_form {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    U l a b = √2 * l ^ 2 * (g a b * (p l a b - g a b) /
      (√(p l a b) * √(1 - d a ^ 2 / g a b ^ 2))) := by
  have hg := (g_bd ha hb hab).1
  rw [U_eq_edgeU, edgeU_eq ha hb hab (by positivity), show 0.6 * (l / 0.6) = l by ring, ← g_eq,
    eH_eq hl (by linarith), ← div_pow, div_div]
  rfl

/-- "The portion of the score due to a nonnegative coefficient on the long edge, before multiplying
by the coefficient": `U` is the edge term `edgeT` of the score in Section 9 at the dots `t, X, Y`, and
the edge terms of the other two sides vanish. -/
theorem edge_portion {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Ch9.edgeT ![t l a b, X a b, Y a b] 0 = U l a b ∧ Ch9.edgeT ![t l a b, X a b, Y a b] 1 = 0 ∧
    Ch9.edgeT ![t l a b, X a b, Y a b] 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  have hg : 0 < g a b := by linarith [(g_bd ha hb hab).1]
  have e : Ch9.pos (0.5 - t l a b - 5 / 54) = 11 / 27 - t l a b := by
    have : 0 ≤ l * g a b := by positivity
    unfold Ch9.pos; rw [max_eq_left (by unfold t p pg; linarith)]; ring
  have eX : Ch9.pos (0.5 - X a b - 5 / 54) = 0 := max_eq_right (by unfold X; linarith)
  have eY : Ch9.pos (0.5 - Y a b - 5 / 54) = 0 := max_eq_right (by unfold Y; linarith)
  have r : 2 * ((1 - t l a b) * (1 - X a b) * (1 - Y a b)) =
      2 * p l a b * (1 - X a b) * (1 - Y a b) := by unfold t; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [Ch9.edgeT, U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
      Fin.isValue]
    rw [e, r]
  · simp [Ch9.edgeT, eX]
  · simp [Ch9.edgeT, eY]

/-! ### Section 19.1 -/

/-- `B = 1/(√(1-z)(1+√(1-z)))` -/
noncomputable def B (z : ℝ) : ℝ := 1 / (√(1 - z) * (1 + √(1 - z)))
/-- "Since `(1-z)^{-1/2} = 1 + zB`" -/
theorem B_id {z : ℝ} (hz : z < 1) : (√(1 - z))⁻¹ = 1 + z * B z := by
  have h := Real.sqrt_pos.2 (sub_pos.2 hz)
  have h2 := Real.sq_sqrt (sub_pos.2 hz).le
  unfold B
  field_simp
  linarith
/-- "`1 ≤ 2B ≤ 1/(1-z)`" -/
theorem B_bd {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : 1 ≤ 2 * B z ∧ 2 * B z ≤ 1 / (1 - z) := by
  have h := Real.sqrt_pos.2 (sub_pos.2 hz)
  have h2 := Real.sq_sqrt (sub_pos.2 hz).le
  unfold B
  generalize √(1 - z) = r at *
  have h1 : r ≤ 1 := by nlinarith
  rw [← h2, mul_one_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- "it suffices to show": `U - Û` is a nonnegative multiple of the difference of the two sides of
`((p-g)/g) √(p₀/p) 2B ≥ λ - K`. -/
theorem suffices_id {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    U l a b - Uh l a b = √2 * l ^ 2 * (d a ^ 2 / (2 * √(p0 l))) *
      ((p l a b - g a b) / g a b * √(p0 l / p l a b) * (2 * B (d a ^ 2 / g a b ^ 2)) -
        (l - 11 / 27)) := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  have hg : 0 < g a b := by linarith [(g_bd ha hb hab).1]
  have hz := z_lt hg h0 h2
  have hp : 0 < p l a b := by unfold p pg; positivity
  have hp0 : 0 < p0 l := by unfold p0; positivity
  have e := B_id hz
  have s := Real.sqrt_pos.2 hp
  have s0 := Real.sqrt_pos.2 hp0
  have s2 := Real.sq_sqrt hp.le
  rw [U_form hl ha hb hab, ← div_div, div_eq_mul_inv _ (√(1 - _)), e]
  unfold Uh H
  rw [show pg l (g a b) = p l a b from rfl, Real.sqrt_div hp0.le]
  generalize B (d a ^ 2 / g a b ^ 2) = β at *
  field_simp
  rw [s2]
  ring

/-- "Now `(p-g)/g = λ - K + cv/g`" -/
theorem pg_over {l a b : ℝ} (hg : g a b ≠ 0) :
    (p l a b - g a b) / g a b = l - 11 / 27 + 16 / 27 * v a b / g a b := by
  have : v a b = 1 - g a b := by unfold g; ring
  rw [this]; unfold p pg; field_simp; ring

/-- "If `p ≥ g` the result follows at once." -/
theorem case_ge {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : g a b ≤ p l a b) : l - 11 / 27 ≤
      (p l a b - g a b) / g a b * √(p0 l / p l a b) * (2 * B (d a ^ 2 / g a b ^ 2)) := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  obtain ⟨g0, g1⟩ := g_bd ha hb hab
  have hg : 0 < g a b := by linarith
  have hp : 0 < p l a b := by linarith
  have hB := (B_bd (by positivity) (z_lt hg h0 h2)).1
  have hs : 1 ≤ √(p0 l / p l a b) := by
    rw [Real.one_le_sqrt, one_le_div hp]; unfold p pg p0; nlinarith
  have q : 0 ≤ (p l a b - g a b) / g a b := div_nonneg (by linarith) hg.le
  have k : l - 11 / 27 ≤ (p l a b - g a b) / g a b := by
    rw [pg_over hg.ne']
    have : 0 ≤ 16 / 27 * v a b / g a b := div_nonneg (by linarith) hg.le
    linarith
  calc _ ≤ (p l a b - g a b) / g a b := k
    _ ≤ (p l a b - g a b) / g a b * √(p0 l / p l a b) := le_mul_of_one_le_right q hs
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hB

/-- "Otherwise let `β = K - λ > 0`." -/
theorem beta_pos {l a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : p l a b < g a b) : 0 < 11 / 27 - l := by
  obtain ⟨g0, g1⟩ := g_bd ha hb hab
  unfold p pg at h; nlinarith
/-- "Since `p ≥ g p₀`, `√(p₀/p) ≤ 1/g`." -/
theorem sqrt_ratio {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    g a b * p0 l ≤ p l a b ∧ √(p0 l / p l a b) ≤ 1 / g a b := by
  obtain ⟨g0, g1⟩ := g_bd ha hb hab
  have hg : 0 < g a b := by linarith
  have hp : 0 < p l a b := by unfold p pg; positivity
  have h : g a b * p0 l ≤ p l a b := by unfold p pg p0; nlinarith
  refine ⟨h, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  calc p0 l / p l a b ≤ 1 / g a b := by rw [div_le_div_iff₀ hp hg]; linarith
    _ ≤ (1 / g a b) ^ 2 := by
      have : 1 ≤ 1 / g a b := by rw [le_div_iff₀ hg]; linarith
      nlinarith

/-- "`(β - cv/g)/(g(1-z)) ≤ β`, or `cv ≥ β(gv + d²)`": the two are equivalent. -/
theorem or_form {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (β - 16 / 27 * v a b / g a b) / (g a b * (1 - d a ^ 2 / g a b ^ 2)) ≤ β ↔
      β * (g a b * v a b + d a ^ 2) ≤ 16 / 27 * v a b := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  have hg : 0 < g a b := by linarith [(g_bd ha hb hab).1]
  have hz := z_lt hg h0 h2
  rw [div_le_iff₀ (mul_pos hg (sub_pos.2 hz))]
  have e : v a b = 1 - g a b := by unfold g; ring
  have k : g a b * (β - 16 / 27 * v a b / g a b) = β * g a b - 16 / 27 * v a b := by field_simp
  have k' : g a b * (β * (g a b * (1 - d a ^ 2 / g a b ^ 2))) = β * (g a b ^ 2 - d a ^ 2) := by
    field_simp
  rw [← mul_le_mul_iff_right₀ hg, k, k', e]
  constructor <;> intro h <;> nlinarith

/-- "This holds because `gv + d² ≤ (g+v)v = v`" -/
theorem gv_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    g a b * v a b + d a ^ 2 ≤ (g a b + v a b) * v a b ∧ (g a b + v a b) * v a b = v a b := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  refine ⟨by nlinarith, by unfold g; ring⟩
/-- "and `β < c`" -/
theorem beta_lt {l : ℝ} (hl : 0 ≤ l) : 11 / 27 - l < 16 / 27 := by linarith

/-- "Hence it is sufficient that": the case `p < g`. -/
theorem case_lt {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : p l a b < g a b) : l - 11 / 27 ≤
      (p l a b - g a b) / g a b * √(p0 l / p l a b) * (2 * B (d a ^ 2 / g a b ^ 2)) := by
  obtain ⟨h0, h1, h2⟩ := range ha hb hab
  have hg : 0 < g a b := by linarith [(g_bd ha hb hab).1]
  have hz := z_lt hg h0 h2
  obtain ⟨B1, B2⟩ := B_bd (by positivity) hz
  have hβ := beta_pos ha hb hab h
  have hs := (sqrt_ratio hl ha hb hab).2
  obtain ⟨q1, q2⟩ := gv_le ha hb hab
  have key := (or_form (β := 11 / 27 - l) ha hb hab).2
    ((mul_le_mul_of_nonneg_left (q1.trans_eq q2) hβ.le).trans
      (mul_le_mul_of_nonneg_right (beta_lt hl).le (h0.trans h1)))
  have hq : (p l a b - g a b) / g a b = -((11 / 27 - l) - 16 / 27 * v a b / g a b) := by
    rw [pg_over hg.ne']; ring
  have hpos : 0 ≤ (11 / 27 - l) - 16 / 27 * v a b / g a b := by
    have : (p l a b - g a b) / g a b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
    rw [hq] at this; linarith
  rw [hq]
  generalize (11 / 27 - l) - 16 / 27 * v a b / g a b = w at *
  have m : w * √(p0 l / p l a b) * (2 * B (d a ^ 2 / g a b ^ 2)) ≤
      w * (1 / g a b) * (1 / (1 - d a ^ 2 / g a b ^ 2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs hpos) B2 (by linarith) (by positivity)
  have e : w * (1 / g a b) * (1 / (1 - d a ^ 2 / g a b ^ 2)) =
      w / (g a b * (1 - d a ^ 2 / g a b ^ 2)) := by
    rw [mul_assoc, one_div_mul_one_div, mul_one_div]
  rw [e] at m
  linarith

/-- **Lemma** of 19.1: "`U ≥ Û` throughout the indicated triangle", proved by the printed steps.
(The upper bound `λ ≤ .6` is not needed.) -/
theorem U_ge {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Uh l a b ≤ U l a b := by
  rw [← sub_nonneg, suffices_id hl ha hb hab]
  refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
  rcases le_or_gt (g a b) (p l a b) with h | h
  · exact case_ge hl ha hb hab h
  · exact case_lt hl ha hb hab h

/-! ### Section 19.2 -/

section H
variable {l y : ℝ}
theorem ws_sq (hl : 0 ≤ l) (hy : 0 ≤ y) : wS l y ^ 2 = pg l y := wS_sq hl hy
/-- "With `z = λg/p ≤ .51`" -/
theorem z_le (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ l * y / pg l y ∧ l * y / pg l y ≤ 0.51 := by
  have := z_bd hl hl1 hy hy1; rwa [ws_sq hl hy] at this
theorem deriv_ev {f f' : ℝ → ℝ} {y : ℝ} (hy : 0 < y) (h : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) :
    deriv f =ᶠ[nhds y] f' :=
  Filter.eventually_of_mem (Ioi_mem_nhds hy) fun x hx => (h x (le_of_lt hx)).deriv
theorem H2 (hl : 0 ≤ l) (hy : 0 < y) : iteratedDeriv 2 (H l) y = eH2 l y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_ev (f := H l) hy fun x hx => deH hl hx).deriv_eq]
  exact (deH1 hl hy.le).deriv
theorem H3 (hl : 0 ≤ l) (hy : 0 < y) : iteratedDeriv 3 (H l) y = eH3 l y := by
  have e : iteratedDeriv 2 (H l) =ᶠ[nhds y] eH2 l :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun x hx => H2 hl hx
  rw [iteratedDeriv_succ, e.deriv_eq]
  exact (deH2 hl hy.le).deriv
/-- "`√p H'' = λ(1-z/4) - 2 + 2z - 3z²/4`" -/
theorem H2_formula (hl : 0 ≤ l) (hy : 0 < y) : √(pg l y) * iteratedDeriv 2 (H l) y =
    l * (1 - l * y / pg l y / 4) - 2 + 2 * (l * y / pg l y) - 3 * (l * y / pg l y) ^ 2 / 4 := by
  rw [H2 hl hy, ← ws_sq hl hy.le]
  have := (wS_pos hl hy.le).ne'
  rw [show √(wS l y ^ 2) = wS l y from Real.sqrt_sq (wS_pos hl hy.le).le]
  unfold eH2; rw [mul_div_cancel₀ _ this]
/-- "`≤ -.38`" -/
theorem H2_bound (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hy : 0 < y) (hy1 : y ≤ 1) :
    √(pg l y) * iteratedDeriv 2 (H l) y ≤ -0.38 := by
  obtain ⟨z0, z1⟩ := z_le hl hl1 hy.le hy1
  rw [H2_formula hl hy]
  nlinarith [mul_nonneg hl z0, sq_nonneg (l * y / pg l y)]
/-- "`p^{3/2} H''' = λ(3 - 9z/2 + 15z²/8 - 3λ/4 + 3λz/8)`", `p^{3/2} = (√p)³` -/
theorem H3_formula (hl : 0 ≤ l) (hy : 0 < y) : pg l y ^ (3 / 2 : ℝ) * iteratedDeriv 3 (H l) y =
    l * (3 - 9 * (l * y / pg l y) / 2 + 15 * (l * y / pg l y) ^ 2 / 8 - 3 * l / 4 +
      3 * l * (l * y / pg l y) / 8) := by
  have hw := wS_pos hl hy.le
  rw [H3 hl hy, ← ws_sq hl hy.le, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
  norm_num
  unfold eH3
  rw [mul_div_cancel₀ _ (by positivity)]
/-- "`≥ 0`" -/
theorem H3_bound (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hy : 0 < y) (hy1 : y ≤ 1) :
    0 ≤ pg l y ^ (3 / 2 : ℝ) * iteratedDeriv 3 (H l) y := by
  rw [H3 hl hy]
  have : 0 < pg l y := by unfold pg; positivity
  exact mul_nonneg (by positivity) (eH3_nonneg hl hl1 hy.le hy1)
/-- "`H'' + (λ-K)/√p₀ ≤ 0`" -/
theorem H2_line (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hy : 0 < y) (hy1 : y ≤ 1) :
    iteratedDeriv 2 (H l) y + (l - 11 / 27) / √(p0 l) ≤ 0 := by
  have := eH2_le hl hl1 hy.le hy1
  rwa [H2 hl hy, show √(p0 l) = wS l 1 by unfold p0 wS; rw [mul_one]]
end H

/-- "the variation of `g` equals that of `d`, since `g = 1 - .26s + d`" -/
theorem g_line (a b : ℝ) : g a b = 1 - 0.26 * (a + b) + d a := by unfold g v d; ring

/-- "Thus `Û` is concave there": on the segment `a + b = s`. -/
theorem Uh_concave {l s : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hs1 : s ≤ 1) :
    ConcaveOn ℝ (Icc 0 s) fun a => Uh l a (s - a) := by
  have hg : ∀ a ∈ Icc (0:ℝ) s, 0 ≤ 1 - 0.26 * s + 0.13 * a ∧ 1 - 0.26 * s + 0.13 * a ≤ 1 := by
    intro y hy; constructor <;> linarith [hy.1, hy.2]
  have hi : ∀ y : ℝ, HasDerivAt (fun y => 1 - 0.26 * s + 0.13 * y) 0.13 y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul 0.13).const_add (1 - 0.26 * s)
  have d1 : ∀ y ∈ Icc (0:ℝ) s, HasDerivAt
      (fun y => eH l (1 - 0.26 * s + 0.13 * y) + kap l * (0.13 * y) ^ 2)
      (eH1 l (1 - 0.26 * s + 0.13 * y) * 0.13 + kap l * 0.13 ^ 2 * 2 * y) y := by
    intro y hy
    refine ((dcomp (u := fun y => 1 - 0.26 * s + 0.13 * y) (deH hl (hg y hy).1) (hi y)).add
      ((((hasDerivAt_id y).const_mul 0.13).pow 2).const_mul (kap l))).congr_deriv ?_
    simp; ring
  have d2 : ∀ y ∈ Icc (0:ℝ) s, HasDerivAt
      (fun y => eH1 l (1 - 0.26 * s + 0.13 * y) * 0.13 + kap l * 0.13 ^ 2 * 2 * y)
      (0.13 ^ 2 * (eH2 l (1 - 0.26 * s + 0.13 * y) + 2 * kap l)) y := by
    intro y hy
    refine (((dcomp (u := fun y => 1 - 0.26 * s + 0.13 * y) (deH1 hl (hg y hy).1) (hi y)).mul_const
      _).add ((hasDerivAt_id y).const_mul (kap l * 0.13 ^ 2 * 2))).congr_deriv ?_
    ring
  have hk : 2 * kap l = (l - 11 / 27) / wS l 1 := by unfold kap; field_simp
  have hc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0:ℝ) s)
    (fun y hy => (d1 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d1 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => by
      rw [hk]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (eH2_le hl hl1 (hg y (interior_subset hy)).1 (hg y (interior_subset hy)).2))
  have h := hc.smul (show 0 ≤ √2 * l ^ 2 by positivity)
  refine h.congr fun a _ => ?_
  rw [Uh_eq]
  simp only [smul_eq_mul, eF]
  rw [show 1 - 0.13 * (a + 2 * (s - a)) = 1 - 0.26 * s + 0.13 * a by ring]

/-! The rays `xA = (x,0)`, `xB = (0,x)`. -/

/-- `Û` on a ray: `ε = .13, k = κ(.13)²` for `A`, `ε = .26, k = 0` for `B`. -/
noncomputable def ray0 (l ε k x : ℝ) : ℝ := √2 * l ^ 2 * (eH l (1 - ε * x) + k * x ^ 2)
noncomputable def ray1 (l ε k x : ℝ) : ℝ := √2 * l ^ 2 * (eH1 l (1 - ε * x) * (-ε) + 2 * k * x)
noncomputable def ray2 (l ε k x : ℝ) : ℝ := √2 * l ^ 2 * (eH2 l (1 - ε * x) * (-ε) * (-ε) + 2 * k)
noncomputable def ray3 (l ε x : ℝ) : ℝ := √2 * l ^ 2 * (eH3 l (1 - ε * x) * (-ε) * (-ε) * (-ε))

theorem rayA_eq (l : ℝ) : (fun x => Uh l x 0) = ray0 l 0.13 (kap l * 0.13 ^ 2) := by
  funext x; rw [Uh_eq]; unfold ray0 eF
  rw [show 1 - 0.13 * (x + 2 * 0) = 1 - 0.13 * x by ring]; ring
theorem rayB_eq (l : ℝ) : (fun x => Uh l 0 x) = ray0 l 0.26 0 := by
  funext x; rw [Uh_eq]; unfold ray0 eF
  rw [show 1 - 0.13 * (0 + 2 * x) = 1 - 0.26 * x by ring]; ring

section ray
variable {l ε k : ℝ} (hl : 0 ≤ l) (he0 : 0 ≤ ε) (he1 : ε ≤ 0.26)
theorem line_d (ε y : ℝ) : HasDerivAt (fun y => 1 - ε * y) (-ε) y := by
  simpa using ((hasDerivAt_id y).const_mul ε).const_sub 1
include hl
theorem ray_d0 {x : ℝ} (hx : 0 ≤ 1 - ε * x) : HasDerivAt (ray0 l ε k) (ray1 l ε k x) x := by
  refine (((dcomp (u := fun y => 1 - ε * y) (deH hl hx) (line_d ε x)).add
    ((hasDerivAt_pow 2 x).const_mul k)).const_mul (√2 * l ^ 2)).congr_deriv ?_
  unfold ray1; norm_num; ring_nf; simp
theorem ray_d1 {x : ℝ} (hx : 0 ≤ 1 - ε * x) : HasDerivAt (ray1 l ε k) (ray2 l ε k x) x := by
  refine ((((dcomp (u := fun y => 1 - ε * y) (deH1 hl hx) (line_d ε x)).mul_const (-ε)).add
    ((hasDerivAt_id x).const_mul (2 * k))).const_mul (√2 * l ^ 2)).congr_deriv ?_
  unfold ray2; simp
theorem ray_d2 {x : ℝ} (hx : 0 ≤ 1 - ε * x) : HasDerivAt (ray2 l ε k) (ray3 l ε x) x :=
  ((((dcomp (u := fun y => 1 - ε * y) (deH2 hl hx) (line_d ε x)).mul_const (-ε)).mul_const
    (-ε)).add_const (2 * k)).const_mul (√2 * l ^ 2)
include he0 he1
omit hl in
theorem ray_in {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 - ε * x ∧ 1 - ε * x ≤ 1 := by
  have := mul_nonneg he0 hx.1
  have : ε * x ≤ 0.26 * 1 := mul_le_mul he1 hx.2 hx.1 (by norm_num)
  constructor <;> linarith
/-- the third derivative along a ray is `ray3`, and it is nonpositive -/
theorem ray_third (hl1 : l ≤ 0.6) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv 3 (ray0 l ε k) x = ray3 l ε x ∧ ray3 l ε x ≤ 0 := by
  obtain ⟨h0, h1⟩ := ray_in he0 he1 hx
  have hU : IsOpen {x : ℝ | 0 < 1 - ε * x} := isOpen_lt continuous_const (by fun_prop)
  have ev : ∀ {f f' : ℝ → ℝ} {y : ℝ}, 0 < 1 - ε * y →
      (∀ x, 0 ≤ 1 - ε * x → HasDerivAt f (f' x) x) → deriv f =ᶠ[nhds y] f' := fun hy h =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun x hx => (h x (le_of_lt hx)).deriv
  have e1 : ∀ y, 0 < 1 - ε * y → deriv (deriv (ray0 l ε k)) y = ray2 l ε k y := fun y hy => by
    rw [(ev hy fun x hx => ray_d0 (k := k) hl hx).deriv_eq]; exact (ray_d1 hl hy.le).deriv
  constructor
  · have e : deriv (deriv (ray0 l ε k)) =ᶠ[nhds x] ray2 l ε k :=
      Filter.eventually_of_mem (hU.mem_nhds h0) fun x hx => e1 x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq]
    exact (ray_d2 hl h0.le).deriv
  · have := mul_nonneg (eH3_nonneg hl hl1 h0.le h1) (pow_nonneg he0 3)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
/-- the quadratic interpolation error of Section 17.1 on a ray, through Rolle's theorem -/
theorem ray_rolle {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ ξ ∈ Ioo (0 : ℝ) 1,
    ray0 l ε k x - (ray0 l ε k 0 + ray1 l ε k 0 * x +
      (ray0 l ε k 1 - ray0 l ε k 0 - ray1 l ε k 0) * x ^ 2) =
      -(x ^ 2 * (1 - x) * (ray3 l ε ξ / 6)) :=
  Ch17.er_rolle (fun _ hx => ray_d0 hl (ray_in he0 he1 hx).1.le)
    (fun _ hx => ray_d1 hl (ray_in he0 he1 hx).1.le)
    (fun _ hx => ray_d2 hl (ray_in he0 he1 hx).1.le) hx
/-- second comparison of (D) with error zero -/
theorem ray_ge (hl1 : l ≤ 0.6) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ray0 l ε k 0 + ray1 l ε k 0 * x + (ray0 l ε k 1 - ray0 l ε k 0 - ray1 l ε k 0) * x ^ 2 ≤
      ray0 l ε k x := by
  rcases hx.1.eq_or_lt with rfl | h0
  · simp
  rcases hx.2.eq_or_lt with rfl | h1
  · apply le_of_eq; ring
  obtain ⟨ξ, hξ, e⟩ := ray_rolle (k := k) hl he0 he1 ⟨h0, h1⟩
  have h3 := (ray_third (k := k) hl he0 he1 hl1 ⟨hξ.1.le, hξ.2.le⟩).2
  have : 0 ≤ -(x ^ 2 * (1 - x) * (ray3 l ε ξ / 6)) := by
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith
end ray

/-- "On either ray `xP` the third derivative in `x` is nonpositive": rays `A` and `B`. -/
theorem third_nonpos {l x : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv 3 (fun x => Uh l x 0) x ≤ 0 ∧ iteratedDeriv 3 (fun x => Uh l 0 x) x ≤ 0 := by
  rw [rayA_eq, rayB_eq]
  obtain ⟨a, a'⟩ := ray_third (k := kap l * 0.13 ^ 2) hl (by norm_num : (0:ℝ) ≤ 0.13) (by norm_num) hl1 hx
  obtain ⟨b, b'⟩ := ray_third (k := 0) hl (by norm_num : (0:ℝ) ≤ 0.26) (by norm_num) hl1 hx
  rw [a, b]; exact ⟨a', b'⟩

/-- "the two comparisons of (D) hold for `Û` with `M₁₂ = 0`": above the chord of the endpoint
values on every segment `a + b = s`. -/
theorem comparison_one {l a b : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a + b) (hab : a + b ≤ 1) :
    a / (a + b) * Uh l (a + b) 0 + b / (a + b) * Uh l 0 (a + b) ≤ Uh l a b := by
  have h := (Uh_concave hl hl1 hab).2 (show a + b ∈ Icc (0:ℝ) (a + b) from ⟨hs.le, le_rfl⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) (a + b) from ⟨le_rfl, hs.le⟩)
    (div_nonneg ha hs.le) (div_nonneg hb hs.le) (by rw [← add_div, div_self hs.ne'])
  simp only [smul_eq_mul, mul_zero, add_zero, sub_self, sub_zero] at h
  rw [div_mul_cancel₀ _ hs.ne', show a + b - a = b by ring] at h
  exact h

/-- "... and `E₁ = E₂ = 0`": on each ray `Û` is above the quadratic matching its value and slope at
`0` and its value at `1`. -/
theorem comparison_two {l x : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (hx : x ∈ Icc (0 : ℝ) 1) :
    Uh l 0 0 + deriv (fun x => Uh l x 0) 0 * x +
      (Uh l 1 0 - Uh l 0 0 - deriv (fun x => Uh l x 0) 0) * x ^ 2 ≤ Uh l x 0 ∧
    Uh l 0 0 + deriv (fun x => Uh l 0 x) 0 * x +
      (Uh l 0 1 - Uh l 0 0 - deriv (fun x => Uh l 0 x) 0) * x ^ 2 ≤ Uh l 0 x := by
  have dA : deriv (fun x => Uh l x 0) 0 = ray1 l 0.13 (kap l * 0.13 ^ 2) 0 := by
    rw [rayA_eq]; exact (ray_d0 hl (by norm_num)).deriv
  have dB : deriv (fun x => Uh l 0 x) 0 = ray1 l 0.26 0 0 := by
    rw [rayB_eq]; exact (ray_d0 hl (by norm_num)).deriv
  have eA : ∀ x, Uh l x 0 = ray0 l 0.13 (kap l * 0.13 ^ 2) x := fun x => congrFun (rayA_eq l) x
  have eB : ∀ x, Uh l 0 x = ray0 l 0.26 0 x := fun x => congrFun (rayB_eq l) x
  rw [dA, dB]
  constructor
  · rw [eA, eA, eA]; exact ray_ge hl (by norm_num) (by norm_num) hl1 hx
  · rw [eB, eB, eB]; exact ray_ge hl (by norm_num) (by norm_num) hl1 hx

/-- **Lemma** of 19.2, as printed, from the two comparisons and `U ≥ Û`. -/
theorem lemma2 {l a b o : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (ho : o = 1 - a - b) :
    o ^ 2 * Uh l 0 0 + a ^ 2 * Uh l 1 0 + b ^ 2 * Uh l 0 1 + 2 * o * a * UOA l + 2 * o * b * UOB l
      + a * b * (Uh l 1 0 + Uh l 0 1) ≤ U l a b := by
  refine le_trans ?_ (U_ge hl ha hb hab)
  unfold UOA UOB
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    subst ho; apply le_of_eq; ring
  have hc := mul_le_mul_of_nonneg_left (comparison_one hl hl1 ha hb hs hab) hs.le
  obtain ⟨rA, rB⟩ := comparison_two hl hl1 (x := a + b) ⟨hs.le, hab⟩
  have hA := mul_le_mul_of_nonneg_left rA ha
  have hB := mul_le_mul_of_nonneg_left rB hb
  have e : (a + b) * (a / (a + b) * Uh l (a + b) 0 + b / (a + b) * Uh l 0 (a + b)) =
      a * Uh l (a + b) 0 + b * Uh l 0 (a + b) := by field_simp
  rw [e] at hc
  refine le_of_mul_le_mul_left (le_trans ?_ hc) hs
  refine le_trans (le_of_eq ?_) (add_le_add hA hB)
  subst ho; ring

/-! ### The five entries -/

/-- on ray `B` (so at `O` and `B`) `U` and `Û` are equal: "At `O, B` ... the corrected entries agree" -/
theorem agree_B {l b : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (hb1 : b ≤ 1) : U l 0 b = Uh l 0 b := by
  have h := suffices_id hl le_rfl hb (by linarith)
  have : d 0 = 0 := by unfold d; ring
  rw [this] at h
  simp at h; linarith

/-- `U` on a ray near `O`, where `|x|` may have either sign -/
theorem U_near {l a b : ℝ} (hl : 0 ≤ l) (hg : 0 < g a b) (hd : |d a| < g a b) :
    U l a b = √2 * l ^ 2 * (eH l (g a b) / √(1 - (d a / g a b) ^ 2)) := by
  have hw := wS_pos hl hg.le
  have hw2 := wS_sq hl hg.le
  have hz : 0 < 1 - (d a / g a b) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_one (by positivity)]
    exact sq_lt_sq' (abs_lt.1 hd).1 (abs_lt.1 hd).2
  have hr := Real.sqrt_pos.2 hz
  have hr2 := Real.sq_sqrt hz.le
  have h2 : (0:ℝ) < √2 := by positivity
  have h22 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : √(2 * p l a b * (1 - X a b) * (1 - Y a b)) =
      wS l (g a b) * g a b * √(1 - (d a / g a b) ^ 2) / √2 := by
    rw [← Real.sqrt_sq (show 0 ≤ wS l (g a b) * g a b * √(1 - (d a / g a b) ^ 2) / √2
      by positivity)]
    congr 1
    rw [div_pow, mul_pow, mul_pow, hr2, h22, hw2]
    have e : g a b ^ 2 * (1 - (d a / g a b) ^ 2) = g a b ^ 2 - d a ^ 2 := by field_simp
    rw [mul_assoc (16 / 27 + l * g a b), e]
    unfold p pg X Y g; ring
  have n1 : 11 / 27 - t l a b = l * g a b := by unfold t p pg; ring
  have n2 : 1 + t l a b - X a b - Y a b = -(16 / 27 + l * g a b - g a b) := by
    unfold t p pg X Y g; ring
  unfold U
  rw [hden, n1, n2, eH_eq hl hg.le]
  field_simp

/-- "At `OA, OB` the corrected entries agree with those for `U`": the slopes at `O` agree. -/
theorem agree_slopes {l : ℝ} (hl : 0 ≤ l) :
    HasDerivAt (fun x => U l x 0) (deriv (fun x => Uh l x 0) 0) 0 ∧
    HasDerivAt (fun x => U l 0 x) (deriv (fun x => Uh l 0 x) 0) 0 := by
  have near : ∀ x ∈ Ioo (-1 : ℝ) 1, |0.13 * x| < 1 - 0.13 * x ∧ 0 < 1 - 0.13 * x ∧
      0 < 1 - 0.26 * x := by
    intro x hx
    have := hx.1; have := hx.2
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have I : Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  constructor
  · have dA : deriv (fun x => Uh l x 0) 0 = ray1 l 0.13 (kap l * 0.13 ^ 2) 0 := by
      rw [rayA_eq]; exact (ray_d0 hl (by norm_num)).deriv
    have e : (fun x => U l x 0) =ᶠ[nhds 0] fun x => √2 * l ^ 2 *
        (eH l (1 - 0.13 * x) / √(1 - (0.13 * x / (1 - 0.13 * x)) ^ 2)) :=
      Filter.eventually_of_mem I fun x hx => by
        have hg : g x 0 = 1 - 0.13 * x := by unfold g v; ring
        have := U_near (l := l) (a := x) (b := 0) hl (by rw [hg]; exact (near x hx).2.1)
          (by rw [hg]; exact (near x hx).1)
        rw [hg] at this; exact this
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have hi := line_d 0.13 0
    have h1 := dcomp (u := fun y => 1 - 0.13 * y) (deH hl (g := 1 - 0.13 * 0) (by norm_num)) hi
    have h2 := (((hasDerivAt_id (0:ℝ)).const_mul 0.13).div hi (by norm_num)).pow 2
    have h3 := (h2.const_sub 1).sqrt (by norm_num)
    refine ((h1.div h3 (by simp)).const_mul (√2 * l ^ 2)).congr_deriv ?_
    rw [dA]; unfold ray1; simp
  · have dB : deriv (fun x => Uh l 0 x) 0 = ray1 l 0.26 0 0 := by
      rw [rayB_eq]; exact (ray_d0 hl (by norm_num)).deriv
    have e : (fun x => U l 0 x) =ᶠ[nhds 0] ray0 l 0.26 0 :=
      Filter.eventually_of_mem I fun x hx => by
        have hg : g 0 x = 1 - 0.26 * x := by unfold g v; ring
        have hd : d 0 = 0 := by unfold d; ring
        have := U_near (l := l) (a := 0) (b := x) hl (by rw [hg]; exact (near x hx).2.2)
          (by rw [hg, hd, abs_zero]; exact (near x hx).2.2)
        rw [hg, hd] at this
        simp only [this, ray0]; simp
    rw [dB]
    exact (ray_d0 hl (by norm_num)).congr_of_eventuallyEq e

/-- the entries `OA`, `OB` of `U` itself -/
theorem agree_mixed {l : ℝ} (hl : 0 ≤ l) :
    U l 0 0 + 1 / 2 * deriv (fun x => U l x 0) 0 = UOA l ∧
    U l 0 0 + 1 / 2 * deriv (fun x => U l 0 x) 0 = UOB l := by
  obtain ⟨a, b⟩ := agree_slopes hl
  rw [a.deriv, b.deriv, agree_B hl le_rfl zero_le_one]; exact ⟨rfl, rfl⟩

/-- "At `A` use `U*_A = √(1-(.13/.87)²) U(A) + ½(.13)² U(O)`." -/
theorem entry_A {l : ℝ} (hl : 0 ≤ l) :
    Uh l 1 0 = √(1 - (0.13 / 0.87) ^ 2) * U l 1 0 + 1 / 2 * 0.13 ^ 2 * U l 0 0 := by
  have h := entA_eq (f := l / 0.6) (by positivity)
  rw [show 0.6 * (l / 0.6) = l by ring, ← Uh_eq, ← U_eq_edgeU, ← U_eq_edgeU] at h
  rw [← h]; ring

/-- "Both factors are constant and positive." -/
theorem factors_pos : 0 < √(1 - (0.13 / 0.87 : ℝ) ^ 2) ∧ (0 : ℝ) < 1 / 2 * 0.13 ^ 2 :=
  ⟨Real.sqrt_pos.2 (by norm_num), by norm_num⟩

/-- The five entries are those used in Sections 9 and 20 (`Long.entU`), at `λ = .6 f`. -/
theorem entries_eq {f : ℝ} (hf : 0 ≤ f) :
    entU 0 f = Uh (0.6 * f) 0 0 ∧ entU 1 f = Uh (0.6 * f) 1 0 ∧ entU 2 f = Uh (0.6 * f) 0 1 ∧
    entU 3 f = UOA (0.6 * f) ∧ entU 4 f = UOB (0.6 * f) := by
  have hl : 0 ≤ 0.6 * f := by positivity
  have dA : deriv (fun x => Uh (0.6 * f) x 0) 0 = ray1 (0.6 * f) 0.13 (kap (0.6 * f) * 0.13 ^ 2) 0 := by
    rw [rayA_eq]; exact (ray_d0 hl (by norm_num)).deriv
  have dB : deriv (fun x => Uh (0.6 * f) 0 x) 0 = ray1 (0.6 * f) 0.26 0 0 := by
    rw [rayB_eq]; exact (ray_d0 hl (by norm_num)).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Uh_eq]; exact entB_eq le_rfl zero_le_one hf
  · rw [Uh_eq]; exact entA_eq hf
  · rw [Uh_eq]; exact entB_eq zero_le_one le_rfl hf
  · refine (edgeMix_eq (β := 0.065) hf).trans ?_
    unfold UOA; rw [dA, Uh_eq]; unfold ray1; simp only [mul_zero, sub_zero, add_zero]; ring
  · refine (edgeMix_eq (β := 0.13) hf).trans ?_
    unfold UOB; rw [dB, Uh_eq]; unfold ray1; simp only [mul_zero, sub_zero, add_zero]; ring

end KeplerHand.Ch19Printed
