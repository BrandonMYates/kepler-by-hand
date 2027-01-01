module

public import KeplerHand.Cons.Gaps
public import KeplerHand.Numerics
public import KeplerHand.Harmonic
public import KeplerHand.Legendre

/-! Section 24, proof of Theorem 24.1.
* `shellFour`: "Contacts at a point", at most four contacts.
* `shellCovers`: "Covering". `cosine_lt` is the bound `.48`, `near_card` the count of at most five,
  `f_expand` the five Legendre coefficients. -/

@[expose] public section

open scoped RealInnerProductSpace BigOperators
open Real
namespace KeplerHand
namespace Shell

private lemma pi_lo : 3.141592 < π := Real.pi_gt_d6
private lemma pi_hi : π < 3.141593 := Real.pi_lt_d6

/-! ### Contacts at a point -/

theorem cos_162 : -0.0573 < cos 1.62 := by
  have h1 := pi_lo
  have h2 := pi_hi
  have e : cos 1.62 = -sin (1.62 - π / 2) := by rw [← cos_add_pi_div_two]; congr 1; ring
  have := sin_lt (x := 1.62 - π / 2) (by linarith)
  rw [e]; linarith

/-- "Five are also excluded, since `5𝒜 < 2π < 4𝒜 + 1.62`": five gaps, each of cosine `1/3` or at
most `(4m-1)/3`. -/
theorem no_five (g : Fin 5 → ℝ) (h0 : ∀ i, 0 < g i) (hs : ∑ i, g i = 2 * π)
    (hc : ∀ i, cos (g i) = 1 / 3 ∨ cos (g i) ≤ -0.0573) : False := by
  have p1 := pi_lo
  have p2 := pi_hi
  have a1 := Astar_gt
  have a2 := Astar_lt
  have ge : ∀ i, Astar ≤ g i := fun i => gap_ge (h0 i) (by linarith) (by
    rw [cos_Astar]; rcases hc i with h | h <;> linarith)
  have dich : ∀ i, g i = Astar ∨ 1.62 ≤ g i := by
    intro i
    rcases hc i with h | h
    · by_cases hp : g i ≤ π
      · left
        rw [Astar, ← h, arccos_cos (h0 i).le hp]
      · right; linarith
    · right
      exact gap_ge (h0 i) (by linarith) (by linarith [cos_162])
  rw [Fin.sum_univ_five] at hs
  have g0 := ge 0; have g1 := ge 1; have g2 := ge 2; have g3 := ge 3; have g4 := ge 4
  rcases dich 0 with d0 | d0
  · rcases dich 1 with d1 | d1
    · rcases dich 2 with d2 | d2
      · rcases dich 3 with d3 | d3
        · rcases dich 4 with d4 | d4
          · linarith
          · linarith
        · linarith
      · linarith
    · linarith
  · linarith

private lemma sub_enum {S : Finset (Fin 12)} {k : ℕ} (h : k ≤ S.card) :
    ∃ e : Fin k → Fin 12, Function.Injective e ∧ ∀ i, e i ∈ S := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨T.orderEmbOfFin hc, (T.orderEmbOfFin hc).injective, fun i =>
    hT (T.orderEmbOfFin_mem hc i)⟩

theorem shellFour : ShellFour := by
  intro v hv i
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, hm⟩ := sub_enum (k := 5) hlt
  have hc : ∀ j, ⟪v i, v (e j)⟫ = 1 / 2 := fun j => (Finset.mem_filter.1 (hm j)).2.2
  have sq : √((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2)) = 3 / 4 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2) ^ 2) = (3 / 4) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have val : ∀ a b, a ≠ b → (⟪v (e a), v (e b)⟫ - 1 / 2 * (1 / 2)) / (3 / 4) = 1 / 3 ∨
      (⟪v (e a), v (e b)⟫ - 1 / 2 * (1 / 2)) / (3 / 4) ≤ -0.0573 := by
    intro a b hab
    rcases hv.gap _ _ (he.ne hab) with h | h
    · left; rw [h]; norm_num
    · right; rw [div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨σ, g, g0, gs, gc⟩ := gapsExist 3 (v i) (fun j => v (e j)) (hv.unit i)
    (fun j => hv.unit _) (fun j => by rw [hc]; norm_num) (by
      intro a b hab
      unfold angX
      simp only [hc]
      rw [sq]
      refine (arccos_pos.2 ?_).ne'
      rcases val a b hab with h | h <;> linarith)
  refine no_five g g0 gs fun j => ?_
  rw [gc j]
  simp only [hc]
  rw [sq]
  exact val _ _ (σ.injective.ne (by simp))

/-! ### Covering -/

/-- The quotient `(1/2 - xy)/√((1-x²)(1-y²))` is below `.48` on `(m, 1/2]²`; the squared inequality
is concave in each variable, so its corners suffice. -/
theorem cosine_lt {x y z : ℝ} (hx : 0.207 < x) (hx' : x ≤ 1 / 2) (hy : 0.207 < y) (hy' : y ≤ 1 / 2)
    (hz : z ≤ 1 / 2) : (z - x * y) / √((1 - x ^ 2) * (1 - y ^ 2)) < 0.48 := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith
  have h2 : 0 < 1 - y ^ 2 := by nlinarith
  have hp := mul_pos h1 h2
  rw [div_lt_iff₀ (sqrt_pos.2 hp)]
  have h0 : 0 ≤ 1 / 2 - x * y := by nlinarith
  -- corners in `y`, for a fixed corner `x`
  have cor : ∀ s : ℝ, (s = 0.207 ∨ s = 1 / 2) →
      (1 / 2 - s * y) ^ 2 < 0.2304 * ((1 - s ^ 2) * (1 - y ^ 2)) := by
    have := mul_nonneg (sub_nonneg.2 hy.le) (sub_nonneg.2 hy')
    rintro s (rfl | rfl) <;> nlinarith
  have c1 := cor _ (Or.inl rfl)
  have c2 := cor _ (Or.inr rfl)
  have hsq : (1 / 2 - x * y) ^ 2 < 0.2304 * ((1 - x ^ 2) * (1 - y ^ 2)) := by
    have e : 0.2304 * ((1 - x ^ 2) * (1 - y ^ 2)) - (1 / 2 - x * y) ^ 2 =
        ((1 / 2 - x) * (0.2304 * ((1 - 0.207 ^ 2) * (1 - y ^ 2)) - (1 / 2 - 0.207 * y) ^ 2) +
        (x - 0.207) * (0.2304 * ((1 - (1 / 2) ^ 2) * (1 - y ^ 2)) - (1 / 2 - 1 / 2 * y) ^ 2)) /
          0.293 + (0.2304 * (1 - y ^ 2) + y ^ 2) * ((x - 0.207) * (1 / 2 - x)) := by ring
    have p1 := mul_nonneg (sub_nonneg.2 hx') (sub_pos.2 c1).le
    have p2 := mul_pos (sub_pos.2 hx) (sub_pos.2 c2)
    have p3 := mul_nonneg (by nlinarith : (0 : ℝ) ≤ 0.2304 * (1 - y ^ 2) + y ^ 2)
      (mul_nonneg (sub_pos.2 hx).le (sub_nonneg.2 hx'))
    have : 0 < ((1 / 2 - x) * (0.2304 * ((1 - 0.207 ^ 2) * (1 - y ^ 2)) - (1 / 2 - 0.207 * y) ^ 2) +
        (x - 0.207) * (0.2304 * ((1 - (1 / 2) ^ 2) * (1 - y ^ 2)) - (1 / 2 - 1 / 2 * y) ^ 2)) /
          0.293 := by apply div_pos _ (by norm_num); linarith
    linarith
  have : 1 / 2 - x * y < 0.48 * √((1 - x ^ 2) * (1 - y ^ 2)) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, sq_sqrt hp.le]; linarith
  linarith

/-- "At most five of the points have dot product greater than `m` with `p`." -/
theorem near_card {v : Fin 12 → V3} (hv : IsShell v) {p : V3} (hp : ‖p‖ = 1)
    (h : ∀ i, ⟪p, v i⟫ ≤ 1 / 2) : (Finset.univ.filter fun i => 0.207 < ⟪p, v i⟫).card ≤ 5 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, hm⟩ := sub_enum (k := 6) hlt
  have hc : ∀ j, 0.207 < ⟪p, v (e j)⟫ := fun j => (Finset.mem_filter.1 (hm j)).2
  have val : ∀ a b, a ≠ b → (⟪v (e a), v (e b)⟫ - ⟪p, v (e a)⟫ * ⟪p, v (e b)⟫) /
      √((1 - ⟪p, v (e a)⟫ ^ 2) * (1 - ⟪p, v (e b)⟫ ^ 2)) < 0.48 := fun a b hab =>
    cosine_lt (hc a) (h _) (hc b) (h _) (by
      rcases hv.gap _ _ (he.ne hab) with h | h <;> linarith)
  obtain ⟨σ, g, g0, gs, gc⟩ := gapsExist 4 p (fun j => v (e j)) hp (fun j => hv.unit _)
    (fun j => by have := hc j; have := h (e j); nlinarith) (by
      intro a b hab
      exact (arccos_pos.2 (by linarith [val a b hab])).ne')
  have key : ∀ j, π / 3 < g j := by
    intro j
    have hj := val (σ j) (σ (j + 1)) (σ.injective.ne (by simp))
    rw [← gc j] at hj
    refine lt_of_le_of_ne (gap_ge (g0 j) (by linarith [pi_lo]) ?_) fun e => ?_
    · rw [cos_pi_div_three]; linarith
    · rw [← e, cos_pi_div_three] at hj; norm_num at hj
  rw [Fin.sum_univ_six] at gs
  linarith [key 0, key 1, key 2, key 3, key 4, key 5]

/-- `f(t) = (1+t)(t+1/2)²(t-m)` -/
noncomputable def f (t : ℝ) : ℝ := (1 + t) * (t + 1 / 2) ^ 2 * (t - 0.207)

/-- the Legendre coefficients of `f` in degrees `0` to `4` -/
theorem f_expand (t : ℝ) : f t = 5123 / 12000 * legP 0 t + 21341 / 20000 * legP 1 t +
    2963 / 2625 * legP 2 t + 1793 / 2500 * legP 3 t + 8 / 35 * legP 4 t := by
  rw [Harmonic.l0, Harmonic.l1, Harmonic.l2, Harmonic.l3, Harmonic.l4]; unfold f; ring

theorem f_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0.207) : f t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)

/-- `f ≤ f(1/2) < .44` on `[m, 1/2]` -/
theorem f_le {t : ℝ} (h1 : 0.207 ≤ t) (h2 : t ≤ 1 / 2) : f t ≤ f (1 / 2) := by
  have a : (1 + t) * (t + 1 / 2) ^ 2 ≤ (1 + 1 / 2) * (1 / 2 + 1 / 2) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
      (by norm_num)
  exact mul_le_mul a (by linarith) (by linarith) (by norm_num)
theorem f_half : f (1 / 2) < 0.44 := by unfold f; norm_num

/-- `13²(5123/12000) - 13 f(1) = 309101/12000 > 58(.44)` -/
theorem margin : 13 ^ 2 * (5123 / 12000 : ℝ) - 13 * f 1 = 309101 / 12000 ∧
    (58 * 0.44 : ℝ) < 309101 / 12000 := by unfold f; norm_num

/-- The sum of `f` over all ordered pairs is at least the constant mode. -/
theorem sum_f_ge {n : ℕ} (w : Fin n → V3) (hw : ∀ i, ‖w i‖ = 1) :
    (n : ℝ) ^ 2 * (5123 / 12000) ≤ ∑ i, ∑ k, f ⟪w i, w k⟫ := by
  have h : ∀ j ≤ 9, 0 ≤ ∑ i, ∑ k, legP j ⟪w i, w k⟫ := fun j hj => by
    simpa using legendrePSD j n w (fun _ => 1) hj hw
  have e : ∑ i, ∑ k, f ⟪w i, w k⟫ = 5123 / 12000 * ∑ i, ∑ k, legP 0 ⟪w i, w k⟫ +
      21341 / 20000 * ∑ i, ∑ k, legP 1 ⟪w i, w k⟫ + 2963 / 2625 * ∑ i, ∑ k, legP 2 ⟪w i, w k⟫ +
      1793 / 2500 * ∑ i, ∑ k, legP 3 ⟪w i, w k⟫ + 8 / 35 * ∑ i, ∑ k, legP 4 ⟪w i, w k⟫ := by
    simp only [f_expand, Finset.sum_add_distrib, Finset.mul_sum]
  have h0 : ∑ i, ∑ k, legP 0 ⟪w i, w k⟫ = (n : ℝ) ^ 2 := by
    simp [Harmonic.l0]; ring
  rw [e, h0]
  linarith [h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]

theorem shellCovers : ShellCovers := by
  classical
  intro v hv p hp
  by_contra hcon
  push Not at hcon
  have lo : ∀ x y : V3, ‖x‖ = 1 → ‖y‖ = 1 → -1 ≤ ⟪x, y⟫ := fun x y hx hy => by
    have := neg_le_of_abs_le (abs_real_inner_le_norm x y); rw [hx, hy] at this; linarith
  have one : ∀ x : V3, ‖x‖ = 1 → ⟪x, x⟫ = 1 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have ub : ∀ (s : Finset (Fin 12)) (c : Fin 12 → ℝ) (k : ℕ), (∀ i ∈ s, -1 ≤ c i ∧ c i ≤ 1 / 2) →
      (s.filter fun i => 0.207 < c i).card ≤ k → ∑ i ∈ s, f (c i) ≤ k * 0.44 := by
    intro s c k hc hk
    have h1 : ∑ i ∈ s, f (c i) ≤ ∑ i ∈ s, if 0.207 < c i then (0.44 : ℝ) else 0 :=
      Finset.sum_le_sum fun i hi => by
        split_ifs with h
        · exact (f_le h.le (hc i hi).2).trans f_half.le
        · exact f_nonpos (hc i hi).1 (not_lt.1 h)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
    have : ((s.filter fun i => 0.207 < c i).card : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsum := sum_f_ge (Fin.cons p v : Fin 13 → V3) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp
    · simpa using hv.unit i)
  simp only [Fin.sum_univ_succ (n := 12), Fin.cons_zero, Fin.cons_succ] at hsum
  rw [Finset.sum_add_distrib, one p hp] at hsum
  have h1 := ub Finset.univ (fun i => ⟪p, v i⟫) 5 (fun i _ => ⟨lo _ _ hp (hv.unit i), hcon i⟩)
    (near_card hv hp hcon)
  have h2 : ∑ i, f ⟪v i, p⟫ ≤ (5 : ℕ) * 0.44 := by
    simpa only [real_inner_comm] using h1
  have h3 : ∀ i, ∑ k, f ⟪v i, v k⟫ ≤ f 1 + 4 * 0.44 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), one _ (hv.unit i)]
    have := ub (Finset.univ.erase i) (fun k => ⟪v i, v k⟫) 4 (fun k hk =>
      ⟨lo _ _ (hv.unit i) (hv.unit k), by
        rcases hv.gap i k (Finset.ne_of_mem_erase hk).symm with h | h <;> linarith⟩) (by
      refine (Finset.card_le_card fun k hk => ?_).trans (shellFour v hv i)
      rw [Finset.mem_filter, Finset.mem_erase] at hk
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.1.1, ?_⟩
      rcases hv.gap i k hk.1.1.symm with h | h
      · exact h
      · linarith [hk.2])
    push_cast at this; linarith
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [Finset.sum_const] at h4
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have := margin
  push_cast at *
  linarith

end Shell
theorem shellFour : ShellFour := Shell.shellFour
theorem shellCovers : ShellCovers := Shell.shellCovers
end KeplerHand
