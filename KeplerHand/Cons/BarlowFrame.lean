/-
Barlow packings in coordinates (Section 24, first paragraph of the proof of Theorem 24.3).

A Barlow packing is given by a frame: generators `a, b` of the layer lattice (length 2, angle π/3), a unit
normal `n`, a base point `p`, and integers `t k` with `t (k+1) = t k ± 1`; the layer number `k` is
`p + ℤ a + ℤ b + (t k / 3)(a + b) + k √(8/3) n`.  The offsets `± (a+b)/3` are the centers of the triangles of
the two orientations.

* `Frame.separated`  : "centers in them are at least 2 apart";
* `Frame.exists_near`: every point of space is within `√2` of a center (end of the proof of Theorem 24.2).
-/
module

public import KeplerHand.Statements

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace KeplerHand.Cons

noncomputable section

/-- The data of a Barlow packing. -/
structure Frame where
  p : V3
  a : V3
  b : V3
  n : V3
  t : ℤ → ℤ
  ha : ‖a‖ = 2
  hb : ‖b‖ = 2
  hab : ⟪a, b⟫ = 2
  hn : ‖n‖ = 1
  han : ⟪a, n⟫ = 0
  hbn : ⟪b, n⟫ = 0
  ht : ∀ k, t (k + 1) = t k + 1 ∨ t (k + 1) = t k - 1

namespace Frame

variable (F : Frame)

/-- The point with coordinates `(x, y, z)` in the basis `a, b, √(8/3) n`. -/
def T (x y z : ℝ) : V3 := x • F.a + y • F.b + (z * √(8 / 3)) • F.n

/-- The center with indices `(m, l, k)`. -/
def pt (q : ℤ × ℤ × ℤ) : V3 :=
  F.p + F.T (q.1 + F.t q.2.2 / 3) (q.2.1 + F.t q.2.2 / 3) q.2.2

/-- The set of centers. -/
def centers : Set V3 := Set.range F.pt

theorem T_sub (x y z x' y' z' : ℝ) : F.T x y z - F.T x' y' z' = F.T (x - x') (y - y') (z - z') := by
  simp only [T]; module

theorem T_add (x y z x' y' z' : ℝ) : F.T x y z + F.T x' y' z' = F.T (x + x') (y + y') (z + z') := by
  simp only [T]; module

theorem norm_T_sq (x y z : ℝ) : ‖F.T x y z‖ ^ 2 = 4 * (x ^ 2 + x * y + y ^ 2) + 8 / 3 * z ^ 2 := by
  have h8 : √(8 / 3 : ℝ) ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
  have haa : ⟪F.a, F.a⟫ = 4 := by rw [real_inner_self_eq_norm_sq, F.ha]; norm_num
  have hbb : ⟪F.b, F.b⟫ = 4 := by rw [real_inner_self_eq_norm_sq, F.hb]; norm_num
  have hnn : ⟪F.n, F.n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hn]; norm_num
  have hba : ⟪F.b, F.a⟫ = 2 := by rw [real_inner_comm]; exact F.hab
  have hna : ⟪F.n, F.a⟫ = 0 := by rw [real_inner_comm]; exact F.han
  have hnb : ⟪F.n, F.b⟫ = 0 := by rw [real_inner_comm]; exact F.hbn
  rw [← real_inner_self_eq_norm_sq]
  simp only [T, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    F.hab, hba, F.han, hna, F.hbn, hnb, haa, hbb, hnn]
  linear_combination z ^ 2 * h8

theorem t_diff (k : ℤ) : F.t (k + 1) - F.t k = 1 ∨ F.t (k + 1) - F.t k = -1 := by
  rcases F.ht k with h | h <;> omega

/-- "Neighboring layers are offset by `2/√3` and `√(8/3)` apart, so centers in them are at least `2` apart." -/
theorem four_le {q q' : ℤ × ℤ × ℤ} (h : q ≠ q') : 4 ≤ ‖F.pt q - F.pt q'‖ ^ 2 := by
  obtain ⟨m, l, k⟩ := q
  obtain ⟨m', l', k'⟩ := q'
  have e : F.pt (m, l, k) - F.pt (m', l', k') =
      F.T ((m + F.t k / 3) - (m' + F.t k' / 3)) ((l + F.t k / 3) - (l' + F.t k' / 3)) (k - k') := by
    rw [← T_sub]; simp only [pt]; abel
  rw [e, norm_T_sq]
  -- one step between neighboring layers
  have step : ∀ u v : ℤ, ∀ s : ℝ, s = 1 ∨ s = -1 →
      (1 : ℝ) / 3 ≤ (u + s / 3) ^ 2 + (u + s / 3) * (v + s / 3) + (v + s / 3) ^ 2 := by
    intro u v s hs
    rcases hs with rfl | rfl
    · have : 0 ≤ u ^ 2 + u * v + v ^ 2 + u + v := by
        by_contra hc
        have : u ^ 2 + u * v + v ^ 2 + u + v ≤ -1 := by omega
        nlinarith [sq_nonneg (2 * u + v + 1), sq_nonneg (3 * v + 1)]
      have : (0 : ℝ) ≤ u ^ 2 + u * v + v ^ 2 + u + v := by exact_mod_cast this
      nlinarith
    · have : 0 ≤ u ^ 2 + u * v + v ^ 2 - u - v := by
        by_contra hc
        have : u ^ 2 + u * v + v ^ 2 - u - v ≤ -1 := by omega
        nlinarith [sq_nonneg (2 * u + v - 1), sq_nonneg (3 * v - 1)]
      have : (0 : ℝ) ≤ u ^ 2 + u * v + v ^ 2 - u - v := by exact_mod_cast this
      nlinarith
  have hcase : k = k' ∨ k = k' + 1 ∨ k' = k + 1 ∨ 2 ≤ k - k' ∨ 2 ≤ k' - k := by omega
  rcases hcase with rfl | rfl | rfl | hk | hk
  · have hne : ¬ (m = m' ∧ l = l') := by rintro ⟨rfl, rfl⟩; exact h rfl
    have : 1 ≤ (m - m') ^ 2 + (m - m') * (l - l') + (l - l') ^ 2 := by
      by_contra hc
      have h0 : (m - m') ^ 2 + (m - m') * (l - l') + (l - l') ^ 2 ≤ 0 := by omega
      have hl : (l - l') ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (m - m') + (l - l')), sq_nonneg (l - l')]
      have hm : (m - m') ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (l - l') + (m - m')), sq_nonneg (m - m')]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hl
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hm
      exact hne ⟨by omega, by omega⟩
    have : (1 : ℝ) ≤ (m - m') ^ 2 + (m - m') * (l - l') + (l - l') ^ 2 := by exact_mod_cast this
    nlinarith
  · have := step (m - m') (l - l') (F.t (k' + 1) - F.t k')
      (by rcases F.t_diff k' with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h)
    push_cast at this ⊢
    nlinarith
  · have := step (m - m') (l - l') (F.t k - F.t (k + 1))
      (by rcases F.t_diff k with h | h
          · right; have : F.t k - F.t (k + 1) = -1 := by omega
            exact_mod_cast this
          · left; have : F.t k - F.t (k + 1) = 1 := by omega
            exact_mod_cast this)
    push_cast at this ⊢
    nlinarith
  all_goals
    have hz : (4 : ℝ) ≤ ((k : ℝ) - k') ^ 2 := by
      have : 4 ≤ (k - k') ^ 2 := by nlinarith
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * ((m + F.t k / 3 : ℝ) - (m' + F.t k' / 3)) + ((l + F.t k / 3) - (l' + F.t k' / 3))),
      sq_nonneg ((l + F.t k / 3 : ℝ) - (l' + F.t k' / 3))]

theorem pt_injective : Function.Injective F.pt := by
  intro q q' h
  by_contra hne
  have := F.four_le hne
  rw [h] at this; norm_num at this

/-- Barlow packings are packings. -/
theorem separated : Separated F.centers := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
  have := F.four_le (q := q) (q' := q') (fun e => h (by rw [e]))
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (F.pt q - F.pt q')]

/-- In the plane, every point is within `2/√3` of the triangular lattice. -/
theorem plane_near (x y : ℝ) : ∃ m l : ℤ,
    4 * ((x - m) ^ 2 + (x - m) * (y - l) + (y - l) ^ 2) ≤ 4 / 3 := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hy0 := Int.floor_le y
  have hy1 := Int.lt_floor_add_one y
  set m := ⌊x⌋
  set l := ⌊y⌋
  obtain ⟨u, hu⟩ : ∃ u, u = x - m := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - l := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  by_cases h : u + v ≤ 1
  · by_contra hc
    push Not at hc
    have h1 := hc m l
    have h2 := hc (m + 1) l
    have h3 := hc m (l + 1)
    push_cast at h2 h3
    rw [show x - (m + 1) = u - 1 by rw [hu]; ring, ← hv] at h2
    rw [show y - (l + 1) = v - 1 by rw [hv]; ring, ← hu] at h3
    rw [← hu, ← hv] at h1
    nlinarith [mul_nonneg u0 (sub_nonneg.2 h2.le), mul_nonneg v0 (sub_nonneg.2 h3.le),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1.le), sq_nonneg (2 * (u - 1/3) + (v - 1/3)),
      sq_nonneg (v - 1/3)]
  · push Not at h
    by_contra hc
    push Not at hc
    have h1 := hc (m + 1) (l + 1)
    have h2 := hc (m + 1) l
    have h3 := hc m (l + 1)
    push_cast at h1 h2 h3
    have e1 : x - (m + 1) = u - 1 := by rw [hu]; ring
    have e2 : y - (l + 1) = v - 1 := by rw [hv]; ring
    rw [e1, e2] at h1
    rw [e1, ← hv] at h2
    rw [e2, ← hu] at h3
    have u1 : 0 ≤ 1 - u := by linarith
    have v1 : 0 ≤ 1 - v := by linarith
    nlinarith [mul_nonneg u1 (sub_nonneg.2 h3.le), mul_nonneg v1 (sub_nonneg.2 h2.le),
      mul_nonneg (by linarith : 0 ≤ u + v - 1) (sub_nonneg.2 h1.le),
      sq_nonneg (2 * (u - 2/3) + (v - 2/3)), sq_nonneg (v - 2/3)]

/-- `a, b, √(8/3) n` span space. -/
theorem T_surj (w : V3) : ∃ x y z, F.T x y z = w := by
  have hli : LinearIndependent ℝ ![F.a, F.b, F.n] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : F.T (g 0) (g 1) (g 2 / √(8/3)) = 0 := by
      rw [← hg, Fin.sum_univ_three]
      have : √(8/3 : ℝ) ≠ 0 := by positivity
      simp [T]
    have h1 := F.norm_T_sq (g 0) (g 1) (g 2 / √(8/3))
    rw [h0, div_pow, Real.sq_sqrt (by norm_num)] at h1
    simp only [norm_zero] at h1
    have q0 : g 0 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * g 1 + g 0), sq_nonneg (g 0), sq_nonneg (g 2)]
    have q1 : g 1 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * g 0 + g 1), sq_nonneg (g 1), sq_nonneg (g 2)]
    have q2 : g 2 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * g 0 + g 1), sq_nonneg (g 1), sq_nonneg (g 2)]
    intro i
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 q0
    · exact pow_eq_zero_iff two_ne_zero |>.1 q1
    · exact pow_eq_zero_iff two_ne_zero |>.1 q2
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
  have : w ∈ Submodule.span ℝ (Set.range ![F.a, F.b, F.n]) := by rw [hsp]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at this
  obtain ⟨c, hc⟩ := this
  refine ⟨c 0, c 1, c 2 / √(8/3), ?_⟩
  rw [← hc, Fin.sum_univ_three]
  have : √(8/3 : ℝ) ≠ 0 := by positivity
  simp [T]

/-- "Every point is within `√(2/3+4/3) = √2` of a center." -/
theorem exists_near (w : V3) : ∃ v ∈ F.centers, dist w v ≤ √2 := by
  obtain ⟨x, y, z, h⟩ := F.T_surj (w - F.p)
  obtain ⟨m, l, hml⟩ := plane_near (x - F.t (round z) / 3) (y - F.t (round z) / 3)
  refine ⟨F.pt (m, l, round z), ⟨_, rfl⟩, ?_⟩
  have hz := abs_sub_round z
  have hz2 : (z - round z) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z - round z)]
  rw [dist_eq_norm]
  have e : w - F.pt (m, l, round z) =
      F.T (x - F.t (round z) / 3 - m) (y - F.t (round z) / 3 - l) (z - round z) := by
    have hw : w = F.p + F.T x y z := by rw [h]; abel
    rw [hw, pt, add_sub_add_left_eq_sub, T_sub]
    congr 1 <;> ring
  apply Real.le_sqrt_of_sq_le
  rw [e, norm_T_sq]
  nlinarith

end Frame

end

end KeplerHand.Cons
