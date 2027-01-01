module

public import KeplerHand.Defs
public import KeplerHand.Trig.Ratio

/-! Section 24, proof of the shell theorem, "Six long edges": marked corners.

A corner `a, b, c` of a walk along contact arcs is *marked* when `c` is obtained from `a` by rotation
about `b` through `C = 2π - 3 A_*`.
* `cos_gapC`, `sin_gapC`: `cos C = -23/27`, `sin C = 10√2/27`.
* `marked_c`, `marked_d`: the two displayed formulas, with `d = √2 (b × a)`.
* `one_marked`, `two_marked`, `three_marked`: `-7/18`, `-47/81`, `233/1458`.
* `walk_five`, `walk_six`, `marks_lt`: the statements on walks of length five, six, and at least five.
* `closing`: the count that ends the paragraph. -/

@[expose] public section

open Real Finset
namespace KeplerHand.Shell

/-! ### Rotation about a unit vector -/

theorem inner3 (x y : V3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- the vector product `a × b` -/
noncomputable def cr (a b : V3) : V3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- rotation of `a` about the unit vector `b` through the angle `θ` -/
noncomputable def rotAbout (b : V3) (θ : ℝ) (a : V3) : V3 :=
  cos θ • a + sin θ • cr b a + ((1 - cos θ) * inner ℝ a b) • b

/-- the gap `C = 2π - 3 A_*` -/
noncomputable def gapC : ℝ := 2 * π - 3 * Astar

theorem cos_gapC : cos gapC = -23 / 27 := by
  unfold gapC
  rw [cos_two_pi_sub, cos_three_mul, trig_cos_Astar]; norm_num
theorem sin_gapC : sin gapC = 10 * √2 / 27 := by
  have h : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  unfold gapC
  rw [sin_two_pi_sub, sin_three_mul, trig_sin_Astar]
  linear_combination (32 * √2 / 27) * h

/-- `b` is a marked corner between `a` and `c` -/
def MarkedCorner (a b c : V3) : Prop := c = rotAbout b gapC a

/-- `d = √2 (b × a)` -/
noncomputable def dv (a b : V3) : V3 := √2 • cr b a

variable {a b c : V3}

/-- `c = ½ b - (23/27)(a - ½ b) + (10/27) d` -/
theorem marked_c (hab : inner ℝ a b = 1 / 2) (h : MarkedCorner a b c) :
    c = (1 / 2 : ℝ) • b - (23 / 27 : ℝ) • (a - (1 / 2 : ℝ) • b) + (10 / 27 : ℝ) • dv a b := by
  rw [h, rotAbout, cos_gapC, sin_gapC, hab]
  unfold dv
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `√2 (c × b) = (23/27) d + (20/27)(a - ½ b)` -/
theorem marked_d (hb : inner ℝ b b = 1) (hab : inner ℝ a b = 1 / 2) (h : MarkedCorner a b c) :
    dv b c = (23 / 27 : ℝ) • dv a b + (20 / 27 : ℝ) • (a - (1 / 2 : ℝ) • b) := by
  rw [marked_c hab h]
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  rw [inner3] at hb hab
  unfold dv cr
  ext i
  fin_cases i
  all_goals
    simp
    first
      | linear_combination (10 / 27 * (a 0 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) - b 0 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2))) * h2 + (20 / 27 * a 0) * hb - (20 / 27 * b 0) * hab
      | linear_combination (10 / 27 * (a 1 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) - b 1 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2))) * h2 + (20 / 27 * a 1) * hb - (20 / 27 * b 1) * hab
      | linear_combination (10 / 27 * (a 2 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) - b 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2))) * h2 + (20 / 27 * a 2) * hb - (20 / 27 * b 2) * hab

/-- Gram's identity for the triple product -/
theorem triple_sq (a b c : V3) : inner ℝ c (cr b a) ^ 2 =
    inner ℝ a a * inner ℝ b b * inner ℝ c c + 2 * inner ℝ a b * inner ℝ b c * inner ℝ a c
      - inner ℝ a a * inner ℝ b c ^ 2 - inner ℝ b b * inner ℝ a c ^ 2 - inner ℝ c c * inner ℝ a b ^ 2 := by
  simp only [inner3, cr]; simp; ring

/-- A point `c` in contact with `b` at the angle `θ ≤ π` from `a`, on the side of `b × a`, is the rotated
`a`. -/
theorem eq_rotAbout {θ : ℝ} (hθ : 0 ≤ sin θ) (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1)
    (hc : inner ℝ c c = 1) (hab : inner ℝ a b = 1 / 2) (hbc : inner ℝ b c = 1 / 2)
    (hac : inner ℝ a c = 1 / 4 + 3 / 4 * cos θ) (hs : 0 ≤ inner ℝ c (cr b a)) : c = rotAbout b θ a := by
  have t := triple_sq a b c
  have e := sin_sq_add_cos_sq θ
  rw [ha, hb, hc, hab, hbc, hac] at t
  have t1 : inner ℝ c (cr b a) = 3 / 4 * sin θ := by
    rw [← sq_eq_sq₀ hs (by positivity), t]; linear_combination (-9 / 16) * e
  have g : inner ℝ (cr b a) (cr b a) = 3 / 4 := by
    have : inner ℝ (cr b a) (cr b a) = inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
      simp only [inner3, cr]; simp; ring
    rw [this, ha, hb, hab]; norm_num
  have o1 : inner ℝ a (cr b a) = 0 := by simp only [inner3, cr]; simp; ring
  have o2 : inner ℝ b (cr b a) = 0 := by simp only [inner3, cr]; simp; ring
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  unfold rotAbout
  rw [hab]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c,
    real_inner_comm a (cr b a), real_inner_comm b (cr b a), real_inner_comm c (cr b a)]
  simp only [ha, hb, hc, hab, hbc, hac, g, o1, o2, t1, conj_trivial]
  linear_combination (-3 / 4) * e

/-- The same for the gap `C`: how a corner is recognized as marked. -/
theorem marked_of_gap (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1) (hc : inner ℝ c c = 1)
    (hab : inner ℝ a b = 1 / 2) (hbc : inner ℝ b c = 1 / 2)
    (hac : inner ℝ a c = 1 / 4 + 3 / 4 * cos gapC) (hs : 0 ≤ inner ℝ c (cr b a)) : MarkedCorner a b c :=
  eq_rotAbout (by rw [sin_gapC]; positivity) ha hb hc hab hbc hac hs

/-! ### Dot products with the first point -/

/-- one marked corner, in the dot products with a fixed point `e` -/
theorem step (e : V3) (hb : inner ℝ b b = 1) (hab : inner ℝ a b = 1 / 2) (h : MarkedCorner a b c) :
    inner ℝ e c = 1 / 2 * inner ℝ e b - 23 / 27 * (inner ℝ e a - 1 / 2 * inner ℝ e b)
        + 10 / 27 * inner ℝ e (dv a b) ∧
      inner ℝ e (dv b c) = 23 / 27 * inner ℝ e (dv a b) + 20 / 27 * (inner ℝ e a - 1 / 2 * inner ℝ e b) := by
  rw [marked_d hb hab h]
  constructor
  · conv_lhs => rw [marked_c hab h]
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
  · simp only [inner_add_right, inner_sub_right, inner_smul_right]

theorem start (a b : V3) : inner ℝ a (dv a b) = 0 := by
  unfold dv; rw [inner_smul_right]; rw [show inner ℝ a (cr b a) = 0 by simp only [inner3, cr]; simp; ring, mul_zero]

variable {p₀ p₁ p₂ p₃ p₄ : V3}

/-- after one marked corner: `-7/18` -/
theorem one_marked (h0 : inner ℝ p₀ p₀ = 1) (h1 : inner ℝ p₁ p₁ = 1) (h01 : inner ℝ p₀ p₁ = 1 / 2)
    (m1 : MarkedCorner p₀ p₁ p₂) : inner ℝ p₀ p₂ = -7 / 18 ∧ inner ℝ p₀ (dv p₁ p₂) = 5 / 9 := by
  obtain ⟨s1, s2⟩ := step p₀ h1 h01 m1
  rw [s1, s2, h0, h01, start]; norm_num

/-- after two marked corners: `-47/81` -/
theorem two_marked (h0 : inner ℝ p₀ p₀ = 1) (h1 : inner ℝ p₁ p₁ = 1) (h2 : inner ℝ p₂ p₂ = 1)
    (h01 : inner ℝ p₀ p₁ = 1 / 2) (h12 : inner ℝ p₁ p₂ = 1 / 2) (m1 : MarkedCorner p₀ p₁ p₂)
    (m2 : MarkedCorner p₁ p₂ p₃) : inner ℝ p₀ p₃ = -47 / 81 ∧ inner ℝ p₀ (dv p₂ p₃) = 80 / 81 := by
  obtain ⟨r1, r2⟩ := one_marked h0 h1 h01 m1
  obtain ⟨s1, s2⟩ := step p₀ h2 h12 m2
  rw [s1, s2, r1, r2, h01]; norm_num

/-- after three marked corners: `233/1458` -/
theorem three_marked (h0 : inner ℝ p₀ p₀ = 1) (h1 : inner ℝ p₁ p₁ = 1) (h2 : inner ℝ p₂ p₂ = 1)
    (h3 : inner ℝ p₃ p₃ = 1) (h01 : inner ℝ p₀ p₁ = 1 / 2) (h12 : inner ℝ p₁ p₂ = 1 / 2)
    (h23 : inner ℝ p₂ p₃ = 1 / 2) (m1 : MarkedCorner p₀ p₁ p₂) (m2 : MarkedCorner p₁ p₂ p₃)
    (m3 : MarkedCorner p₂ p₃ p₄) : inner ℝ p₀ p₄ = 233 / 1458 := by
  obtain ⟨r1, -⟩ := one_marked h0 h1 h01 m1
  obtain ⟨t1, t2⟩ := two_marked h0 h1 h2 h01 h12 m1 m2
  rw [(step p₀ h3 h23 m3).1, t1, t2, r1]; norm_num

/-- two arcs give at least `2 · ¼ - 1 = -½` -/
theorem two_arcs (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1) (hc : inner ℝ c c = 1)
    (hab : inner ℝ a b = 1 / 2) (hbc : inner ℝ b c = 1 / 2) : -(1 / 2) ≤ inner ℝ a c := by
  have := real_inner_self_nonneg (x := a + c - b)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm a b,
    real_inner_comm a c, real_inner_comm b c, ha, hb, hc, hab, hbc] at this
  linarith

/-! ### Closed walks -/

/-- a closed walk of length `k` along contact arcs -/
structure Walk (k : ℕ) (p : ZMod k → V3) : Prop where
  unit : ∀ i, inner ℝ (p i) (p i) = 1
  arc : ∀ i, inner ℝ (p i) (p (i + 1)) = 1 / 2

/-- the corner of the walk at `i` is marked -/
def Mk {k : ℕ} (p : ZMod k → V3) (i : ZMod k) : Prop := MarkedCorner (p (i - 1)) (p i) (p (i + 1))

theorem Mk.at {k : ℕ} {p : ZMod k → V3} {i j l : ZMod k} (h : Mk p j) (hi : i + 1 = j) (hl : j + 1 = l) :
    MarkedCorner (p i) (p j) (p l) := by
  subst hl; subst hi; simpa [Mk] using h

/-- "Two successive corners of a walk of length five are not both marked." -/
theorem walk_five {p : ZMod 5 → V3} (h : Walk 5 p) (i : ZMod 5) : ¬ (Mk p i ∧ Mk p (i + 1)) := by
  rintro ⟨m1, m2⟩
  have e : i + 1 + 1 + 1 + 1 = i - 1 := by
    have : (5 : ZMod 5) = 0 := by decide
    linear_combination this
  have a0 := h.arc (i - 1)
  rw [sub_add_cancel] at a0
  have r := (two_marked (h.unit _) (h.unit _) (h.unit _) a0 (h.arc i) m1 (m2.at rfl rfl)).1
  have a4 := h.arc (i + 1 + 1 + 1)
  rw [e] at a4
  have := two_arcs (h.unit _) (h.unit _) (h.unit _) (h.arc (i + 1 + 1)) a4
  rw [real_inner_comm, r] at this
  norm_num at this

/-- "The six corners of a walk of length six are not all marked." -/
theorem walk_six {p : ZMod 6 → V3} (h : Walk 6 p) : ¬ ∀ i, Mk p i := by
  intro m
  have u := h.unit
  have r := three_marked (u 0) (u 1) (u 2) (u 3) (h.arc 0) (h.arc 1) (h.arc 2)
    ((m 1).at rfl rfl) ((m 2).at rfl rfl) ((m 3).at (l := 4) rfl rfl)
  have s := (one_marked (u 4) (u 5) (h.arc 4) ((m 5).at (l := 0) rfl rfl)).1
  rw [real_inner_comm, r] at s
  norm_num at s

open Classical in
/-- "A walk of length five has at most two marked corners." -/
theorem marks_five {p : ZMod 5 → V3} (h : Walk 5 p) : (univ.filter (Mk p)).card ≤ 2 := by
  have h1 : ∑ i, ((if Mk p i then 1 else 0) + (if Mk p (i + 1) then 1 else 0)) ≤ ∑ _i : ZMod 5, 1 := by
    refine sum_le_sum fun i _ => ?_
    have := walk_five h i
    split_ifs <;> first | omega | tauto
  have h2 : ∑ i, (if Mk p (i + 1) then 1 else 0) = ∑ i, (if Mk p i then 1 else 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod 5)) fun i => if Mk p i then 1 else 0
  have h3 : (univ.filter (Mk p)).card = ∑ i, if Mk p i then 1 else 0 := by rw [card_filter]
  rw [sum_add_distrib, h2, ← h3, sum_const, card_univ, ZMod.card] at h1
  simp only [smul_eq_mul, mul_one] at h1
  omega

open Classical in
/-- "A walk of length six has at most five marked corners." -/
theorem marks_six {p : ZMod 6 → V3} (h : Walk 6 p) : (univ.filter (Mk p)).card ≤ 5 := by
  have := walk_six h
  push Not at this
  obtain ⟨i, hi⟩ := this
  have hs : univ.filter (Mk p) ⊂ (univ : Finset (ZMod 6)) :=
    filter_ssubset.2 ⟨i, mem_univ i, hi⟩
  have := card_lt_card hs
  rw [card_univ, ZMod.card] at this
  omega

open Classical in
/-- A walk of length `k ≥ 5` has fewer than `3 (k - 4)` marked corners. -/
theorem marks_lt {k : ℕ} [NeZero k] (hk : 5 ≤ k) {p : ZMod k → V3} (h : Walk k p) :
    (univ.filter (Mk p)).card < 3 * (k - 4) := by
  obtain rfl | rfl | h7 : k = 5 ∨ k = 6 ∨ 7 ≤ k := by omega
  · have := marks_five h; convert this.trans_lt (by norm_num : 2 < 3 * (5 - 4))
  · have := marks_six h; convert this.trans_lt (by norm_num : 5 < 3 * (6 - 4))
  · have := card_le_univ (univ.filter (Mk p))
    rw [ZMod.card] at this
    omega

/-! ### The end of the count -/

/-- `t = 4f - 48 + r`, from `∑ k f_k = 48`. Here `len w ≥ 3` are the lengths of the walks. -/
theorem triangles_eq {ω : Type*} [Fintype ω] (len : ω → ℕ) (h3 : ∀ w, 3 ≤ len w)
    (h48 : ∑ w, len w = 48) : ((univ.filter fun w => len w = 3).card : ℤ) =
      4 * Fintype.card ω - 48 + ∑ w, ((len w - 4 : ℕ) : ℤ) := by
  have e : ∀ w, (len w : ℤ) = 4 + ((len w - 4 : ℕ) : ℤ) - if len w = 3 then 1 else 0 := by
    intro w; have := h3 w; split_ifs <;> omega
  have h : ((∑ w, len w : ℕ) : ℤ) = 48 := by rw [h48]; rfl
  rw [Nat.cast_sum, sum_congr rfl fun w _ => e w, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith

/-- The end of "Six long edges". `mk w` is the number of marked corners on the walk `w`, `x₃` the
number of points with three triangles, each with one marked corner, `x₁` that of points with one. -/
theorem closing {ω : Type*} [Fintype ω] (len mk : ω → ℕ) {x₁ x₃ : ℕ} (h3 : ∀ w, 3 ≤ len w)
    (h48 : ∑ w, len w = 48) (hf : 14 ≤ Fintype.card ω) (hx3 : x₃ = ∑ w, mk w)
    (hx : (x₃ : ℤ) - x₁ = 3 * (univ.filter fun w => len w = 3).card - 24)
    (m4 : ∀ w, len w ≤ 4 → mk w = 0) (m5 : ∀ w, 5 ≤ len w → mk w < 3 * (len w - 4)) :
    (∀ w, len w = 3 ∨ len w = 4) ∧ (∀ w, mk w = 0) ∧ x₃ = 0 ∧ x₁ = 0 ∧
      (univ.filter fun w => len w = 3).card = 8 ∧ (univ.filter fun w => len w = 4).card = 6 ∧
        Fintype.card ω = 14 := by
  have ht := triangles_eq len h3 h48
  have hm : ∀ w, mk w ≤ 3 * (len w - 4) := fun w => by
    rcases le_or_gt (len w) 4 with h | h
    · rw [m4 w h]; omega
    · exact (m5 w h).le
  have r0 : ∀ w, len w ≤ 4 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := hcon
    have : x₃ < ∑ w, 3 * (len w - 4) := by
      rw [hx3]; exact sum_lt_sum (fun w _ => hm w) ⟨w, mem_univ w, m5 w hw⟩
    rw [← mul_sum] at this
    have h' : (x₃ : ℤ) < 3 * ∑ w, ((len w - 4 : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have hr : ∑ w, ((len w - 4 : ℕ) : ℤ) = 0 := sum_eq_zero fun w _ => by have := r0 w; omega
  have hk : ∀ w, mk w = 0 := fun w => m4 w (r0 w)
  have hx0 : x₃ = 0 := by rw [hx3]; exact sum_eq_zero fun w _ => hk w
  rw [hr] at ht
  have h34 : ∀ w, len w = 3 ∨ len w = 4 := fun w => by have := h3 w; have := r0 w; omega
  have hc := card_filter_add_card_filter_not (s := (univ : Finset ω)) (fun w => len w = 3)
  have h4 : (univ.filter fun w => ¬ len w = 3) = univ.filter fun w => len w = 4 :=
    filter_congr fun w _ => by have := h34 w; omega
  have hx1 := hx
  rw [h4, card_univ] at hc
  rw [hx0] at hx1
  push_cast at hx1
  exact ⟨h34, hk, hx0, by omega, by omega, by omega, by omega⟩

end KeplerHand.Shell
