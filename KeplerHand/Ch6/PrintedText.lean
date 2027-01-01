module

public import KeplerHand.Ch6
public import KeplerHand.Ch3B.FreeHH

/-! Section 6 ("Two choices of a supported triangle"): printed formulas, numbers and claims that the
proof uses in another form or only inside a longer proof. -/

@[expose] public section

open Real Finset
namespace KeplerHand.Ch6
open Ch2 (Lab ct)
open Ch2.Lab

/-! ### A second transfer inequality -/

/-- "Write `D_e` for this nonnegative transfer." -/
theorem transfer_nonneg {b c t : ℝ} (h : t ≤ ct b c) : 0 ≤ 0.325 * (ct b c - t) :=
  mul_nonneg (by norm_num) (sub_nonneg.2 h)

/-- "For `HLL` the new term relative to `FLL` is `u_H (.180 + .26 (α_H - A))`." -/
theorem hll_new_term (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) :
    R H L L u₁ u₂ u₃ t₁ t₂ t₃ - R F L L u₁ u₂ u₃ t₁ t₂ t₃ =
      u₁ * (0.180 + 0.26 * (ang t₁ t₂ t₃ - Astar)) := by
  simp only [R, term, W, priceN, C, sg]; push_cast; ring

/-- "Compared with (S1) there is a gain of `a (.233 - .26 (Z - A)) + .03 (c(1+b,1+c) - t)`." -/
theorem hhl_gain (a b c t X Y : ℝ) :
    R L H H a b c t X Y - Supported.score 0.295 Supported.pr3 .L .H .H a b c t X Y =
      a * (0.233 - 0.26 * (ang t X Y - Astar)) + 0.03 * (contact (1 + b) (1 + c) - t) := by
  simp [R, term, W, priceN, C, sg, ct, cedge_FL, cedge_LF, Supported.score, Supported.Wt,
    Supported.Cf, Supported.Tf, Supported.pr3]
  ring

/-- "`t ≤ .63² + .6031 cos Z` by the cosine rule", for `Z > 2`. -/
theorem cosine_rule_bound (H : TrigFacts) {a b c : ℝ} (hd : TriDots a b c) (hb : |b| ≤ 0.63)
    (hc : |c| ≤ 0.63) (hZ : 2 < ang a b c) (hZ' : ang a b c ≤ π) :
    a ≤ 0.63 ^ 2 + 0.6031 * cos (ang a b c) := by
  have hb' := abs_le.1 hb; have hc' := abs_le.1 hc
  have hcos := H.cosAng a b c hd
  have hb2 : 0.6031 ≤ 1 - b ^ 2 := by nlinarith
  have hc2 : 0.6031 ≤ 1 - c ^ 2 := by nlinarith
  have hP : 0.6031 ≤ √(1 - b ^ 2) * √(1 - c ^ 2) := by
    rw [← sqrt_mul (by linarith)]
    apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 hc2)]
  have hPpos : 0 < √(1 - b ^ 2) * √(1 - c ^ 2) := by linarith
  have hpi := Real.pi_gt_d6; have hpi' := Real.pi_lt_d6
  have hneg : cos (ang a b c) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hbc : b * c ≤ 0.3969 := by
    have := abs_mul b c
    have h3 : |b| * |c| ≤ 0.63 * 0.63 := mul_le_mul hb hc (abs_nonneg _) (by norm_num)
    have := le_abs_self (b * c)
    linarith
  have h1 : a = b * c + √(1 - b ^ 2) * √(1 - c ^ 2) * cos (ang a b c) := by
    rw [hcos, mul_div_cancel₀ _ hPpos.ne']; ring
  nlinarith

/-- `.63/√.6031 √(.37/1.63)` is the cosine of the cap, and two caps make `2.348`. -/
theorem two_caps : (2.348 : ℝ) = 2 * 1.174 ∧ (1 - 0.63 ^ 2 : ℝ) = 0.6031 := by norm_num

/-- "Above the switch `F ∂_t R` is bounded by" a negative number, for `a + 2y ≤ .26`. -/
theorem above_switch {a y : ℝ} (_ha : 0 ≤ a) (hy : 0 ≤ y) (h : a + 2 * y ≤ 0.26) :
    -1.46 - 0.26 * a + 1.006 + 1.006 * a + 0.526 * y + 0.012 + 0.325 * 0.75 < 0 := by
  linarith

/-- "Compared with (S4) the constant term increases by `.077 (a + 2y) - .03 (c - v)`": the value at the
right position with price `.875` and transfer `.325`, against `.798` and `.295`. -/
theorem constant_term_change (w b c a C X Y : ℝ) :
    Supported.VHH w (0.875 * a + 0.875 * (b + c)) (-0.325) b c C X Y (X + Y - 1) -
      Supported.VHH w (0.798 * a + 0.798 * (b + c)) (-0.295) b c C X Y (X + Y - 1) =
      0.077 * (a + 2 * ((b + c) / 2)) - 0.03 * (contact (1 + b) (1 + c) - (X + Y - 1)) := by
  unfold Supported.VHH; ring

/-- "the slope decreases by `.03 F₀`" -/
theorem slope_change (M q F₀ : ℝ) : (M - 2.66 * q + -0.295 * F₀) - (M - 2.66 * q + -0.325 * F₀) =
    0.03 * F₀ := by ring

open Supported in
/-- "`c(1+b,1+c) ≤ .5 + y`, `v ≥ a + y - 3ay`", and "`√2 F₀ ≥ 1 - v/2 - 1.325 v²`, since `y ≤ v`",
"`.707 - .61 v ≤ F₀ ≤ .7072`". -/
theorem right_position {a b c X Y : ℝ} (h : Two a b c X Y) :
    a + (b + c) / 2 - 3 * (a * ((b + c) / 2)) ≤ X + Y - 1 ∧ (b + c) / 2 ≤ X + Y - 1 ∧
    1 - (X + Y - 1) / 2 - 1.325 * (X + Y - 1) ^ 2 ≤ √2 * √(gramD (X + Y - 1) X Y) ∧
    0.707 - 0.61 * (X + Y - 1) ≤ √(gramD (X + Y - 1) X Y) ∧
    √(gramD (X + Y - 1) X Y) ≤ 0.7072 := by
  have h0 := h.v0; have h1 := h.v1
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  obtain ⟨f0, f1⟩ := F0_par h
  have hyv : (b + c) / 2 ≤ X + Y - 1 := h.vy
  have hy2 : ((b + c) / 2) ^ 2 ≤ (X + Y - 1) ^ 2 := by gcongr
  have k : 1 - (X + Y - 1) / 2 - 1.325 * (X + Y - 1) ^ 2 ≤ √2 * √(gramD (X + Y - 1) X Y) := by
    linarith
  have hh : (X + Y - 1) ^ 2 ≤ 0.26 * (X + Y - 1) := by nlinarith
  have l0 : 0 ≤ 1 - (X + Y - 1) / 2 - 1.325 * (X + Y - 1) ^ 2 := by nlinarith
  obtain ⟨g0, g1⟩ := F0_dec h0 h1 rfl (sqrt_nonneg _) k f1 l0
  refine ⟨by linarith [h.vlo], hyv, k, by nlinarith, by nlinarith⟩

/-- "`.74 (.0303 + .0183 y) < .02494 + .12 y`" and "`.0086 + .60 (.02722) = .024932 < .02494`" -/
theorem final_numbers {y : ℝ} (hy : 0 ≤ y) : 0.74 * (0.0303 + 0.0183 * y) < 0.02494 + 0.12 * y ∧
    (0.0086 + 0.60 * 0.02722 : ℝ) = 0.024932 ∧ (0.024932 : ℝ) < 0.02494 :=
  ⟨by linarith, by norm_num, by norm_num⟩

/-! ### The two choices in the hexagon -/

/-- `S_i`, index modulo six. The labels are `P Q X Y = 0 1 2 3`, `S₀,…,S₅ = 4,…,9`, `D M E = 10 11 12`. -/
def Sv (i : Fin 6) : Fin 13 := ⟨i.1 + 4, by omega⟩

/-- The printed description of the faces, for `v = 2, 3`. -/
def beltFaces (v : ℕ) : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 1, 3}} ∪
  (({(2, 1), (3, -1)} : Finset (Fin 13 × Fin 6)).biUnion fun p =>
    {{0, p.1, Sv p.2}, {1, p.1, Sv (2 * p.2)}, {p.1, Sv p.2, Sv (2 * p.2)}, {0, Sv 0, Sv p.2},
      {1, Sv 3, Sv (2 * p.2)}}) ∪
  ((univ.filter fun i : Fin 6 => i.1 < v).image fun i => {10, Sv i, Sv (i + 1)}) ∪
  ((univ.filter fun i : Fin 6 => 3 ≤ i.1).image fun i => {12, Sv i, Sv (i + 1)}) ∪
  {{11, 10, Sv 0}, {11, 12, Sv 0}, {11, 10, Sv (Fin.ofNat 6 v)}, {11, 12, Sv 3}} ∪
  (if v = 2 then {{11, Sv 2, Sv 3}} else ∅)

theorem beltFaces_two : beltFaces 2 = hex2Faces := by decide +kernel
theorem beltFaces_three : beltFaces 3 = hex3Faces := by decide +kernel

/-- `X, Y` have degree four and are opposite one another across `PQ`; `P, Q` are opposite `S₀, S₃`. -/
theorem belt_positions : ∀ v ∈ ({2, 3} : Finset ℕ), dF (beltFaces v) 2 = 4 ∧
    dF (beltFaces v) 3 = 4 ∧ {0, 1, 2} ∈ beltFaces v ∧ {0, 1, 3} ∈ beltFaces v ∧
    (∃ f ∈ beltFaces v, 0 ∈ f ∧ Sv 0 ∈ f) ∧ ∃ f ∈ beltFaces v, 1 ∈ f ∧ Sv 3 ∈ f := by
  decide +kernel

/-- a marking is allowed: `x y z` is a face and `o` is adjacent to none of its corners -/
def MarkOK (F : Finset (Finset (Fin 13))) (x y z o : Fin 13) : Prop :=
  {x, y, z} ∈ F ∧ o ∉ ({x, y, z} : Finset (Fin 13)) ∧ ∀ f ∈ F, o ∈ f → x ∉ f ∧ y ∉ f ∧ z ∉ f
instance (F x y z o) : Decidable (MarkOK F x y z o) := by unfold MarkOK; infer_instance

set_option maxRecDepth 1000000 in
/-- "The list shows that both markings are allowed": `P S₀ S₅` with `S_v`, then `Q S₂ S₃` with `S₀`. -/
theorem markings_allowed : ∀ v ∈ ({2, 3} : Finset ℕ),
    MarkOK (beltFaces v) 0 (Sv 0) (Sv 5) (Sv (Fin.ofNat 6 v)) ∧
    MarkOK (beltFaces v) 1 (Sv 2) (Sv 3) (Sv 0) := by decide +kernel

set_option maxRecDepth 1000000 in
/-- "They each mark three vertices of degree six and one of degree five." -/
theorem markings_degrees : ∀ v ∈ ({2, 3} : Finset ℕ),
    (∀ M ∈ ({{0, Sv 0, Sv 5, Sv (Fin.ofNat 6 v)}, {1, Sv 2, Sv 3, Sv 0}} : Finset (Finset (Fin 13))),
      M.card = 4 ∧ (M.filter fun i => dF (beltFaces v) i = 6).card = 3 ∧
        (M.filter fun i => dF (beltFaces v) i = 5).card = 1) := by decide +kernel

/-- "Indeed there are `r` faces with two marked neighbors and `2(k - r)` with just one." -/
theorem marked_face_counts (l : Fin 13 → Lab) (F : Finset (Finset (Fin 13))) (hF : Closed F)
    (i : Fin 13) :
    ((F.filter (i ∈ ·)).filter fun f => nF l i f = 2).card = rF l F i ∧
    ((F.filter (i ∈ ·)).filter fun f => nF l i f = 1).card = 2 * (kF l F i - rF l F i) := by
  have h2 : ∀ f ∈ F.filter (i ∈ ·), nF l i f ≤ 2 ∧
      (nF l i f = 2 ↔ ∀ a ∈ f, a ≠ i → l a ≠ L) := by
    intro f hf
    obtain ⟨a, b, hai, hbi, hab, hfe, he⟩ := face_cases hF hf
    rw [nF_pair hab he, r_iff he]
    by_cases h1 : l a = L <;> by_cases h2 : l b = L <;> simp [h1, h2]
  have e2 : ((F.filter (i ∈ ·)).filter fun f => nF l i f = 2).card = rF l F i := by
    unfold rF; congr 1; exact filter_congr fun f hf => (h2 f hf).2
  have s := sum_nF l F hF i
  have e : ∑ f ∈ F.filter (i ∈ ·), nF l i f =
      ((F.filter (i ∈ ·)).filter fun f => nF l i f = 1).card +
        2 * ((F.filter (i ∈ ·)).filter fun f => nF l i f = 2).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    have := (h2 f hf).1
    interval_cases nF l i f <;> simp
  exact ⟨e2, by omega⟩

/-- "Consequently the averaged right side is at most `3.940 U`", for both hexagons. -/
theorem averaged_right (hA : AstarBounds) (u : Fin 13 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, (Mform (l2a i) (dF hex2Faces i) (kF l2a hex2Faces i) (rF l2a hex2Faces i) +
      Mform (l2b i) (dF hex2Faces i) (kF l2b hex2Faces i) (rF l2b hex2Faces i)) / 2 * u i ≤
        3.940 * ∑ i, u i ∧
    ∑ i, (Mform (l3a i) (dF hex3Faces i) (kF l3a hex3Faces i) (rF l3a hex3Faces i) +
      Mform (l3b i) (dF hex3Faces i) (kF l3b hex3Faces i) (rF l3b hex3Faces i)) / 2 * u i ≤
        3.940 * ∑ i, u i := by
  constructor <;> rw [mul_sum] <;> refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hu i)
  · exact (mean2 hA i).trans (tab2_le i)
  · exact (mean3 hA i).trans (tab3_le i)

end KeplerHand.Ch6
