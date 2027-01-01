module

public import KeplerHand.Ch17.RayB
public import KeplerHand.Trig
public import KeplerHand.Trig.Halving

/-! Chapter 17, Section 2 of `PureLift.tex`: `Δ > .1708` for `α₁` at `λ = .6` from
`cot α₁ = (t-XY) Z` and the angle bound of Chapter 9, Section 4 (`angle-ratio.tex`): the start from
the cotangent, eight halvings (`m = 2⁸`) with rational brackets, and `m R(h₊) ≤ δ/√2 ≤ -m R(h₋)`. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set KeplerHand.TrigHalving

/-- rational brackets for `cos t`, `sin t` -/
structure Enc (t cl ch sl sh : ℝ) : Prop where
  ht : |t| < π
  c0 : cl ≤ cos t
  c1 : cos t ≤ ch
  s0 : sl ≤ sin t
  s1 : sin t ≤ sh

theorem sqrt2_br : 14142135623730950 / 10000000000000000 ≤ √2 ∧
    √2 ≤ 14142135623730951 / 10000000000000000 :=
  ⟨le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem ang_mem (a b c : ℝ) : 0 ≤ ang a b c ∧ ang a b c ≤ π := ⟨arccos_nonneg _, arccos_le_pi _⟩

/-- `cot α₁ = (t - XY) Z` -/
theorem cot_ang {a b c : ℝ} (h : TriDots a b c) :
    cos (ang a b c) / sin (ang a b c) = (a - b * c) / √(gramD a b c) := by
  rw [angArctan a b c h, cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos, tan_arctan]

/-- one halving `(C, S) ↦ (C', S/(2C'))` -/
theorem Enc.half {t cl ch sl sh cl' ch' sl' sh' : ℝ} (h : Enc t cl ch sl sh) (a : 0 < cl')
    (b : cl' ^ 2 ≤ (1 + cl) / 2) (c : 0 < ch') (d : (1 + ch) / 2 ≤ ch' ^ 2) (e : 0 ≤ sl')
    (f : sl' * (2 * ch') ≤ sl) (g : sh ≤ sh' * (2 * cl')) : Enc (t / 2) cl' ch' sl' sh' := by
  have k := halve_cos_sin h.ht
  simp only [halve, Prod.mk.injEq] at k
  obtain ⟨k1, k2⟩ := k
  have c0 : cl' ≤ cos (t / 2) := by
    rw [← k1]; exact le_sqrt_of_sq_le (b.trans (by linarith [h.c0]))
  have c1 : cos (t / 2) ≤ ch' := by
    rw [← k1]; exact sqrt_le_iff.2 ⟨c.le, le_trans (by linarith [h.c1]) d⟩
  rw [k1] at k2
  have p : 0 < cos (t / 2) := a.trans_le c0
  have s0 : sl' ≤ sin (t / 2) := by
    rw [← k2, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left c1 e
    linarith [h.s0]
  have sp : 0 ≤ sin (t / 2) := e.trans s0
  refine ⟨?_, c0, c1, s0, ?_⟩
  · rw [abs_div, abs_two]; linarith [h.ht, abs_nonneg t]
  · have q : sin t = sin (t / 2) * (2 * cos (t / 2)) := by rw [← k2]; field_simp
    have : sin (t / 2) * (2 * cl') ≤ sh' * (2 * cl') := by
      have := mul_le_mul_of_nonneg_left c0 sp
      linarith [h.s1]
    exact le_of_mul_le_mul_right this (by linarith)

/-- the start from `z = cot α` -/
theorem enc_start {t X D zl zh rl rh sl sh cl ch s0 s1 : ℝ} (hD : D = gramD t X X)
    (t0 : -1 < t) (t1 : t < 1) (X0 : -1 < X) (X1 : X < 1) (a : 0 < sl) (a1 : sl ^ 2 ≤ D) (a2 : 0 < sh ∧ D ≤ sh ^ 2)
    (b : zl * sl ≤ t - X * X ∧ zl < 0) (b1 : t - X * X ≤ zh * sh ∧ zh < 0)
    (c : 0 < rl ∧ rl ^ 2 ≤ 1 + zh ^ 2) (c1 : 0 < rh ∧ 1 + zl ^ 2 ≤ rh ^ 2)
    (d : 0 ≤ cl ∧ cl * (3 * rh) ≤ zl + 2 * (14142135623730950 / 10000000000000000))
    (d1 : 0 ≤ ch ∧ zh + 2 * (14142135623730951 / 10000000000000000) ≤ ch * (3 * rl))
    (e : 0 ≤ s0 ∧ s0 * (3 * rh) ≤ 1 - 2 * (14142135623730950 / 10000000000000000) * zh ∧ 0 ≤ s1 ∧
      1 - 2 * (14142135623730951 / 10000000000000000) * zl ≤ s1 * (3 * rl)) :
    Enc (ang t X X - Astar) cl ch s0 s1 := by
  have Dp : 0 < D := (pow_pos a 2).trans_le a1
  have T : TriDots t X X := ⟨t0, t1, X0, X1, X0, X1, hD ▸ Dp⟩
  have S0 : sl ≤ √D := le_sqrt_of_sq_le a1
  have S1 : √D ≤ sh := sqrt_le_iff.2 ⟨a2.1.le, a2.2⟩
  have Sp : 0 < √D := a.trans_le S0
  obtain ⟨z, hz⟩ : ∃ z, z = (t - X * X) / √D := ⟨_, rfl⟩
  have z0 : zl ≤ z := by rw [hz, le_div_iff₀ Sp]; nlinarith
  have z1 : z ≤ zh := by rw [hz, div_le_iff₀ Sp]; nlinarith
  have R0 : rl ≤ √(1 + z ^ 2) := le_sqrt_of_sq_le (c.2.trans (by nlinarith))
  have R1 : √(1 + z ^ 2) ≤ rh := sqrt_le_iff.2 ⟨c1.1.le, le_trans (by nlinarith) c1.2⟩
  have Rp := c.1.trans_le R0
  obtain ⟨w0, w1⟩ := sqrt2_br
  have cot := cot_ang T
  rw [← hD, ← hz] at cot
  have tne : (ang t X X) ≠ 0 ∧ (ang t X X) ≠ π := by
    have n : z ≠ 0 := by linarith [b1.2] |> fun h : z < 0 => h.ne
    constructor <;> intro h <;> rw [h] at cot <;> simp at cot <;> exact n cot.symm
  obtain ⟨m0, m1⟩ := ang_mem t X X
  obtain ⟨u, v⟩ := start_cot (lt_of_le_of_ne m0 (Ne.symm tne.1)) (lt_of_le_of_ne m1 tne.2) cot.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := abs_delta_lt_two m0 m1; linarith [pi_gt_three]
  · rw [u, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left R1 d.1; linarith
  · rw [u, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left R0 d1.1; linarith
  · rw [v, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left R1 e.1
    nlinarith [mul_nonneg (sub_nonneg.2 w0) (by linarith : 0 ≤ -z)]
  · rw [v, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left R0 e.2.2.1
    nlinarith [mul_nonneg (sub_nonneg.2 w1) (by linarith : 0 ≤ -z)]

theorem half8 (d : ℝ) : d / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = d / 2 ^ 8 := by ring

/-- `√2 m R(h₊) ≤ δ`, `m = 2⁸` -/
theorem enc_lower {α cl ch sl sh B : ℝ}
    (h : Enc ((α - Astar) / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) cl ch sl sh) (y : ℝ) (hα : 0 ≤ α ∧ α ≤ π)
    (y0 : 0 ≤ y ∧ 0 ≤ sl) (y1 : 4 * y ≤ 1 - ch + 2 * (14142135623730950 / 10000000000000000) * sl)
    (hB : 0 ≤ Rrat y ∧ B ≤ 14142135623730950 / 10000000000000000 * (2 ^ 8 * Rrat y)) :
    B ≤ α - Astar := by
  rw [half8] at h
  have E := (delta_enclosure hα.1 hα.2 (m := 2 ^ 8) (by norm_num)).1
  obtain ⟨w0, w1⟩ := sqrt2_br
  have mem := trig_hval_mem (Astar + (α - Astar) / 2 ^ 8)
  have le1 : (1 - 3 * cos (Astar + (α - Astar) / 2 ^ 8)) / 4 ≤ 1 := by
    linarith [neg_one_le_cos (Astar + (α - Astar) / 2 ^ 8)]
  have e : (1 - 3 * cos (Astar + (α - Astar) / 2 ^ 8)) / 4 =
      ((1 - cos ((α - Astar) / 2 ^ 8)) + 2 * √2 * sin ((α - Astar) / 2 ^ 8)) / 4 := by
    rw [cos_add, trig_cos_Astar, trig_sin_Astar]; ring
  rw [e] at mem le1
  have yl : y ≤ ((1 - cos ((α - Astar) / 2 ^ 8)) + 2 * √2 * sin ((α - Astar) / 2 ^ 8)) / 4 := by
    have := mul_le_mul w0 h.s0 y0.2 (sqrt_nonneg 2)
    linarith [h.c1]
  have R := rratMono.monotoneOn ⟨by linarith, yl.trans le1⟩ ⟨mem, le1⟩ yl
  refine hB.2.trans (le_trans ?_ E)
  exact mul_le_mul w0 (by linarith) (by linarith) (sqrt_nonneg 2)

/-- `δ ≤ -√2 m R(h₋)`, `m = 2⁸` -/
theorem enc_upper {α cl ch sl sh B : ℝ}
    (h : Enc ((α - Astar) / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) cl ch sl sh) (y : ℝ) (hα : 0 ≤ α ∧ α ≤ π)
    (y0 : -(1 / 2) ≤ y ∧ 0 ≤ sh) (y1 : 4 * y ≤ 1 - ch - 2 * (14142135623730951 / 10000000000000000) * sh)
    (hB : Rrat y ≤ 0 ∧ 14142135623730951 / 10000000000000000 * -(2 ^ 8 * Rrat y) ≤ B) :
    α - Astar ≤ B := by
  rw [half8] at h
  have E := (delta_enclosure hα.1 hα.2 (m := 2 ^ 8) (by norm_num)).2.1
  obtain ⟨w0, w1⟩ := sqrt2_br
  have mem := trig_hval_mem (Astar - (α - Astar) / 2 ^ 8)
  have le1 : (1 - 3 * cos (Astar - (α - Astar) / 2 ^ 8)) / 4 ≤ 1 := by
    linarith [neg_one_le_cos (Astar - (α - Astar) / 2 ^ 8)]
  have e : (1 - 3 * cos (Astar - (α - Astar) / 2 ^ 8)) / 4 =
      ((1 - cos ((α - Astar) / 2 ^ 8)) - 2 * √2 * sin ((α - Astar) / 2 ^ 8)) / 4 := by
    rw [cos_sub, trig_cos_Astar, trig_sin_Astar]; ring
  rw [e] at mem le1
  have yl : y ≤ ((1 - cos ((α - Astar) / 2 ^ 8)) - 2 * √2 * sin ((α - Astar) / 2 ^ 8)) / 4 := by
    have k1 := mul_le_mul_of_nonneg_left h.s1 (sqrt_nonneg 2)
    have k2 := mul_le_mul_of_nonneg_right w1 y0.2
    linarith [h.c1]
  have R := rratMono.monotoneOn ⟨y0.1, yl.trans le1⟩ ⟨mem, le1⟩ yl
  refine E.trans (le_trans ?_ hB.2)
  have k1 := mul_le_mul_of_nonneg_left (neg_le_neg (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ) ≤ 2 ^ 8))) (sqrt_nonneg 2)
  have k2 := mul_le_mul_of_nonneg_right w1 (by linarith [hB.1] : 0 ≤ -(2 ^ 8 * Rrat y))
  linarith

/-- halvings for `a0` -/
theorem a0_start : Enc (ang (-26 / 135) (1 / 2) (1 / 2) - Astar) (564434191907394987 / 1000000000000000000) (564434191909394987 / 1000000000000000000) (51592379335331369 / 62500000000000000) (51592379335456369 / 62500000000000000) := by
  refine enc_start (D := (13363 / 36450)) (zl := (-91371538226243247 / 125000000000000000)) (zh := (-45685769113121611 / 62500000000000000)) (rl := (154834614985892097 / 125000000000000000)) (rh := (154834614985894597 / 125000000000000000))
    (sl := (605484761973550701 / 1000000000000000000)) (sh := (302742380986775353 / 500000000000000000)) (by unfold gramD; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
theorem a0_bd : ang (-26 / 135) (1 / 2) (1 / 2) - Astar ≤ (97104869 / 100000000) := by
  have h0 := a0_start
  have h1 := h0.half (cl' := (176886075874128373 / 200000000000000000)) (ch' := (884430379371207203 / 1000000000000000000)) (sl' := (93334431812731499 / 200000000000000000)) (sh' := (58334019883135809 / 125000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.half (cl' := (97067769608934609 / 100000000000000000)) (ch' := (970677696089491697 / 1000000000000000000)) (sl' := (24038471314614023 / 100000000000000000)) (sh' := (60096178286728091 / 250000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.half (cl' := (992642356563869907 / 1000000000000000000)) (ch' := (992642356563906581 / 1000000000000000000)) (sl' := (121083243907829453 / 1000000000000000000)) (sh' := (60541621954111429 / 500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.half (cl' := (998158894305879013 / 1000000000000000000)) (ch' := (998158894305888201 / 1000000000000000000)) (sl' := (60653291073476723 / 1000000000000000000)) (sh' := (1213065821473487 / 20000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := h4.half (cl' := (15617806525007701 / 15625000000000000)) (ch' := (199907923520099033 / 200000000000000000)) (sl' := (15170306910665937 / 500000000000000000)) (sh' := (15170306910715403 / 500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := h5.half (cl' := (499942448887931107 / 500000000000000000)) (ch' := (124985612221982849 / 125000000000000000)) (sl' := (7586026623869739 / 500000000000000000)) (sh' := (7586026623894481 / 500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := h6.half (cl' := (39998848961197493 / 40000000000000000)) (ch' := (999971224029937473 / 1000000000000000000)) (sl' := (7586244925426599 / 1000000000000000000)) (sh' := (1517248985090269 / 200000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := h7.half (cl' := (999992805981607379 / 1000000000000000000)) (ch' := (999992805981607419 / 1000000000000000000)) (sl' := (379314975070237 / 100000000000000000)) (sh' := (3793149750714747 / 1000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact enc_upper h8 (-53607268123766294863567076034397 / 20000000000000000000000000000000000) (ang_mem _ _ _) (by norm_num) (by norm_num) (by unfold Rrat; norm_num)
/-- halvings for `a1` -/
theorem a1_start : Enc (ang (-247 / 6750) (63 / 100) (63 / 100) - Astar) (415890819113005447 / 1000000000000000000) (415890819115005447 / 1000000000000000000) (454707275776092781 / 500000000000000000) (454707275777092781 / 500000000000000000) := by
  refine enc_start (D := (160210309 / 911250000)) (zl := (-10338445017486813 / 10000000000000000)) (zh := (-10338445017486811 / 10000000000000000)) (rl := (1438344344653237101 / 1000000000000000000)) (rh := (1438344344653257101 / 1000000000000000000))
    (sl := (83860308171948077 / 200000000000000000)) (sh := (41930154085974039 / 100000000000000000)) (by unfold gramD; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
theorem a1_bd : (114187417 / 100000000) ≤ ang (-247 / 6750) (63 / 100) (63 / 100) - Astar := by
  have h0 := a1_start
  have h1 := h0.half (cl' := (105174364862928243 / 125000000000000000)) (ch' := (420697459452010099 / 500000000000000000)) (sl' := (540420753156416739 / 1000000000000000000)) (sh' := (540420753157986929 / 1000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.half (cl' := (59970613228340877 / 62500000000000000)) (ch' := (191905962330721773 / 200000000000000000)) (sl' := (281607067645496521 / 1000000000000000000)) (sh' := (140803533823180087 / 500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.half (cl' := (494915373025208981 / 500000000000000000)) (ch' := (98983074605045707 / 100000000000000000)) (sl' := (71125055664602853 / 500000000000000000)) (sh' := (17781263916205949 / 125000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.half (cl' := (498727223295763397 / 500000000000000000)) (ch' := (997454446591536599 / 1000000000000000000)) (sl' := (71306570347797523 / 1000000000000000000)) (sh' := (35653285174009867 / 500000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := h4.half (cl' := (999363409023846237 / 1000000000000000000)) (ch' := (999363409023848693 / 1000000000000000000)) (sl' := (2229749761946203 / 62500000000000000)) (sh' := (7135199238250103 / 200000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := h5.half (cl' := (999840839589943493 / 1000000000000000000)) (ch' := (99984083958994411 / 100000000000000000)) (sl' := (17840837650605833 / 1000000000000000000)) (sh' := (1784083765066149 / 100000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := h6.half (cl' := (499980104552914121 / 500000000000000000)) (ch' := (2499900522764571 / 2500000000000000)) (sl' := (2230193447717189 / 250000000000000000)) (sh' := (892077379089659 / 100000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := h7.half (cl' := (199998010445395593 / 200000000000000000)) (ch' := (999990052226978007 / 1000000000000000000)) (sl' := (4460431266792199 / 1000000000000000000)) (sh' := (4460431266806119 / 1000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact enc_lower h8 (1262595255608305833017334697181 / 400000000000000000000000000000000) (ang_mem _ _ _) (by norm_num) (by norm_num) (by unfold Rrat; norm_num)

/-! ### The three printed values at `λ = .6` -/

theorem delta_gt : 1708 / 10000 < ang (tb (3 / 5) (13 / 50)) (xb (13 / 50)) (xb (13 / 50))
    - ang (tb (3 / 5) 0) (xb 0) (xb 0) := by
  have a := a0_bd; have b := a1_bd
  have e1 : tb (3 / 5) (13 / 50) = (-247 / 6750) := by unfold tb; norm_num
  have e2 : xb (13 / 50) = 63 / 100 := by unfold xb; norm_num
  have e3 : tb (3 / 5) 0 = (-26 / 135) := by unfold tb; norm_num
  have e4 : xb 0 = 1 / 2 := by unfold xb; norm_num
  rw [e1, e2, e3, e4]; norm_num at a b ⊢; linarith

/-- `Z ≤ r` from `1 ≤ r² D` -/
theorem Zb_le {l v r : ℝ} (hr : 0 < r) (hD : 0 < Db l v) (h : 1 ≤ r ^ 2 * Db l v) : Zb l v ≤ r := by
  have s := sqrt_pos.2 hD
  unfold Zb; rw [inv_le_comm₀ s hr]
  refine le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
/-- `α̇₁ = .26 Z P` at `0` and at `1` -/
theorem dot0_lt : 13 / 50 * (Zb (3 / 5) 0 * Pf (3 / 5) 0) < 838 / 10000 := by
  have e : Pf (3 / 5) 0 = 79 / 405 := by unfold Pf; norm_num
  have := Zb_le (l := 3 / 5) (v := 0) (r := 1652 / 1000) (by norm_num)
    (by unfold Db gramD tb xb; norm_num) (by unfold Db gramD tb xb; norm_num)
  rw [e]; linarith
theorem dot1_lt : 13 / 50 * (Zb (3 / 5) (13 / 50) * Pf (3 / 5) (13 / 50)) < 2994 / 10000 := by
  have p : 0 < Pf (3 / 5) (13 / 50) := by unfold Pf; norm_num
  have h := mul_le_mul_of_nonneg_right (Zb_le (l := 3 / 5) (v := 13 / 50) (r := (59623 / 25000)) (by norm_num)
    (by unfold Db gramD tb xb; norm_num) (by unfold Db gramD tb xb; norm_num)) p.le
  have : 13 / 50 * ((59623 / 25000) * Pf (3 / 5) (13 / 50)) < 2994 / 10000 := by unfold Pf; norm_num
  linarith

end KeplerHand.Ch17
