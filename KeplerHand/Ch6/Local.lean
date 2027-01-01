module

public import KeplerHand.Contracts.Ch6
public import KeplerHand.Contracts.SupportedDefs
public import KeplerHand.Contracts.Trig
public import KeplerHand.Contracts.Numerics

/-! Chapter 6, Section 1: the second transfer inequality (B1), from the local lemma of
Chapter 2, (S1) and the free-side estimates of Chapter 3. -/

@[expose] public section

open Real
namespace KeplerHand.Ch6
open Ch2 (Lab ct)

/-- The trigonometric facts used here; all are contracts of the Trig and Numerics parts. -/
structure TrigFacts : Prop where
  height : Height63
  dots : TriDotsOfLe
  angLower : AngLower
  cosAng : CosAng
  sgnRange : SgnRange
  sinSgn : SinSgn
  small : ContactSmall
  bounds : ContactBounds
  astar : AstarBounds

/-- Height bound, in the form used below. -/
lemma height_form {a b c : ℝ} (hh : HeightGe 0.63 a b c) :
    0.3969 * gramM2 a b c ≤ 0.6031 * gramD a b c := by
  have := hh.2; unfold gramM2; norm_num at this ⊢; linarith

/-- "Each of the two signed angles making up `Z` is at most `arccos(...) < 1.174`": the bound on
the cosine of a signed angle by the height bound. -/
lemma cos_sgn_ge (H : TrigFacts) {a b c : ℝ} (hd : TriDots a b c)
    (hD : 0.3969 * gramM2 a b c ≤ 0.6031 * gramD a b c) (ha : a ≤ 0.63) :
    0.63 / √0.6031 * √(0.37 / 1.63) ≤ cos (sgnAng a b c) := by
  obtain ⟨-, hc⟩ := H.sinSgn a b c hd
  have h1 := hd.lo₁; have h2 := hd.hi₂; have h3 := hd.hi₃
  have hbc : 0 < (1 - b) * (1 - c) := mul_pos (by linarith) (by linarith)
  have hE : 0 < 2 * (1 + a) * (1 - b) * (1 - c) := by
    have := mul_pos (mul_pos two_pos (by linarith : 0 < 1 + a)) hbc
    linarith
  have hr := H.sgnRange a b c hd
  have hcos0 : 0 < cos (sgnAng a b c) := cos_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
  apply le_of_sq_le_sq _ hcos0.le
  rw [mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num), hc, div_pow,
    sq_sqrt hd.pos.le, sq_sqrt hE.le, le_div_iff₀ hE]
  have h5 : 0 ≤ (0.63 - a) * ((1 - b) * (1 - c)) := mul_nonneg (by linarith) hbc.le
  unfold gramM2 at hD
  norm_num at hD h5 ⊢
  nlinarith

/-- `arccos(.63/√.6031 √(.37/1.63)) < 1.174`. -/
lemma cap_value : arccos (0.63 / √0.6031 * √(0.37 / 1.63)) < 1.174 := by
  have hpi := Real.pi_gt_d6; have hpi' := Real.pi_lt_d6
  have h6 : cos (1.174 : ℝ) = sin (π / 2 - 1.174) := (sin_pi_div_two_sub _).symm
  have h9 : sin (π / 2 - 1.174) ≤ sin 0.396797 :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h10 := sin_lt_sub_cube_add_pow_five (x := 0.396797) (by norm_num)
  have h0 : (0:ℝ) ≤ 0.63 / √0.6031 * √(0.37 / 1.63) := by positivity
  have h11 : (0.38649 : ℝ) < 0.63 / √0.6031 * √(0.37 / 1.63) := by
    apply lt_of_pow_lt_pow_left₀ 2 h0
    rw [mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]; norm_num
  have h12 : cos (1.174 : ℝ) < 0.63 / √0.6031 * √(0.37 / 1.63) := by
    norm_num at h10 h6 h9 h11 ⊢; linarith
  by_contra h
  replace h := not_lt.1 h
  have h1 : 0.63 / √0.6031 * √(0.37 / 1.63) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]; norm_num
  have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (arccos_le_pi _) h
  rw [cos_arccos (by linarith) h1] at this
  linarith

/-- The printed angle cap. -/
lemma sgn_cap (H : TrigFacts) {a b c : ℝ} (hd : TriDots a b c)
    (hD : 0.3969 * gramM2 a b c ≤ 0.6031 * gramD a b c) (ha : a ≤ 0.63) :
    sgnAng a b c < 1.174 := by
  rcases le_or_gt (sgnAng a b c) 0 with h0 | h0
  · linarith
  have hr := (H.sgnRange a b c hd).2
  have h := arccos_le_arccos (cos_sgn_ge H hd hD ha)
  rw [arccos_cos h0.le (by linarith [pi_pos])] at h
  exact h.trans_lt cap_value

/-- The expression to be checked for `HHL`, as a function of the angle `Z` at `L`. -/
noncomputable def capFn (Z : ℝ) : ℝ :=
  0.233 - 0.26 * (Z - Astar) + 0.03 / 0.26 * (0.5 - 0.63 ^ 2 - 0.6031 * cos Z)

/-- "This decreases." -/
lemma capFn_anti : StrictAnti capFn := by
  intro x y hxy
  have h := abs_cos_sub_cos_le x y
  rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 hxy)] at h
  have h1 := le_abs_self (cos x - cos y)
  have : capFn x - capFn y = 0.26 * (y - x) - 0.03 / 0.26 * 0.6031 * (cos x - cos y) := by
    unfold capFn; ring
  have : 0 < capFn x - capFn y := by rw [this]; norm_num; linarith
  linarith

/-- "and exceeds `.003` at `Z = 2.348`." -/
lemma capFn_end (hA : AstarBounds) : 0.003 < capFn 2.348 := by
  have hA1 := hA.1
  have hpi := Real.pi_gt_d6; have hpi' := Real.pi_lt_d6
  have hc4 : cos (2.348 : ℝ) ≤ -0.7012 := by
    have h6 : cos (2.348 : ℝ) = - sin (2.348 - π / 2) := by
      rw [sin_sub_pi_div_two]; ring
    have h9 : sin 0.777203 ≤ sin (2.348 - π / 2) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h10 := sum_lt_sin_of_pos (x := 0.777203) (by norm_num) (n := 4) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h10
    norm_num at h6 h9 ⊢
    linarith
  unfold capFn
  norm_num at hc4 hA1 ⊢
  linarith

/-- The gain at the corner `L` of an `HHL` face compared with (S1). `a` is the opposite dot,
`x` the lift at the corner, `y z` the lifts on the `HH` edge. -/
lemma gainL (H : TrigFacts) {a b c x y z : ℝ} (hd : TriDots a b c)
    (hD : 0.3969 * gramM2 a b c ≤ 0.6031 * gramD a b c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z ≤ 0.26) (ha : a ≤ ct y z) (hb : |b| ≤ 0.63) (hc : |c| ≤ 0.63) :
    0 ≤ x * (0.233 - 0.26 * (ang a b c - Astar)) + 0.03 * (ct y z - a) := by
  obtain ⟨hA1, hA2⟩ := H.astar
  rcases le_or_gt (ang a b c) 2 with hZ | hZ
  · have : 0 ≤ x * (0.233 - 0.26 * (ang a b c - Astar)) := mul_nonneg hx (by linarith)
    linarith
  have hb' := abs_le.1 hb; have hc' := abs_le.1 hc
  have hZ2 : ang a b c < 2.348 := by
    rw [ang_eq_sgn]
    have h1 := sgn_cap H hd.rot (by rw [gramM2_rot, gramD_rot]; exact hD) hb'.2
    have h2 := sgn_cap H hd.rot.rot (by
      rw [gramM2_rot, gramD_rot, gramM2_rot, gramD_rot]; exact hD) hc'.2
    linarith
  have hct : 0.5 ≤ ct y z :=
    (H.bounds y z hy (by linarith) hz (by linarith)).2.2.2.2.1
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
  have hta : a ≤ 0.3969 + 0.6031 * cos (ang a b c) := by
    have h1 : a = b * c + √(1 - b ^ 2) * √(1 - c ^ 2) * cos (ang a b c) := by
      rw [hcos, mul_div_cancel₀ _ hPpos.ne']; ring
    nlinarith
  have hcap := (capFn_end H.astar).trans (capFn_anti hZ2)
  have hg : 0 ≤ 0.26 * (0.233 - 0.26 * (ang a b c - Astar)) + 0.03 * (ct y z - a) := by
    unfold capFn at hcap; norm_num at hcap hta hct ⊢; linarith
  rcases le_or_gt 0 (0.233 - 0.26 * (ang a b c - Astar)) with h | h
  · have := mul_nonneg hx h; linarith
  · have : 0.26 * (0.233 - 0.26 * (ang a b c - Astar)) ≤
        x * (0.233 - 0.26 * (ang a b c - Astar)) := by nlinarith
    linarith

/-- The gain at the corner `H` of an `HLL` face compared with `FLL`. -/
lemma gainH (H : TrigFacts) {a b c x : ℝ} (hd : TriDots a b c)
    (hD : 1.316 * ((1 - a) * (1 - b) * (1 - c)) < gramD a b c) (hx : 0 ≤ x)
    (ha : a ≤ 0.63) (hb : b ≤ 0.63) (hc : c ≤ 0.63) :
    0 ≤ x * (0.180 + 0.26 * (ang a b c - Astar)) := by
  have := H.angLower a b c hd ha hb hc hD.le
  have := H.astar.2
  exact mul_nonneg hx (by linarith)

lemma cedge_FL (b c t : ℝ) : Ch2.Cedge .F .L b c t = Supported.CHL b c t := by
  simp only [Ch2.Cedge, Supported.CHL, Ch2.lam, Supported.lamHL, Ch2.W, Ch2.wt, Ch2.sl]
  congr 2; ring
lemma cedge_LF (b c t : ℝ) : Ch2.Cedge .L .F b c t = Supported.CHL c b t := by
  simp only [Ch2.Cedge, Supported.CHL, Ch2.lam, Supported.lamHL, Ch2.W, Ch2.wt, Ch2.sl]
  rw [add_comm b c]; congr 2; ring

/-- **(B1)** from Chapters 2 and 3. -/
theorem beltLocal (h2 : Ch2.TriangleIneq) (hS1 : Supported.S1)
    (hTC : Supported.TwoContactsSuffice) (hF : Supported.FreeSideHHH6)
    (H : TrigFacts) : BeltLocal := by
  intro l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hl hu a1 a2 a3 c1 c2 c3 hh
  obtain ⟨p1, p2, p3, ps⟩ := hu
  have d1 : t₁ ≤ 0.63 := c1.trans (H.small u₂ u₃ p2 p3 (by linarith)).2
  have d2 : t₂ ≤ 0.63 := c2.trans (H.small u₃ u₁ p3 p1 (by linarith)).2
  have d3 : t₃ ≤ 0.63 := c3.trans (H.small u₁ u₂ p1 p2 (by linarith)).2
  have hAdm : Supported.Adm u₁ u₂ u₃ t₁ t₂ t₃ := ⟨⟨p1, p2, p3, ps⟩, a1, a2, a3, c1, c2, c3, hh⟩
  have hL : Ch2.Lifts u₁ u₂ u₃ :=
    ⟨p1, by linarith, p2, by linarith, p3, by linarith, by linarith⟩
  obtain ⟨hd, e1, -, e3, e4, e5, -⟩ := H.height t₁ t₂ t₃
    (abs_le.2 ⟨a1.le, by linarith⟩) (abs_le.2 ⟨a2.le, by linarith⟩)
    (abs_le.2 ⟨a3.le, by linarith⟩) hh
  have e2 := height_form hh
  have hdr := hd.rot
  have hdrr := hd.rot.rot
  have q1 : |t₁| ≤ 0.63 := abs_le.2 ⟨by linarith, d1⟩
  have q2 : |t₂| ≤ 0.63 := abs_le.2 ⟨by linarith, d2⟩
  have q3 : |t₃| ≤ 0.63 := abs_le.2 ⟨by linarith, d3⟩
  have e2r : 0.3969 * gramM2 t₂ t₃ t₁ ≤ 0.6031 * gramD t₂ t₃ t₁ := by rwa [gramM2_rot, gramD_rot]
  have e2rr : 0.3969 * gramM2 t₃ t₁ t₂ ≤ 0.6031 * gramD t₃ t₁ t₂ := by rwa [gramM2_rot, gramD_rot]
  have e1r : 1.316 * ((1 - t₂) * (1 - t₃) * (1 - t₁)) < gramD t₂ t₃ t₁ := by
    rw [gramD_rot]; linarith
  have e1rr : 1.316 * ((1 - t₃) * (1 - t₁) * (1 - t₂)) < gramD t₃ t₁ t₂ := by
    rw [gramD_rot, gramD_rot]; linarith
  have key2 := fun l₁ l₂ l₃ h => h2 l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ h hL a1 a2 a3 c1 c2 c3 hh
  have keyS := fun l₁ l₂ l₃ => hS1 l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hAdm
  have g1 := gainL H hd e2 p1 p2 p3 ps c1 q2 q3
  have g2 := gainL H hdr e2r p2 p3 p1 (by linarith) c2 q3 q1
  have g3 := gainL H hdrr e2rr p3 p1 p2 (by linarith) c3 q1 q2
  have k1 := gainH H hd e1 p1 d1 d2 d3
  have k2 := gainH H hdr e1r p2 d2 d3 d1
  have k3 := gainH H hdrr e1rr p3 d3 d1 d2
  simp only [Allowed, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
  rcases hl with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  -- LLL, FLL
  · have := key2 .L .L .L (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  · have := key2 .F .L .L (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  · have := key2 .L .F .L (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  · have := key2 .L .L .F (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  -- HLL
  · have := key2 .F .L .L (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  · have := key2 .L .F .L (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  · have := key2 .L .L .F (by decide)
    simp [Ch2.R, Ch2.term, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
    simp [R, term, W, priceN, C, sg]; linarith
  -- HHL
  · have := keyS .L .H .H
    simp [Supported.score, Supported.Wt, Supported.Cf, Supported.Tf, Supported.pr3] at this
    simp [R, term, W, priceN, C, sg, ct, cedge_FL, cedge_LF] at g1 g2 g3 ⊢; linarith
  · have := keyS .H .L .H
    simp [Supported.score, Supported.Wt, Supported.Cf, Supported.Tf, Supported.pr3] at this
    simp [R, term, W, priceN, C, sg, ct, cedge_FL, cedge_LF] at g1 g2 g3 ⊢; linarith
  · have := keyS .H .H .L
    simp [Supported.score, Supported.Wt, Supported.Cf, Supported.Tf, Supported.pr3] at this
    simp [R, term, W, priceN, C, sg, ct, cedge_FL, cedge_LF] at g1 g2 g3 ⊢; linarith
  -- HHH
  · have := hTC.2 0.325 (fun _ => 0.875) (by norm_num) (by norm_num) hF u₁ u₂ u₃ t₁ t₂ t₃ hAdm
    simp [Supported.score, Supported.Wt, Supported.Cf, Supported.Tf] at this
    simp [R, term, W, priceN, C, sg, ct]; linarith

end KeplerHand.Ch6
