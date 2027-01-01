module

public import KeplerHand.VolSector.FlatPts

@[expose] public section

/- Paper (Ch 23): `G22`, `Gr2` = "zero at (2,2) ... at (2,√8)"; `corner_limit` = "in the limit (√8,√8)"; `signFlat` = "No critical edge";
`rise`, `growth`, `q_cost` = (Qcost); `q_line` = (Qline); `slopeL`, `slopeR` = the bounds on `G₁'`; `slopeT` = `0 < t₁' < 1`;
`nine`, `tt_low`, `hFlat` = "Sectors H"; `sFlat` = "Sectors S". On the paper's rounded ranges: `Printed.lean`. -/

/-! Conclusions about four contacts. -/
namespace KeplerHand.Vol

theorem r8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
theorem r8_lo : 2.828 < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem sq8 {x : ℝ} (h0 : 0 ≤ x) (h : x < Real.sqrt 8) : x ^ 2 < 8 := by
  nlinarith [r8, Real.sqrt_nonneg 8]

/-! ### The two zeros -/

/-- `a = arctan √(1/2)`, `arccos (1/3) = 2 a` -/
theorem acos_third : Real.arccos (1 / 3) = 2 * Real.arctan (Real.sqrt (1 / 2)) := by
  rw [KeplerHand.Num.arccos_eq_arctan_half (by norm_num) (by norm_num)]
  norm_num
  try ring

theorem k_rels : 2 * Real.sqrt 2 / 3 + 2 * Real.pi * k₁ - 6 * (k₁ - k₂) * Real.arccos (1 / 3) = 0 ∧
    Real.sqrt 2 - Real.pi * k₁ / 2 + 3 * Real.pi * k₂ = 0 := by
  have ha := Ex.pos (e := Ex.tau) (by decide +kernel)
  have e : Ex.tau.den = 4 * Real.pi - 20 * (3 * Real.arccos (1 / 3) - Real.pi) := by
    simp [Ex.den, Ex.tau, Ex.sig, Ex.q]
  rw [e] at ha
  unfold k₁ k₂
  generalize Real.arccos (1 / 3) = A at *
  have := Real.pi_pos
  dsimp only
  obtain ⟨D, hD⟩ : ∃ D, 4 * Real.pi - 20 * (3 * A - Real.pi) = D := ⟨_, rfl⟩
  rw [hD] at ha ⊢
  have h1 : D ≠ 0 := ha.ne'
  obtain rfl : A = (24 * Real.pi - D) / 60 := by linarith
  constructor <;> field_simp <;> ring

theorem cc2' : cc 2 = k₁ - k₂ := by
  unfold cc mm; rw [max_eq_left (by norm_num)]; ring

theorem s8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem shalf : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem G22 : G₀ 2 2 = 0 := by
  have p := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
  have h : hh 2 2 = 2 * Real.sqrt 2 := by unfold hh; rw [← s8]; norm_num
  have t : tt 2 2 = Real.arccos (1 / 3) := by
    rw [acos_third, shalf, tt, h]; congr 2; field_simp
  have l : Real.arctan (4 * hh 2 2 / (2 * 2)) = Real.arccos (1 / 3) := by
    rw [acos_third, Real.two_mul_arctan (by linarith [Real.sqrt_nonneg (1/2 : ℝ)])
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num), Real.sq_sqrt (by norm_num), h, shalf]
    congr 1; field_simp; nlinarith [s2]
  unfold G₀
  rw [t, l, h, cc2']
  linarith [k_rels.1]

theorem Gr2 : G₀ (Real.sqrt 8) 2 = 0 := by
  have p := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
  have h : hh (Real.sqrt 8) 2 = 2 := by
    unfold hh; rw [r8, show (16 - 8 - 2 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h' : hh 2 (Real.sqrt 8) = 2 := by rw [hh_comm, h]
  have t1 : tt (Real.sqrt 8) 2 = Real.pi / 2 := by
    rw [tt, h, div_self (by norm_num), Real.arctan_one]; ring
  have inv : Real.arctan (Real.sqrt 2) = Real.pi / 2 - Real.arccos (1 / 3) / 2 := by
    have := Real.arctan_inv_of_pos p
    rw [acos_third, shalf, one_div, this]; ring
  have t2 : tt 2 (Real.sqrt 8) = Real.pi - Real.arccos (1 / 3) := by
    rw [tt, h', s8, mul_div_cancel_left₀ _ (by norm_num), inv]; ring
  have l : Real.arctan (4 * hh (Real.sqrt 8) 2 / (Real.sqrt 8 * 2)) = Real.arctan (Real.sqrt 2) := by
    rw [h, s8]; congr 1; field_simp; nlinarith [s2]
  have c : cc (Real.sqrt 8) = k₁ := by rw [cc_right (by linarith [r8_lo])]; ring
  unfold G₀
  rw [t1, t2, l, inv, h, c, cc2', s8]
  linarith [k_rels.1, k_rels.2]

/-! ### No critical edge -/

theorem le_left {L x a b z : ℝ} (hx : 2 ≤ x) (hx2 : x ^ 2 ≤ 8) (ha : 2 ≤ a) (hb : b ≤ 2.52)
    (hz : z ∈ Set.Icc a b) (h1 : L ≤ G₀ x a) (h2 : L ≤ G₀ x b) : L ≤ G₀ x z := by
  have := ends_left (j := 0) hx hx2 ha hb hz
  simp only [zero_mul, sub_zero] at this
  exact (le_min h1 h2).trans this
theorem le_right {L x a b z : ℝ} (hx : 2 ≤ x) (ha : 2.52 ≤ a) (hb : b ^ 2 ≤ 8)
    (hxb : x ^ 2 + b ^ 2 < 16) (hz : z ∈ Set.Icc a b) (h1 : L ≤ G₀ x a) (h2 : L ≤ G₀ x b) :
    L ≤ G₀ x z := by
  have := ends_right (j := 0) hx ha hb hxb hz
  simp only [zero_mul, sub_zero] at this
  exact (le_min h1 h2).trans this

/-- The limit at `(√8, √8)`. -/
theorem corner_limit {z : ℝ} (h1 : 2.6508 ≤ z) (h2 : z < Real.sqrt 8) :
    0 ≤ G₀ (Real.sqrt 8) z := by
  by_contra hneg
  push Not at hneg
  set s := Real.sqrt 8 with hs
  have hs2 : s ^ 2 = 8 := r8
  have slo : 2.828 < s := r8_lo
  let R : ℝ → ℝ := fun b => s * b * hh s b / 12
    + 2 * k₁ * (Real.arctan (hh s b / b) + Real.arctan (hh s b / s))
    - 4 * cc 2 * Real.arctan (4 * hh s b / (s * b))
  have hR : ∀ b, 2.52 ≤ b → b < s → G₀ s b = R b := by
    intro b b1 b2
    have hp : 0 < hh s b := hh_pos (by nlinarith)
    have b0 : 0 < b := by linarith
    have i1 := Real.arctan_inv_of_pos (div_pos hp b0)
    have i2 := Real.arctan_inv_of_pos (div_pos hp (by linarith : 0 < s))
    rw [inv_div] at i1 i2
    have c1 : cc s = k₁ := by rw [cc_right (by linarith)]; ring
    have c2 : cc b = k₁ := by rw [cc_right b1]; ring
    simp only [R]
    unfold G₀ tt
    rw [hh_comm b s, i1, i2, c1, c2]; ring
  have hc : ContinuousAt (fun b => hh s b) s := by
    unfold hh; fun_prop
  have h0 : hh s s = 0 := by unfold hh; rw [hs2]; norm_num
  have s0 : s ≠ 0 := by linarith
  have hcR : ContinuousAt R s := by
    have a1 : ContinuousAt (fun b => hh s b / b) s := hc.div continuousAt_id s0
    have a2 : ContinuousAt (fun b => hh s b / s) s := hc.div_const s
    have a3 : ContinuousAt (fun b => 4 * hh s b / (s * b)) s :=
      (hc.const_mul 4).div (continuousAt_id.const_mul s) (mul_ne_zero s0 s0)
    exact ((((continuousAt_id.const_mul s).mul hc).div_const 12).add
      (((Real.continuous_arctan.continuousAt.comp a1).add
        (Real.continuous_arctan.continuousAt.comp a2)).const_mul (2 * k₁))).sub
      ((Real.continuous_arctan.continuousAt.comp a3).const_mul (4 * cc 2))
  have R0 : R s = 0 := by simp only [R, h0]; simp
  have ht : Filter.Tendsto R (nhdsWithin s (Set.Iio s)) (nhds 0) := by
    rw [← R0]; exact hcR.tendsto.mono_left nhdsWithin_le_nhds
  refine absurd (le_of_tendsto ht (b := G₀ s z) ?_) (not_le.2 hneg)
  filter_upwards [Ioo_mem_nhdsLT h2] with b hb
  rw [← hR b (by linarith [hb.1]) hb.2]
  have hb8 : b ^ 2 < 8 := sq8 (by linarith [hb.1]) hb.2
  have := ends_right (j := 0) (x := s) (a := 2.6508) (b := b) (z := z) (by linarith) (by norm_num)
    hb8.le (by linarith) ⟨h1, hb.1.le⟩
  simp only [zero_mul, sub_zero] at this
  rcases min_le_iff.1 this with h | h
  · linarith [g_ru]
  · exact h

theorem signFlat : SignFlat := by
  intro x z hx hx8 hz hzx hz' hx'
  have x8 := sq8 (by linarith) hx8
  have s8' := r8
  have slo := r8_lo
  have low : ∀ c, 2 ≤ c → c ^ 2 ≤ 8 → 0 ≤ G₀ c 2 → 0 ≤ G₀ c 2.4635 → z < 2.4635 → 0 ≤ G₀ c z :=
    fun c h1 h2 h3 h4 h => le_left h1 h2 le_rfl (by norm_num) ⟨hz, h.le⟩ h3 h4
  rcases hx' with hx' | hx'
  · have hzl : z < 2.4635 := by linarith
    have e : ∀ c, 2 ≤ c → c ^ 2 ≤ 8 → 0 ≤ G₀ c 2 → 0 ≤ G₀ c 2.4635 → 0 ≤ G₀ x c :=
      fun c h1 h2 h3 h4 => by
        rw [G₀_comm]
        exact le_left h1 h2 le_rfl (by norm_num) ⟨hx, hx'.le⟩ h3 h4
    exact low x hx x8.le (e 2 le_rfl (by norm_num) G22.ge g_2l.le)
      (e _ (by norm_num) (by norm_num) (by rw [G₀_comm]; exact g_2l.le) g_ll.le) hzl
  · rcases hz' with hz' | hz'
    · have e : ∀ c, 2 ≤ c → c ≤ 2.4635 → 0 ≤ G₀ 2.6508 c → 0 ≤ G₀ (Real.sqrt 8) c → 0 ≤ G₀ x c :=
        fun c h1 h2 h3 h4 => by
          rw [G₀_comm] at h3 h4 ⊢
          exact le_right h1 (by norm_num) s8'.le (by nlinarith) ⟨hx'.le, hx8.le⟩ h3 h4
      exact low x hx x8.le (e 2 le_rfl (by norm_num) g_u2.le Gr2.ge)
        (e _ (by norm_num) le_rfl (by linarith [g_ul]) g_rl.le) hz'
    · refine le_right hx (by norm_num) s8'.le (by linarith) ⟨hz'.le, (hzx.trans_lt hx8).le⟩ ?_ ?_
      · rw [G₀_comm]
        refine le_right (by norm_num) (by norm_num) s8'.le (by nlinarith) ⟨hx'.le, hx8.le⟩
          (by linarith [g_uu]) ?_
        rw [G₀_comm]; linarith [g_ru]
      · rw [G₀_comm]; exact corner_limit hx'.le hx8

/-! ### Sectors `S` -/
theorem sFlat : SFlat := by
  intro x z h1 h2 h3 h4
  have s8' := r8
  have slo := r8_lo
  have e : ∀ c, 2 ≤ c → c ^ 2 ≤ 8 → 0.0172 ≤ G₀ 2.4635 c → 0.0172 ≤ G₀ 2.52 c →
      0.0172 ≤ G₀ 2.6508 c → 0.0172 ≤ G₀ x c := fun c c1 c2 a b d => by
    rw [G₀_comm] at a b d ⊢
    rcases le_total x 2.52 with h | h
    · exact le_left c1 c2 (by norm_num) le_rfl ⟨h1, h⟩ a b
    · exact le_right c1 le_rfl (by norm_num) (by nlinarith) ⟨h, h2⟩ b d
  exact le_right (by linarith) (by norm_num) s8'.le (by nlinarith) ⟨h3.le, h4.le⟩
    (e _ (by norm_num) (by norm_num) g_lu.le g_Pu.le g_uu.le)
    (e _ (by linarith) s8'.le g_lr.le g_Pr.le g_ur.le)

/-! ### Affine bounds of concave functions -/

theorem affine_le {f : ℝ → ℝ} {a b p q : ℝ} (hf : ConcaveOn ℝ (Set.Icc a b) f)
    (ha : p + q * a ≤ f a) (hb : p + q * b ≤ f b) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    p + q * z ≤ f z := by
  have hab := hz.1.trans hz.2
  have hz' := hz
  rw [← segment_eq_Icc hab] at hz'
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz'
  have := hf.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hs ht hst
  simp only [smul_eq_mul] at this ⊢
  have e : p + q * (s * a + t * b) = s * (p + q * a) + t * (p + q * b) := by
    linear_combination (-p) * hst
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]

theorem cSub {f : ℝ → ℝ} {a b a' b' : ℝ} (h : ConcaveOn ℝ (Set.Icc a b) f) (h1 : a ≤ a')
    (h2 : b' ≤ b) : ConcaveOn ℝ (Set.Icc a' b') f :=
  h.subset (Set.Icc_subset_Icc h1 h2) (convex_Icc _ _)

/-- Affine bounds on `[ℓ, u]` with a break at `P`. -/
theorem affine3 {f : ℝ → ℝ} {p q : ℝ} (h1 : ConcaveOn ℝ (Set.Icc 2 2.52) f)
    (h2 : ConcaveOn ℝ (Set.Icc 2.52 2.651) f) (a : p + q * 2.4635 ≤ f 2.4635)
    (b : p + q * 2.52 ≤ f 2.52) (c : p + q * 2.6508 ≤ f 2.6508) {z : ℝ}
    (z1 : 2.4635 ≤ z) (z2 : z ≤ 2.6508) : p + q * z ≤ f z := by
  rcases le_total z 2.52 with h | h
  · exact affine_le (cSub h1 (by norm_num) le_rfl) a b ⟨z1, h⟩
  · exact affine_le (cSub h2 le_rfl (by norm_num)) b c ⟨h, z2⟩

/-! ### Sectors `H` -/

theorem quad_concave (s : Set ℝ) (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun x : ℝ => -(2 * kap) * (x - 2.52) ^ 2) := by
  have hk : 0 ≤ 2 * kap := by unfold kap; norm_num
  have : ConvexOn ℝ s (fun x : ℝ => (x - 2.52) ^ 2) := by
    have h := (even_two.convexOn_pow (𝕜 := ℝ)).translate_right (-2.52)
    have h' : ConvexOn ℝ Set.univ (fun x : ℝ => (x - 2.52) ^ 2) := by
      refine (h.congr ?_).subset (by simp) convex_univ
      intro x _; simp only [Function.comp]; ring
    exact h'.subset (Set.subset_univ _) hs
  refine ((this.smul hk).neg).congr fun x _ => ?_
  simp only [Pi.neg_apply, smul_eq_mul]; ring

/-- A bound `p + q x + r z ≤ G₀ - 2κ(x-P)²` holds if it holds at the nine points. -/
theorem nine {p q r : ℝ}
    (H : ∀ x ∈ ({2.4635, 2.52, 2.6508} : Set ℝ), ∀ z ∈ ({2.4635, 2.52, 2.6508} : Set ℝ),
      p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2)
    {x z : ℝ} (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508) (z1 : 2.4635 ≤ z) (z2 : z ≤ 2.6508) :
    p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2 := by
  have hz : ∀ z ∈ ({2.4635, 2.52, 2.6508} : Set ℝ),
      p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2 := by
    intro z hz
    have hz2 : 2 ≤ z ∧ z ≤ 2.651 := by
      rcases hz with rfl | rfl | rfl <;> norm_num
    have := affine3 (f := fun x => G₀ x z + -(2 * kap) * (x - 2.52) ^ 2) (p := p + r * z) (q := q)
      ((g₀Concave z hz2).2.2.1.add (quad_concave _ (convex_Icc _ _)))
      ((g₀Concave z hz2).2.2.2.add (quad_concave _ (convex_Icc _ _)))
      (by linarith [H 2.4635 (by simp) z hz]) (by linarith [H 2.52 (by simp) z hz])
      (by linarith [H 2.6508 (by simp) z hz]) x1 x2
    linarith
  have c := g₀Concave x ⟨by linarith, by linarith⟩
  have := affine3 (f := G₀ x) (p := p + q * x + 2 * kap * (x - 2.52) ^ 2) (q := r) c.1 c.2.1
    (by linarith [hz 2.4635 (by simp)]) (by linarith [hz 2.52 (by simp)])
    (by linarith [hz 2.6508 (by simp)]) z1 z2
  linarith

theorem tt_low {x z : ℝ} (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508) (z1 : 2.4635 ≤ z) (z2 : z ≤ 2.6508) :
    1.79 + 0.6 * (x - 2.4635) + (z - 2.4635) ≤ tt x z := by
  have hlt : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → x ≤ 2.6508 → z ≤ 2.6508 → x ^ 2 + z ^ 2 < 16 :=
    fun x z _ _ h1 h2 => by nlinarith
  -- in `x` at `z = ℓ`
  have a : 0.6 * (x - 2.4635) ≤ tt x 2.4635 - tt 2.4635 2.4635 := by
    have : MonotoneOn (fun x => tt x 2.4635 - 0.6 * x) (Set.Icc 2.4635 2.6508) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun y => 2 * 2.4635 * y / (hh 2.4635 y * (16 - y ^ 2)) - 0.6 * 1)
        (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
      · exact ((hasDeriv_tt' (x := 2.4635) (hlt _ _ (by norm_num) (by linarith [hy.1]) (by norm_num) hy.2)
          (by norm_num)).sub ((hasDerivAt_id y).const_mul 0.6)).continuousAt.continuousWithinAt
      · have hy := interior_subset hy
        exact ((hasDeriv_tt' (x := 2.4635) (hlt _ _ (by norm_num) (by linarith [hy.1]) (by norm_num) hy.2)
          (by norm_num)).sub ((hasDerivAt_id y).const_mul 0.6)).hasDerivWithinAt
      · have hy := interior_subset hy
        have y1 := hy.1; have y2 := hy.2
        have hp := hh_pos (hlt 2.4635 y (by norm_num) (by linarith) (by norm_num) hy.2)
        have h2 : hh 2.4635 y ≤ 1.9663 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
        have h16 : 0 < 16 - y ^ 2 := by nlinarith
        have h17 : 16 - y ^ 2 ≤ 9.94 := by nlinarith
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have : hh 2.4635 y * (16 - y ^ 2) ≤ 1.9663 * 9.94 := by gcongr
        nlinarith
    have := this ⟨le_rfl, by norm_num⟩ ⟨x1, x2⟩ x1
    try dsimp only at this
    linarith
  have b : z - 2.4635 ≤ tt x z - tt x 2.4635 := by
    have : MonotoneOn (fun z => tt x z - z) (Set.Icc 2.4635 2.6508) := by
      have x0 : 0 < x := by linarith
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun y => 2 / hh x y - 1)
        (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
      · exact ((hasDeriv_tt (hlt _ _ x0.le (by linarith [hy.1]) x2 hy.2) x0).sub
          (hasDerivAt_id y)).continuousAt.continuousWithinAt
      · have hy := interior_subset hy
        exact ((hasDeriv_tt (hlt _ _ x0.le (by linarith [hy.1]) x2 hy.2) x0).sub
          (hasDerivAt_id y)).hasDerivWithinAt
      · have hy := interior_subset hy
        have y1 := hy.1; have y2 := hy.2
        have hp := hh_pos (hlt x y x0.le (by linarith) x2 hy.2)
        have h2 : hh x y ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
        rw [sub_nonneg, le_div_iff₀ hp]; linarith
    have := this ⟨le_rfl, by norm_num⟩ ⟨z1, z2⟩ z1
    try dsimp only at this
    linarith
  linarith [t_ll]

theorem hFlat : HFlat := by
  intro x z x1 x2 z1 z2
  have k0 : 0 ≤ kap := by unfold kap; norm_num
  have ex : fH x z = G₀ x z / 2 - kap * (x - 2.52) ^ 2 + kap * (z - 2.52) ^ 2 := by unfold fH; ring
  have pz : 0 ≤ kap * (z - 2.52) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := nine (p := 0.00686) (q := 0) (r := 0) (by
      rintro x (rfl | rfl | rfl) z (rfl | rfl | rfl) <;> unfold kap <;> norm_num <;>
      linarith [h_ll, h_lP, h_lu, h_Pl, h_PP, h_Pu, h_ul, h_uP, h_uu]) x1 x2 z1 z2
    rw [ex]; linarith
  · have := nine (p := 0.1008 - 0.05 * (1.79 - 0.6 * 2.4635 - 2.4635)) (q := -0.03) (r := -0.05) (by
      rintro x (rfl | rfl | rfl) z (rfl | rfl | rfl) <;> unfold kap <;> norm_num <;>
      linarith [h_ll, h_lP, h_lu, h_Pl, h_PP, h_Pu, h_ul, h_uP, h_uu]) x1 x2 z1 z2
    have := tt_low x1 x2 z1 z2
    rw [ex]; linarith
  · exact (tt_mono (by linarith) x2 (by linarith) z2 (by norm_num)).trans_lt t_uu

/-! ### Sectors `Q` -/

theorem le_of_slope {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (g z) z) (hC : ∀ z ∈ Set.Icc a b, g z ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have : AntitoneOn (fun z => f z - C * z) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun y hy => ((hd y hy).sub ((hasDerivAt_id y).const_mul C)).continuousAt.continuousWithinAt)
      (fun y hy => ((hd y (interior_subset hy)).sub
        ((hasDerivAt_id y).const_mul C)).hasDerivWithinAt)
      (fun y hy => by have := hC y (interior_subset hy); linarith)
  have := this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  try dsimp only at this
  linarith

theorem le_of_slope' {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (g z) z) (hC : ∀ z ∈ Set.Icc a b, C ≤ g z) :
    C * (b - a) ≤ f b - f a := by
  have := le_of_slope (f := fun z => -f z) (g := fun z => -g z) (C := -C) hab
    (fun z hz => (hd z hz).neg) (fun z hz => neg_le_neg (hC z hz))
  linarith

theorem lt2 {z : ℝ} (h0 : 2 ≤ z) (h : z ≤ 2.6508) : (2:ℝ) ^ 2 + z ^ 2 < 16 := by nlinarith

/-- slopes of `G₁` on the left of `P` -/
theorem slopeL : ∀ z ∈ Set.Icc (2.4635 : ℝ) 2.52,
    HasDerivAt (GG al mm (cc 2) (cc 2) 2) (ww al mm (cc 2) (cc 2) 2 z / hh 2 z) z ∧
    -0.12 ≤ ww al mm (cc 2) (cc 2) 2 z / hh 2 z ∧ ww al mm (cc 2) (cc 2) 2 z / hh 2 z ≤ -0.08 := by
  intro z hz
  have h := GG_slope (A := al) (B := mm) (x := 2) (a := 2.4635) (b := 2.52) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by linarith [mm_bd])
    (fun z hz => by rw [cc2]; nlinarith [mm_bd, hz.1])
    (fun z hz => EE_left_small le_rfl (by norm_num) (by linarith [hz.1]) hz.2)
  exact ⟨hasDeriv_GG _ _ _ _ (lt2 (by linarith [hz.1]) (by linarith [hz.2])) (by norm_num)
    (by linarith [hz.1]), s_Pl.le.trans (h hz ⟨by norm_num, le_rfl⟩ hz.2),
    (h ⟨le_rfl, by norm_num⟩ hz hz.1).trans s_l.le⟩
theorem slopeR : ∀ z ∈ Set.Icc (2.52 : ℝ) 2.6508,
    HasDerivAt (GG k₁ 0 (cc 2) (cc 2) 2) (ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z) z ∧
    0 ≤ ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z ∧ ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z ≤ 0.07 := by
  intro z hz
  have h := GG_slope (A := k₁) (B := 0) (x := 2) (a := 2.52) (b := 2.6508) le_rfl (by norm_num)
    (by norm_num) (by norm_num) le_rfl
    (fun z hz => by linarith [cc2_bd, k₁_bd])
    (fun z hz => EE_right_small hz.1 (by linarith [hz.2]))
  exact ⟨hasDeriv_GG _ _ _ _ (lt2 (by linarith [hz.1]) hz.2) (by norm_num)
    (by linarith [hz.1]), s_u.le.trans (h hz ⟨by norm_num, le_rfl⟩ hz.2),
    (h ⟨le_rfl, by norm_num⟩ hz hz.1).trans s_Pr.le⟩

/-- `0 ≤ t₁' ≤ 1` -/
theorem slopeT : ∀ z ∈ Set.Icc (2.4635 : ℝ) 2.6508,
    HasDerivAt (fun z => tt z 2) (2 * 2 * z / (hh 2 z * (16 - z ^ 2))) z ∧
    0 ≤ 2 * 2 * z / (hh 2 z * (16 - z ^ 2)) ∧ 2 * 2 * z / (hh 2 z * (16 - z ^ 2)) ≤ 1 := by
  intro z hz
  have z1 := hz.1; have z2 := hz.2
  have hl := lt2 (by linarith) z2
  have hp := hh_pos hl
  have h16 : 8.97 ≤ 16 - z ^ 2 := by nlinarith
  have h2 : 2.22 ≤ hh 2 z := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨hasDeriv_tt' hl (by norm_num), by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have : 2.22 * 8.97 ≤ hh 2 z * (16 - z ^ 2) := by gcongr
  linarith

theorem G₁L {x : ℝ} (h : x ≤ 2.52) : G₁ x = GG al mm (cc 2) (cc 2) 2 x := by
  rw [G₁, G₀_comm, G₀_left 2 h]
theorem G₁R {x : ℝ} (h : 2.52 ≤ x) : G₁ x = GG k₁ 0 (cc 2) (cc 2) 2 x := by
  rw [G₁, G₀_comm, G₀_right 2 h]

/-- The increase of `G₀` from contact. -/
theorem rise {c x : ℝ} (c1 : 2 ≤ c) (c2 : c ≤ 2.651) (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508)
    (a : 0.12 * (2.52 - 2.4635) + 0.017 ≤ G₀ 2.4635 c - G₀ 2 2.52)
    (b : 0.017 ≤ G₀ 2.52 c - G₀ 2 2.52)
    (d : 0.07 * (2.6508 - 2.52) + 0.017 ≤ G₀ 2.6508 c - G₀ 2 2.52) :
    G₁ x + 0.017 ≤ G₀ x c := by
  have k := g₀Concave c ⟨c1, c2⟩
  have eP : G₁ 2.52 = G₀ 2 2.52 := G₀_comm _ _
  rcases le_total x 2.52 with h | h
  · have := affine_le (p := G₀ 2 2.52 + 0.12 * 2.52 + 0.017) (q := -0.12)
      (cSub k.2.2.1 (by norm_num) le_rfl) (by linarith) (by linarith) ⟨x1, h⟩
    have s := le_of_slope' (C := -0.12) h (fun z hz => (slopeL z ⟨x1.trans hz.1, hz.2⟩).1)
      (fun z hz => (slopeL z ⟨x1.trans hz.1, hz.2⟩).2.1)
    rw [← G₁L h, ← G₁L le_rfl] at s
    linarith
  · have := affine_le (p := G₀ 2 2.52 - 0.07 * 2.52 + 0.017) (q := 0.07)
      (cSub k.2.2.2 le_rfl (by norm_num)) (by linarith) (by linarith) ⟨h, x2⟩
    have s := le_of_slope (C := 0.07) h (fun z hz => (slopeR z ⟨hz.1, hz.2.trans x2⟩).1)
      (fun z hz => (slopeR z ⟨hz.1, hz.2.trans x2⟩).2.2)
    rw [← G₁R h, ← G₁R le_rfl] at s
    linarith

/-- `t(x,z) - t(x,2)` is largest at `x = u₋`. -/
theorem growth {x z : ℝ} (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508) (z1 : 2 ≤ z) (z2 : z ≤ 2.4635) :
    tt x z - tt x 2 ≤ tt 2.6508 z - tt 2.6508 2 := by
  have hl : ∀ x y : ℝ, 0 ≤ x → x ≤ 2.6508 → y ∈ Set.Icc 2 z → x ^ 2 + y ^ 2 < 16 :=
    fun x y h0 h hy => by nlinarith [hy.1, hy.2]
  have := le_of_slope' (C := 0) (f := fun z => tt 2.6508 z - tt x z)
    (g := fun z => 2 / hh 2.6508 z - 2 / hh x z) z1
    (fun y hy => (hasDeriv_tt (hl _ y (by norm_num) le_rfl hy) (by norm_num)).sub
      (hasDeriv_tt (hl x y (by linarith) x2 hy) (by linarith)))
    (fun y hy => by
      have := hh_pos (hl 2.6508 y (by norm_num) le_rfl hy)
      have := hh_anti (x := x) (x' := 2.6508) (z := y) (z' := y) (by linarith) x2
        (by linarith [hy.1]) le_rfl
      rw [sub_nonneg]; gcongr)
  try dsimp only at this
  linarith

theorem q_cost {x z : ℝ} (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508) (z1 : 2 ≤ z) (z2 : z ≤ 2.4635) :
    G₁ x + min (0.09 * (tt x z - t₁ x)) 0.017 ≤ G₀ x z := by
  have x8 : x ^ 2 ≤ 8 := by nlinarith
  have m := rise (c := 2.18) (by norm_num) (by norm_num) x1 x2 (by linarith [c_lm])
    (by linarith [c_Pm]) (by linarith [c_um])
  rcases le_total z 2.18 with h | h
  · have e := ends_left (j := 0.09) (z := z) (by linarith) x8 le_rfl
      (by norm_num : (2.18:ℝ) ≤ 2.52) ⟨z1, h⟩
    have gr := growth (z := 2.18) x1 x2 (by norm_num) (by norm_num)
    have := t_um
    refine (add_le_add_right (min_le_left _ _) _).trans ?_
    unfold t₁
    have g : G₁ x = G₀ x 2 := rfl
    rcases min_le_iff.1 e with h' | h' <;> linarith
  · have l := rise (c := 2.4635) (by norm_num) (by norm_num) x1 x2 (by linarith [c_ll])
      (by linarith [c_Pl]) (by linarith [c_ul])
    refine (add_le_add_right (min_le_right _ _) _).trans ?_
    exact le_left (by linarith) x8 (by norm_num) (by norm_num) ⟨h, z2⟩ m l

theorem q_line {x j : ℝ} (x1 : 2.4635 ≤ x) (x2 : x ≤ 2.6508) (j1 : -1 / 30 ≤ j) (j2 : j ≤ 0.05) :
    G₁ 2.52 + j * t₁ 2.52 ≤ G₁ x + j * t₁ x := by
  have cx : ∀ c ∈ Set.Icc (2.4635 : ℝ) 2.6508, ∀ j : ℝ, j ≤ 0.05 →
      j * (2 * 2 * c / (hh 2 c * (16 - c ^ 2))) ≤ 0.05 := fun c hc j hj => by
    obtain ⟨-, a, b⟩ := slopeT c hc; nlinarith
  rcases le_total x 2.52 with h | h
  · have s := le_of_slope (C := 0) (f := fun x => GG al mm (cc 2) (cc 2) 2 x + j * tt x 2) h
      (fun z hz => (slopeL z ⟨x1.trans hz.1, hz.2⟩).1.add
        ((slopeT z ⟨x1.trans hz.1, by linarith [hz.2]⟩).1.const_mul j))
      (fun z hz => by
        have := (slopeL z ⟨x1.trans hz.1, hz.2⟩).2.2
        have := cx z ⟨x1.trans hz.1, by linarith [hz.2]⟩ j j2
        linarith)
    try dsimp only at s
    rw [← G₁L h, ← G₁L le_rfl] at s
    unfold t₁; linarith
  · rcases le_total 0 j with hj | hj
    · have s := le_of_slope' (C := 0) (f := fun x => GG k₁ 0 (cc 2) (cc 2) 2 x + j * tt x 2) h
        (fun z hz => (slopeR z ⟨hz.1, hz.2.trans x2⟩).1.add
          ((slopeT z ⟨by linarith [hz.1], hz.2.trans x2⟩).1.const_mul j))
        (fun z hz => add_nonneg (slopeR z ⟨hz.1, hz.2.trans x2⟩).2.1
          (mul_nonneg hj (slopeT z ⟨by linarith [hz.1], hz.2.trans x2⟩).2.1))
      try dsimp only at s
      rw [← G₁R h, ← G₁R le_rfl] at s
      unfold t₁; linarith
    · have c1 := cSub (a' := 2.52) (b' := 2.6508)
        (g₀Concave 2 ⟨le_rfl, by norm_num⟩).2.2.2 le_rfl (by norm_num)
      have c2 := ((ttConvex 2 ⟨le_rfl, by norm_num⟩).2.subset
        (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc (2.52:ℝ) 2.6508)).smul
        (neg_nonneg.2 hj)
      have := affine_le (p := G₁ 2.52 + j * t₁ 2.52) (q := 0) (c1.sub c2)
        (by simp only [Pi.sub_apply, smul_eq_mul, G₁, t₁]; linarith)
        (by
          simp only [Pi.sub_apply, smul_eq_mul, G₁, t₁]
          rw [G₀_comm 2.52 2, G₀_comm 2.6508 2]
          have a := l_0; have b := l_1
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 30 * j) (sub_pos.2 a).le,
            mul_nonneg (neg_nonneg.2 hj) (sub_pos.2 b).le]) ⟨h, x2⟩
      simp only [Pi.sub_apply, smul_eq_mul] at this
      unfold G₁ t₁ at *; linarith

theorem qFlat : QFlat where
  cost x z x1 x2 z1 z2 := ⟨q_cost x1 x2 z1 z2,
    tt_mono (by linarith) le_rfl (by norm_num) z1 (by nlinarith), by
      have := growth x1 x2 z1 z2
      have := tt_mono (x := 2.6508) (x' := 2.6508) (z := z) (z' := 2.4635) (by norm_num) le_rfl
        (by linarith) z2 (by norm_num)
      have := t_ul
      unfold t₁; linarith⟩
  line x j x1 x2 j1 j2 := q_line x1 x2 j1 j2
  sector x z θ j x1 x2 z1 z2 hθ j1 j2 := by
    have a := q_cost x1 x2 z1 z2
    have b := q_line x1 x2 j1 j2
    have c : t₁ x ≤ tt x z := tt_mono (by linarith) le_rfl (by norm_num) z1 (by nlinarith)
    have d : tt x z - t₁ x < 0.47 := by
      have := growth x1 x2 z1 z2
      have := tt_mono (x := 2.6508) (x' := 2.6508) (z := z) (z' := 2.4635) (by norm_num) le_rfl
        (by linarith) z2 (by norm_num)
      have := t_ul
      unfold t₁; linarith
    have e : 0 ≤ (0.05 - j) * (tt x z - θ) := mul_nonneg (by linarith) (by linarith)
    have f : 0 ≤ min (0.09 * (tt x z - t₁ x)) 0.017 + j * (tt x z - t₁ x) := by
      rcases min_choice (0.09 * (tt x z - t₁ x)) 0.017 with h | h <;> rw [h] <;> nlinarith
    nlinarith
  G₁P := by rw [G₁, G₀_comm]; exact g_2P
  t₁P := ⟨t_Pl, t_Pu⟩

end KeplerHand.Vol
