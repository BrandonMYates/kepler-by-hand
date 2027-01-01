module

public import KeplerHand.VolSector.LemmaPts

/-! Chapter 23, Section 4, sectors `Q`, `H`, `S`, on the paper's rounded ranges:
`x ∈ [ℓ₋,u₊] = [2.463, 2.651]`, `z ∈ [2,ℓ₊] = [2, 2.464]` for `Q`.
* `deriv_G₁`: the bounds on `G₁'`; `rise`: the comparison with `0.017`; `growth_169`, `chord_slope`:
  the case `z ≤ 2.18`;
* `qCost`: (Qcost), `qLine`: (Qline), `qColumn`: the values at `P`, `qEnd`: the comparison at `u₊`;
  the angle term `0.05(t-θ)` of (Qcost) comes from Lemma (spokes)(b), see `Assembly.lean`;
* `slopeT`: `0 < t₁' < 1`;
* `fZeta_concave`, `nine`, `tt_low`, `hPrinted`: sectors `H`;
* `sPrinted`: sectors `S`. -/

@[expose] public section

namespace KeplerHand.Vol.Printed

theorem lin_concave (a b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) : ConcaveOn ℝ s (fun z => a * z + b) := by
  refine ⟨hs, fun x _ y _ p q _ _ h => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination b * h

/-- Affine bounds on `[ℓ, u]` with a break at `P`. -/
theorem affine3 {f : ℝ → ℝ} {p q : ℝ} (h1 : ConcaveOn ℝ (Set.Icc 2 2.52) f)
    (h2 : ConcaveOn ℝ (Set.Icc 2.52 2.651) f) (a : p + q * 2.463 ≤ f 2.463)
    (b : p + q * 2.52 ≤ f 2.52) (c : p + q * 2.651 ≤ f 2.651) {z : ℝ}
    (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) : p + q * z ≤ f z := by
  rcases le_total z 2.52 with h | h
  · exact affine_le (cSub h1 (by norm_num) le_rfl) a b ⟨z1, h⟩
  · exact affine_le (cSub h2 le_rfl (by norm_num)) b c ⟨h, z2⟩

/-! ### Sectors `H` -/

/-- A bound `p + q x + r z ≤ G₀ - 2κ(x-P)²` holds if it holds at the nine points. -/
theorem nine {p q r : ℝ}
    (H : ∀ x ∈ ({2.463, 2.52, 2.651} : Set ℝ), ∀ z ∈ ({2.463, 2.52, 2.651} : Set ℝ),
      p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2)
    {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) :
    p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2 := by
  have hz : ∀ z ∈ ({2.463, 2.52, 2.651} : Set ℝ),
      p + q * x + r * z ≤ G₀ x z + -(2 * kap) * (x - 2.52) ^ 2 := by
    intro z hz
    have hz2 : 2 ≤ z ∧ z ≤ 2.651 := by
      rcases hz with rfl | rfl | rfl <;> norm_num
    have := affine3 (f := fun x => G₀ x z + -(2 * kap) * (x - 2.52) ^ 2) (p := p + r * z) (q := q)
      ((g₀Concave z hz2).2.2.1.add (quad_concave _ (convex_Icc _ _)))
      ((g₀Concave z hz2).2.2.2.add (quad_concave _ (convex_Icc _ _)))
      (by linarith [H 2.463 (by simp) z hz]) (by linarith [H 2.52 (by simp) z hz])
      (by linarith [H 2.651 (by simp) z hz]) x1 x2
    linarith
  have c := g₀Concave x ⟨by linarith, by linarith⟩
  have := affine3 (f := G₀ x) (p := p + q * x + 2 * kap * (x - 2.52) ^ 2) (q := r) c.1 c.2.1
    (by linarith [hz 2.463 (by simp)]) (by linarith [hz 2.52 (by simp)])
    (by linarith [hz 2.651 (by simp)]) z1 z2
  linarith

theorem tt_low {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2.463 ≤ z) (z2 : z ≤ 2.651) :
    1.79 + 0.6 * (x - 2.463) + (z - 2.463) ≤ tt x z := by
  have hlt : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → x ≤ 2.651 → z ≤ 2.651 → x ^ 2 + z ^ 2 < 16 :=
    fun x z _ _ h1 h2 => by nlinarith
  -- in `x` at `z = ℓ`
  have a : 0.6 * (x - 2.463) ≤ tt x 2.463 - tt 2.463 2.463 := by
    have : MonotoneOn (fun x => tt x 2.463 - 0.6 * x) (Set.Icc 2.463 2.651) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun y => 2 * 2.463 * y / (hh 2.463 y * (16 - y ^ 2)) - 0.6 * 1)
        (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
      · exact ((hasDeriv_tt' (x := 2.463) (hlt _ _ (by norm_num) (by linarith [hy.1]) (by norm_num) hy.2)
          (by norm_num)).sub ((hasDerivAt_id y).const_mul 0.6)).continuousAt.continuousWithinAt
      · have hy := interior_subset hy
        exact ((hasDeriv_tt' (x := 2.463) (hlt _ _ (by norm_num) (by linarith [hy.1]) (by norm_num) hy.2)
          (by norm_num)).sub ((hasDerivAt_id y).const_mul 0.6)).hasDerivWithinAt
      · have hy := interior_subset hy
        have y1 := hy.1; have y2 := hy.2
        have hp := hh_pos (hlt 2.463 y (by norm_num) (by linarith) (by norm_num) hy.2)
        have h2 : hh 2.463 y ≤ 1.9667 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
        have h16 : 0 < 16 - y ^ 2 := by nlinarith
        have h17 : 16 - y ^ 2 ≤ 9.94 := by nlinarith
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have : hh 2.463 y * (16 - y ^ 2) ≤ 1.9667 * 9.94 := by gcongr
        nlinarith
    have := this ⟨le_rfl, by norm_num⟩ ⟨x1, x2⟩ x1
    try dsimp only at this
    linarith
  have b : z - 2.463 ≤ tt x z - tt x 2.463 := by
    have : MonotoneOn (fun z => tt x z - z) (Set.Icc 2.463 2.651) := by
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

/-- "Sectors H": the two bounds for `f_P = f - κ(z-P)²` on the whole square `[ℓ₋,u₊]²`, and
`t(x,z) < 2.174` (used in Section 5). -/
theorem hPrinted : ∀ x z : ℝ, 2.463 ≤ x → x ≤ 2.651 → 2.463 ≤ z → z ≤ 2.651 →
    0.00343 < fH x z - kap * (z - 2.52) ^ 2 ∧
    0.0504 < fH x z - kap * (z - 2.52) ^ 2 + 0.025 * tt x z ∧ tt x z < 2.174 := by
  intro x z x1 x2 z1 z2
  have k0 : 0 ≤ kap := by unfold kap; norm_num
  have ex : fH x z = G₀ x z / 2 - kap * (x - 2.52) ^ 2 + kap * (z - 2.52) ^ 2 := by unfold fH; ring
  refine ⟨?_, ?_, ?_⟩
  · have := nine (p := 0.0068601) (q := 0) (r := 0) (by
      rintro x (rfl | rfl | rfl) z (rfl | rfl | rfl) <;> unfold kap <;> norm_num <;>
      linarith [h_ll, h_lP, h_lu, h_Pl, h_PP, h_Pu, h_ul, h_uP, h_uu]) x1 x2 z1 z2
    rw [ex]; linarith
  · have := nine (p := 0.1008001 - 0.05 * (1.79 - 0.6 * 2.463 - 2.463)) (q := -0.03) (r := -0.05) (by
      rintro x (rfl | rfl | rfl) z (rfl | rfl | rfl) <;> unfold kap <;> norm_num <;>
      linarith [h_ll, h_lP, h_lu, h_Pl, h_PP, h_Pu, h_ul, h_uP, h_uu]) x1 x2 z1 z2
    have := tt_low x1 x2 z1 z2
    rw [ex]; linarith
  · exact (tt_mono (by linarith) x2 (by linarith) z2 (by norm_num)).trans_lt t_uu

/-! ### Sectors `Q` -/

theorem lt2 {z : ℝ} (h0 : 2 ≤ z) (h : z ≤ 2.651) : (2:ℝ) ^ 2 + z ^ 2 < 16 := by nlinarith

/-- slopes of `G₁` on the left of `P` -/
theorem slopeL : ∀ z ∈ Set.Icc (2.463 : ℝ) 2.52,
    HasDerivAt (GG al mm (cc 2) (cc 2) 2) (ww al mm (cc 2) (cc 2) 2 z / hh 2 z) z ∧
    -0.12 ≤ ww al mm (cc 2) (cc 2) 2 z / hh 2 z ∧ ww al mm (cc 2) (cc 2) 2 z / hh 2 z ≤ -0.08 := by
  intro z hz
  have h := GG_slope (A := al) (B := mm) (x := 2) (a := 2.463) (b := 2.52) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by linarith [mm_bd])
    (fun z hz => by rw [cc2]; nlinarith [mm_bd, hz.1])
    (fun z hz => EE_left_small le_rfl (by norm_num) (by linarith [hz.1]) hz.2)
  exact ⟨hasDeriv_GG _ _ _ _ (lt2 (by linarith [hz.1]) (by linarith [hz.2])) (by norm_num)
    (by linarith [hz.1]), s_Pl.le.trans (h hz ⟨by norm_num, le_rfl⟩ hz.2),
    (h ⟨le_rfl, by norm_num⟩ hz hz.1).trans s_l.le⟩
theorem slopeR : ∀ z ∈ Set.Icc (2.52 : ℝ) 2.651,
    HasDerivAt (GG k₁ 0 (cc 2) (cc 2) 2) (ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z) z ∧
    0 ≤ ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z ∧ ww k₁ 0 (cc 2) (cc 2) 2 z / hh 2 z ≤ 0.07 := by
  intro z hz
  have h := GG_slope (A := k₁) (B := 0) (x := 2) (a := 2.52) (b := 2.651) le_rfl (by norm_num)
    (by norm_num) (by norm_num) le_rfl
    (fun z hz => by linarith [cc2_bd, k₁_bd])
    (fun z hz => EE_right_small hz.1 (by linarith [hz.2]))
  exact ⟨hasDeriv_GG _ _ _ _ (lt2 (by linarith [hz.1]) hz.2) (by norm_num)
    (by linarith [hz.1]), s_u.le.trans (h hz ⟨by norm_num, le_rfl⟩ hz.2),
    (h ⟨le_rfl, by norm_num⟩ hz hz.1).trans s_Pr.le⟩

/-- `0 ≤ t₁' ≤ 1` -/
theorem slopeT : ∀ z ∈ Set.Icc (2.463 : ℝ) 2.651,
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

/-- The increase of `G₀` from contact. -/
theorem rise {c x : ℝ} (c1 : 2 ≤ c) (c2 : c ≤ 2.651) (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651)
    (a : 0.12 * (2.52 - 2.463) + 0.017 ≤ G₀ 2.463 c - G₀ 2 2.52)
    (b : 0.017 ≤ G₀ 2.52 c - G₀ 2 2.52)
    (d : 0.07 * (2.651 - 2.52) + 0.017 ≤ G₀ 2.651 c - G₀ 2 2.52) :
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
theorem growth {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2 ≤ z) (z2 : z ≤ 2.464) :
    tt x z - tt x 2 ≤ tt 2.651 z - tt 2.651 2 := by
  have hl : ∀ x y : ℝ, 0 ≤ x → x ≤ 2.651 → y ∈ Set.Icc 2 z → x ^ 2 + y ^ 2 < 16 :=
    fun x y h0 h hy => by nlinarith [hy.1, hy.2]
  have := le_of_slope' (C := 0) (f := fun z => tt 2.651 z - tt x z)
    (g := fun z => 2 / hh 2.651 z - 2 / hh x z) z1
    (fun y hy => (hasDeriv_tt (hl _ y (by norm_num) le_rfl hy) (by norm_num)).sub
      (hasDeriv_tt (hl x y (by linarith) x2 hy) (by linarith)))
    (fun y hy => by
      have := hh_pos (hl 2.651 y (by norm_num) le_rfl hy)
      have := hh_anti (x := x) (x' := 2.651) (z := y) (z' := y) (by linarith) x2
        (by linarith [hy.1]) le_rfl
      rw [sub_nonneg]; gcongr)
  try dsimp only at this
  linarith

theorem q_cost {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2 ≤ z) (z2 : z ≤ 2.464) :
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
  · have l := rise (c := 2.464) (by norm_num) (by norm_num) x1 x2 (by linarith [c_lL])
      (by linarith [c_PL]) (by linarith [c_uL])
    refine (add_le_add_right (min_le_right _ _) _).trans ?_
    exact le_left (by linarith) x8 (by norm_num) (by norm_num) ⟨h, z2⟩ m l

theorem q_line {x j : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (j1 : -1 / 30 ≤ j) (j2 : j ≤ 0.05) :
    G₁ 2.52 + j * t₁ 2.52 ≤ G₁ x + j * t₁ x := by
  have cx : ∀ c ∈ Set.Icc (2.463 : ℝ) 2.651, ∀ j : ℝ, j ≤ 0.05 →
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
    · have c1 := cSub (a' := 2.52) (b' := 2.651)
        (g₀Concave 2 ⟨le_rfl, by norm_num⟩).2.2.2 le_rfl (by norm_num)
      have c2 := ((ttConvex 2 ⟨le_rfl, by norm_num⟩).2.subset
        (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc (2.52:ℝ) 2.651)).smul
        (neg_nonneg.2 hj)
      have := affine_le (p := G₁ 2.52 + j * t₁ 2.52) (q := 0) (c1.sub c2)
        (by simp only [Pi.sub_apply, smul_eq_mul, G₁, t₁]; linarith)
        (by
          simp only [Pi.sub_apply, smul_eq_mul, G₁, t₁]
          rw [G₀_comm 2.52 2, G₀_comm 2.651 2]
          have a := l_0; have b := l_1
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 30 * j) (sub_pos.2 a).le,
            mul_nonneg (neg_nonneg.2 hj) (sub_pos.2 b).le]) ⟨h, x2⟩
      simp only [Pi.sub_apply, smul_eq_mul] at this
      unfold G₁ t₁ at *; linarith

/-- (Qcost) without the angle correction, on the printed ranges, with `0 ≤ t - t₁ < 0.47`. -/
theorem qCost : ∀ x z : ℝ, 2.463 ≤ x → x ≤ 2.651 → 2 ≤ z → z ≤ 2.464 →
    G₁ x + min (0.09 * (tt x z - t₁ x)) 0.017 ≤ G₀ x z ∧ t₁ x ≤ tt x z ∧ tt x z - t₁ x < 0.47 :=
  fun x z x1 x2 z1 z2 => ⟨q_cost x1 x2 z1 z2,
    tt_mono (by linarith) le_rfl (by norm_num) z1 (by nlinarith), by
      have := growth x1 x2 z1 z2
      have := tt_mono (x := 2.651) (x' := 2.651) (z := z) (z' := 2.464) (by norm_num) le_rfl
        (by linarith) z2 (by norm_num)
      have := t_ul
      unfold t₁; linarith⟩
/-- "For `z ≤ 2.18` the angle has grown by less than `0.169`". -/
theorem growth_169 {x z : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) (z1 : 2 ≤ z) (z2 : z ≤ 2.18) :
    tt x z - t₁ x < 0.169 := by
  have := growth x1 x2 z1 (by linarith)
  have := tt_mono (x := 2.651) (x' := 2.651) (z := z) (z' := 2.18) (by norm_num) le_rfl
    (by linarith) z2 (by norm_num)
  have := t_um
  unfold t₁; linarith
/-- "the chord has a slope above `0.09`" (in the angle, from contact to `z = 2.18`). -/
theorem chord_slope {x : ℝ} (x1 : 2.463 ≤ x) (x2 : x ≤ 2.651) :
    0.09 * (tt x 2.18 - t₁ x) < G₀ x 2.18 - G₁ x := by
  have m := rise (c := 2.18) (by norm_num) (by norm_num) x1 x2 (by linarith [c_lm])
    (by linarith [c_Pm]) (by linarith [c_um])
  have := growth_169 x1 x2 (z := 2.18) (by norm_num) le_rfl
  linarith
/-- (Qline) for the flat quantity on the right of (Qcost): `θ` is the angle of the sector. -/
theorem qLine : ∀ x z θ j : ℝ, 2.463 ≤ x → x ≤ 2.651 → 2 ≤ z → z ≤ 2.464 → θ ≤ tt x z →
    -1 / 30 ≤ j → j ≤ 0.05 →
    G₁ x + j * t₁ x ≤ G₁ x + 0.05 * (tt x z - θ) + min (0.09 * (tt x z - t₁ x)) 0.017 + j * θ ∧
      G₁ 2.52 + j * t₁ 2.52 ≤ G₁ x + j * t₁ x := by
  intro x z θ j x1 x2 z1 z2 hθ j1 j2
  obtain ⟨-, c, d⟩ := qCost x z x1 x2 z1 z2
  refine ⟨?_, q_line x1 x2 j1 j2⟩
  have e : 0 ≤ (0.05 - j) * (tt x z - θ) := mul_nonneg (by linarith) (by linarith)
  have f : 0 ≤ min (0.09 * (tt x z - t₁ x)) 0.017 + j * (tt x z - t₁ x) := by
    rcases min_choice (0.09 * (tt x z - t₁ x)) 0.017 with h | h <;> rw [h] <;> nlinarith
  nlinarith
/-- The column `Q`: "`G₁(P) > -0.00556` and `1.399 < t₁(P) < 1.39901`". -/
theorem qColumn : -0.00556 < G₁ 2.52 ∧ 1.399 < t₁ 2.52 ∧ t₁ 2.52 < 1.39901 :=
  ⟨by rw [G₁, G₀_comm]; exact g_2P, t_Pl, t_Pu⟩
/-- "at `u₊` it is larger than at `P` even for `j = -1/30`" -/
theorem qEnd : G₁ 2.52 - t₁ 2.52 / 30 < G₁ 2.651 - t₁ 2.651 / 30 := by
  have := l_1; unfold G₁ t₁; rw [G₀_comm 2.52, G₀_comm 2.651]; linarith
/-- "`G₁'` lies between `-0.12` and `-0.08` on `[ℓ₋,P)` and between `0` and `0.07` on `(P,u₊]`" -/
theorem deriv_G₁ : (∀ x, 2.463 < x → x < 2.52 → DifferentiableAt ℝ G₁ x ∧
      -0.12 ≤ deriv G₁ x ∧ deriv G₁ x ≤ -0.08) ∧
    (∀ x, 2.52 < x → x < 2.651 → DifferentiableAt ℝ G₁ x ∧ 0 ≤ deriv G₁ x ∧ deriv G₁ x ≤ 0.07) := by
  constructor <;> intro x h1 h2
  · obtain ⟨a, b, c⟩ := slopeL x ⟨h1.le, h2.le⟩
    have a' : HasDerivAt G₁ _ x := a.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds h2) fun y hy => G₁L (le_of_lt hy))
    exact ⟨a'.differentiableAt, by rw [a'.deriv]; exact b, by rw [a'.deriv]; exact c⟩
  · obtain ⟨a, b, c⟩ := slopeR x ⟨h1.le, h2.le⟩
    have a' : HasDerivAt G₁ _ x := a.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy => G₁R (le_of_lt hy))
    exact ⟨a'.differentiableAt, by rw [a'.deriv]; exact b, by rw [a'.deriv]; exact c⟩

/-- "For a constant `ζ` the smaller function `f_ζ = f - κ(z-ζ)²` is concave in `x` and in `z` on
each side of `P`". -/
theorem fZeta_concave (ζ : ℝ) : ∀ c ∈ Set.Icc (2 : ℝ) 2.651,
    ConcaveOn ℝ (Set.Icc 2 2.52) (fun z => fH c z - kap * (z - ζ) ^ 2) ∧
    ConcaveOn ℝ (Set.Icc 2.52 2.651) (fun z => fH c z - kap * (z - ζ) ^ 2) ∧
    ConcaveOn ℝ (Set.Icc 2 2.52) (fun x => fH x c - kap * (c - ζ) ^ 2) ∧
    ConcaveOn ℝ (Set.Icc 2.52 2.651) (fun x => fH x c - kap * (c - ζ) ^ 2) := by
  intro c hc
  obtain ⟨a1, a2, a3, a4⟩ := g₀Concave c hc
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have Z : ∀ s : Set ℝ, ConcaveOn ℝ s (G₀ c) → ConcaveOn ℝ s (fun z => fH c z - kap * (z - ζ) ^ 2) := by
    intro s h
    have h1 := (h.smul half).add (lin_concave (2 * kap * (ζ - 2.52))
      (kap * (2.52 ^ 2 - ζ ^ 2) - kap * (c - 2.52) ^ 2) h.1)
    refine h1.congr fun z _ => ?_
    simp only [Pi.add_apply, smul_eq_mul, fH]; ring
  have X : ∀ s : Set ℝ, ConcaveOn ℝ s (fun x => G₀ x c) →
      ConcaveOn ℝ s (fun x => fH x c - kap * (c - ζ) ^ 2) := by
    intro s h
    have h1 := ((h.add (quad_concave s h.1)).smul half).add_const
      (kap * (c - 2.52) ^ 2 - kap * (c - ζ) ^ 2)
    refine h1.congr fun z _ => ?_
    simp only [Pi.add_apply, smul_eq_mul, fH]; ring
  exact ⟨Z _ a1, Z _ a2, X _ a3, X _ a4⟩

/-- "Sectors S" on the printed ranges; the corner values are `g_lv, g_lr, g_Pv, g_Pr, g_uv, g_ur`. -/
theorem sPrinted : ∀ x z : ℝ, 2.463 ≤ x → x ≤ 2.651 → 2.6508 ≤ z → z ≤ Real.sqrt 8 →
    0.0172 < G₀ x z := by
  intro x z h1 h2 h3 h4
  have s8' := r8
  have slo := r8_lo
  obtain ⟨L, hL, l1, l2, l3, l4, l5, l6⟩ : ∃ L : ℝ, 0.0172 < L ∧ L ≤ G₀ 2.463 2.6508 ∧
      L ≤ G₀ 2.463 (Real.sqrt 8) ∧ L ≤ G₀ 2.52 2.6508 ∧ L ≤ G₀ 2.52 (Real.sqrt 8) ∧
      L ≤ G₀ 2.651 2.6508 ∧ L ≤ G₀ 2.651 (Real.sqrt 8) := by
    refine ⟨min (min (min (G₀ 2.463 2.6508) (G₀ 2.463 (Real.sqrt 8))) (min (G₀ 2.52 2.6508)
      (G₀ 2.52 (Real.sqrt 8)))) (min (G₀ 2.651 2.6508) (G₀ 2.651 (Real.sqrt 8))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨g_lv, g_lr⟩, g_Pv, g_Pr⟩, g_uv, g_ur⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine hL.trans_le ?_
  have e : ∀ c, 2 ≤ c → c ^ 2 ≤ 8 → L ≤ G₀ 2.463 c → L ≤ G₀ 2.52 c →
      L ≤ G₀ 2.651 c → L ≤ G₀ x c := fun c c1 c2 a b d => by
    rw [G₀_comm] at a b d ⊢
    rcases le_total x 2.52 with h | h
    · exact le_left c1 c2 (by norm_num) le_rfl ⟨h1, h⟩ a b
    · exact le_right c1 le_rfl (by norm_num) (by nlinarith) ⟨h, h2⟩ b d
  exact le_right (by linarith) (by norm_num) s8'.le (by nlinarith) ⟨h3, h4⟩
    (e _ (by norm_num) (by norm_num) l1 l3 l5) (e _ (by linarith) s8'.le l2 l4 l6)

end KeplerHand.Vol.Printed
