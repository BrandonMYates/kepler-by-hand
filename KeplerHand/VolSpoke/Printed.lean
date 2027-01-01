module

public import KeplerHand.VolSpoke.Ends

/-! Three numbers printed in Chapter 23, section 6, that the main proof uses only inside other
estimates: `-H₋ < .0025` when `δ_j > 0`, and the interpolation costs `.0037` (last range) and
`.048` (short range). The costs are stated for the interpolation from the corners itself: the
function is at least the multilinear interpolation (in the squared lengths) of its corner values
minus the cost. The bar is `Φ̄ = (2Φ(2) + p₁Φ(p₁))/(2 + p₁)`. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
namespace Printed
open Ends

/-- `-H₋ < .0025` when `δ_j > 0`, since then `j ≥ ℓ₋` -/
theorem neg_Hm_lt {p j k w : ℝ} (hp0 : 2 ≤ p) (hp1 : p ≤ 2.464) (hj : 2.463 ≤ j)
    (hk : Dom k) (hw : Dom w) : -Hm p j k w < 0.0025 := by
  rcases le_total p j with h | h
  · linarith [Hm_nonneg hp0 h hk hw]
  · have := Hm_lower hp0 (by linarith) h hk hw
    nlinarith

/-- the chord of `f` in the squared variable -/
noncomputable def ch (y₁ y₂ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ((y₂ ^ 2 - y ^ 2) * f y₁ + (y ^ 2 - y₁ ^ 2) * f y₂) / (y₂ ^ 2 - y₁ ^ 2)

variable {y₁ y₂ y : ℝ}

/-- the cost of one interpolation is at most `κ (c₂ - c₁)²/4` -/
theorem ch_le {f : ℝ → ℝ} {κ : ℝ} (h0 : 0 < y₁) (h12 : y₁ < y₂) (hκ : 0 ≤ κ)
    (h : ChordB f y₁ y₂ κ) (hy : y₁ ≤ y ∧ y ≤ y₂) :
    ch y₁ y₂ f y - κ * ((y₂ ^ 2 - y₁ ^ 2) ^ 2 / 4) ≤ f y := by
  have hD : 0 < y₂ ^ 2 - y₁ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h12 h0.le two_ne_zero)
  have a := h y hy.1 hy.2
  have b := mul_le_mul_of_nonneg_left (quarter (y ^ 2) (y₁ ^ 2) (y₂ ^ 2)) hκ
  have c : ch y₁ y₂ f y ≤ f y + κ * ((y ^ 2 - y₁ ^ 2) * (y₂ ^ 2 - y ^ 2)) := by
    unfold ch; rw [div_le_iff₀ hD]; linarith
  linarith

/-- chords are monotone, and a constant passes through -/
theorem ch_mono {f g : ℝ → ℝ} {c : ℝ} (h0 : 0 < y₁) (h12 : y₁ < y₂) (hy : y₁ ≤ y ∧ y ≤ y₂)
    (h1 : f y₁ - c ≤ g y₁) (h2 : f y₂ - c ≤ g y₂) : ch y₁ y₂ f y - c ≤ ch y₁ y₂ g y := by
  have hD : 0 < y₂ ^ 2 - y₁ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h12 h0.le two_ne_zero)
  have a1 : 0 ≤ y ^ 2 - y₁ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ h0.le hy.1 2)
  have a2 : 0 ≤ y₂ ^ 2 - y ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (h0.le.trans hy.1) hy.2 2)
  have m1 := mul_le_mul_of_nonneg_left h1 a2
  have m2 := mul_le_mul_of_nonneg_left h2 a1
  have e : ch y₁ y₂ f y - c = ((y₂ ^ 2 - y ^ 2) * (f y₁ - c) + (y ^ 2 - y₁ ^ 2) * (f y₂ - c))
      / (y₂ ^ 2 - y₁ ^ 2) := by unfold ch; field_simp; ring
  rw [e]; unfold ch
  gcongr

theorem ChordB_mono {f : ℝ → ℝ} {κ μ : ℝ} (h0 : 0 < y₁) (hκ : κ ≤ μ) (h : ChordB f y₁ y₂ κ) :
    ChordB f y₁ y₂ μ := by
  intro y h1 h2
  refine (h y h1 h2).trans ?_
  have a1 : 0 ≤ y ^ 2 - y₁ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ h0.le h1 2)
  have a2 : 0 ≤ y₂ ^ 2 - y ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (h0.le.trans h1) h2 2)
  have a3 : 0 ≤ y₂ ^ 2 - y₁ ^ 2 := by linarith
  gcongr

/-- `Φ̄` with the upper end `p₁`; `P = 2` and `P = p₁` are the two values of `p` -/
noncomputable def bar (p₁ : ℝ) (F : ℝ → ℝ) : ℝ := (2 * F 2 + p₁ * F p₁) / (2 + p₁)

theorem bar_chord {p₁ κ₂ κ₁ κ : ℝ} {F : ℝ → ℝ → ℝ} (h0 : 0 < y₁) (hp : 0 < p₁)
    (h2 : ChordB (F 2) y₁ y₂ κ₂) (h1 : ChordB (F p₁) y₁ y₂ κ₁)
    (hκ : 2 * κ₂ + p₁ * κ₁ ≤ κ * (2 + p₁)) :
    ChordB (fun y => bar p₁ (fun p => F p y)) y₁ y₂ κ := by
  have s : 0 < 2 + p₁ := by linarith
  have := ChordB_comb (a := 2 / (2 + p₁)) (b := p₁ / (2 + p₁)) (by positivity) (by positivity) h2 h1
  have e : (fun y => bar p₁ (fun p => F p y))
      = fun y => 2 / (2 + p₁) * F 2 y + p₁ / (2 + p₁) * F p₁ y := by
    funext y; unfold bar; field_simp
  rw [e]
  refine ChordB_mono h0 ?_ this
  rw [show 2 / (2 + p₁) * κ₂ + p₁ / (2 + p₁) * κ₁ = (2 * κ₂ + p₁ * κ₁) / (2 + p₁) by ring,
    div_le_iff₀ s]
  exact hκ

/-! ### Last range -/

/-- bilinear interpolation from the corners of `[ℓ₋,u₊] × [ℓ₋,ℓ_max]` -/
noncomputable def cornersLast (F : ℝ → ℝ → ℝ) (x q : ℝ) : ℝ :=
  ch 2.463 2.651 (fun x => ch 2.463 2.726 (fun q => F x q) q) x

theorem two_costs {F : ℝ → ℝ → ℝ} {x q : ℝ} (hx : 2.463 ≤ x ∧ x ≤ 2.651) (hq : 2.463 ≤ q ∧ q ≤ 2.726)
    (X : ChordB (fun x => F x q) 2.463 2.651 0.0052)
    (Q : ∀ x, 2.463 ≤ x → x ≤ 2.651 → ChordB (fun q => F x q) 2.463 2.726 0.0052) :
    cornersLast F x q - 0.0037 < F x q := by
  have a := ch_le (by norm_num) (by norm_num) (by norm_num) X hx
  have b := fun x h h' => ch_le (by norm_num) (by norm_num) (by norm_num) (Q x h h') hq
  have m := ch_mono (y₁ := 2.463) (y₂ := 2.651) (f := fun x => ch 2.463 2.726 (fun q => F x q) q)
    (g := fun x => F x q) (by norm_num) (by norm_num) hx
    (b _ le_rfl (by norm_num)) (b _ (by norm_num) le_rfl)
  unfold cornersLast
  norm_num at a m ⊢
  linarith

/-- last range: for `Φ(2)` and for `Φ̄` the interpolation costs less than `.0037` -/
theorem cost_last {α f₁ f₂ x q dx dq : ℝ} (H : Cst α f₁ f₂) (hx : 2.463 ≤ x ∧ x ≤ 2.651)
    (hq : 2.463 ≤ q ∧ q ≤ 2.726) (hdx : 0 ≤ dx ∧ dx ≤ 0.0664) (hdq : 0 ≤ dq ∧ dq ≤ 0.026) :
    let F := fun p x q => Phi α f₁ f₂ (10/13) (13/10) x p q 2 2 2 dx dq 0 0
    cornersLast (F 2) x q - 0.0037 < F 2 x q ∧
    cornersLast (fun x q => bar 2.422 (fun p => F p x q)) x q - 0.0037
      < bar 2.422 (fun p => F p x q) := by
  intro F
  have D2 : Dom 2 := ⟨le_rfl, by norm_num⟩
  have k2 : f₂ * (10/13) / (8 * 2 ^ 2) ≤ 0.0052 := by have := H.g1; norm_num; linarith
  have k3 : f₂ * (10/13) / (8 * 2.422 ^ 2) ≤ 0.0052 := by have := H.g1; norm_num; linarith
  have X : ∀ p, 2 ≤ p → p ≤ 2.422 → f₂ * (10/13) / (8 * p ^ 2) ≤ 0.0052 →
      ChordB (fun x => F p x q) 2.463 2.651 0.0052 := fun p h1 h2 h3 =>
    ChordB_pos H h1 (by linarith) (by linarith) ⟨by linarith, by nlinarith⟩ D2 D2 hdx.1 hdx.2 hdq.1
      (by linarith) (by norm_num) (by norm_num) (by norm_num) h3
  have Q : ∀ p, 2 ≤ p → p ≤ 2.422 → f₂ * (10/13) / (8 * p ^ 2) ≤ 0.0052 → ∀ x, 2.463 ≤ x →
      x ≤ 2.651 → ChordB (fun q => F p x q) 2.463 2.726 0.0052 := by
    intro p h1 h2 h3 x h4 h5
    simp only [F]
    rw [swap_fun _ _ _ _ _ _ _ _ _ _ (by linarith : p ≠ 0)]
    exact ChordB_pos H h1 (by linarith) (by linarith) ⟨by linarith, by nlinarith⟩ D2 D2 hdq.1
      (by linarith) hdx.1 hdx.2 (by norm_num) (by norm_num) (by norm_num) h3
  have l : (2:ℝ) ≤ 2.422 := by norm_num
  refine ⟨two_costs hx hq (X 2 le_rfl l k2) (Q 2 le_rfl l k2),
    two_costs (F := fun x q => bar 2.422 (fun p => F p x q)) hx hq ?_ ?_⟩
  · exact bar_chord (F := fun p x => F p x q) (by norm_num) (by norm_num) (X 2 le_rfl l k2)
      (X _ l le_rfl k3) (by norm_num)
  · exact fun x h h' => bar_chord (F := fun p q => F p x q) (by norm_num) (by norm_num)
      (Q 2 le_rfl l k2 x h h') (Q _ l le_rfl k3 x h h') (by norm_num)

/-! ### Short range -/

/-- a length in `[2, ℓ₊]` -/
def Sh (y : ℝ) : Prop := 2 ≤ y ∧ y ≤ 2.464

/-- interpolation in the four squared lengths from the corners of `[2,ℓ₊]⁴` -/
noncomputable def cornersShort (F : ℝ → ℝ → ℝ → ℝ → ℝ) (x q a z : ℝ) : ℝ :=
  ch 2 2.464 (fun x => ch 2 2.464 (fun q => ch 2 2.464 (fun a => ch 2 2.464
    (fun z => F x q a z) z) a) q) x

theorem four_costs {F : ℝ → ℝ → ℝ → ℝ → ℝ} {x q a z : ℝ} (hx : Sh x) (hq : Sh q) (ha : Sh a)
    (hz : Sh z)
    (X : ∀ q a z, Sh q → Sh a → Sh z → ChordB (fun x => F x q a z) 2 2.464 0.011)
    (Q : ∀ x a z, Sh x → Sh a → Sh z → ChordB (fun q => F x q a z) 2 2.464 0.011)
    (A : ∀ x q z, Sh x → Sh q → Sh z → ChordB (fun a => F x q a z) 2 2.464 0.011)
    (Z : ∀ x q a, Sh x → Sh q → Sh a → ChordB (fun z => F x q a z) 2 2.464 0.011) :
    cornersShort F x q a z - 0.048 < F x q a z := by
  have i0 : (0:ℝ) < 2 := two_pos
  have i1 : (2:ℝ) < 2.464 := by norm_num
  have i2 : (0:ℝ) ≤ 0.011 := by norm_num
  have e1 : Sh 2 := ⟨le_rfl, i1.le⟩
  have e2 : Sh 2.464 := ⟨i1.le, le_rfl⟩
  have K : (0.011:ℝ) * ((2.464 ^ 2 - 2 ^ 2) ^ 2 / 4) < 0.012 := by norm_num
  have one : ∀ f : ℝ → ℝ, ∀ y, Sh y → ChordB f 2 2.464 0.011 → ch 2 2.464 f y - 0.012 ≤ f y :=
    fun f y hy h => by linarith [ch_le i0 i1 i2 h hy]
  have s1 : ∀ x q a, Sh x → Sh q → Sh a →
      ch 2 2.464 (fun z => F x q a z) z - 0.012 ≤ F x q a z :=
    fun x q a h1 h2 h3 => one _ z hz (Z x q a h1 h2 h3)
  have s2 : ∀ x q, Sh x → Sh q →
      ch 2 2.464 (fun a => ch 2 2.464 (fun z => F x q a z) z) a - 0.024 ≤ F x q a z := by
    intro x q h1 h2
    have m := ch_mono (f := fun a => ch 2 2.464 (fun z => F x q a z) z)
      (g := fun a => F x q a z) i0 i1 ha (s1 x q 2 h1 h2 e1) (s1 x q 2.464 h1 h2 e2)
    have := one _ a ha (A x q z h1 h2 hz)
    linarith
  have s3 : ∀ x, Sh x → ch 2 2.464 (fun q => ch 2 2.464 (fun a => ch 2 2.464
      (fun z => F x q a z) z) a) q - 0.036 ≤ F x q a z := by
    intro x h1
    have m := ch_mono (f := fun q => ch 2 2.464 (fun a => ch 2 2.464 (fun z => F x q a z) z) a)
      (g := fun q => F x q a z) i0 i1 hq (s2 x 2 h1 e1) (s2 x 2.464 h1 e2)
    have := one _ q hq (Q x a z h1 ha hz)
    linarith
  have m := ch_mono (f := fun x => ch 2 2.464 (fun q => ch 2 2.464 (fun a => ch 2 2.464
      (fun z => F x q a z) z) a) q) (g := fun x => F x q a z) i0 i1 hx (s3 2 e1) (s3 2.464 e2)
  have := ch_le i0 i1 i2 (X q a z hq ha hz) hx
  unfold cornersShort
  linarith

/-- short range: for `Φ(2)` and for `Φ̄` the interpolation costs less than `.048` -/
theorem cost_short {α f₁ f₂ x q a z : ℝ} (H : Cst α f₁ f₂) (hx : Sh x) (hq : Sh q) (ha : Sh a)
    (hz : Sh z) :
    let F := fun p x q a z => Phi α f₁ f₂ (10/13) (13/10) x p q a 2 z 0 0 0 0
    cornersShort (F 2) x q a z - 0.048 < F 2 x q a z ∧
    cornersShort (fun x q a z => bar 2.464 (fun p => F p x q a z)) x q a z - 0.048
      < bar 2.464 (fun p => F p x q a z) := by
  intro F
  have d0 : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0.0664 := by norm_num
  have g1 : (0:ℝ) ≤ 10/13 := by norm_num
  have g2 : (10/13:ℝ) ≤ 13/10 := by norm_num
  have g3 : (0:ℝ) ≤ 13/10 := by norm_num
  have n2 : (2:ℝ) ≠ 0 := by norm_num
  have n3 : (2.464:ℝ) ≠ 0 := by norm_num
  have l : (2:ℝ) < 2.464 := by norm_num
  have q8 : (2.464:ℝ) ^ 2 ≤ 8 := by norm_num
  have D : ∀ {y}, Sh y → Dom y := fun h => ⟨h.1, by nlinarith [h.1, h.2]⟩
  -- one variable at `p = 2` and at `p = ℓ₊`
  have B : ∀ {g j k w}, 0 ≤ g → g ≤ 13/10 → ∀ {g'}, Sh j → Sh k → Sh w →
      ChordB (fun y => Phi α f₁ f₂ g g' y 2 j w 2 k 0 0 0 0) 2 2.464 0.0087 ∧
      ChordB (fun y => Phi α f₁ f₂ g g' y 2.464 j w 2 k 0 0 0 0) 2 2.464 0.0127 :=
    fun h1 h2 _ hj hk hw => ⟨C2 H h1 h2 (D hj) (D hk) (D hw) d0 d0 le_rfl l q8,
      C3 H h1 h2 (D hj) (D hk) (D hw) d0 d0 (Or.inl rfl) le_rfl l q8⟩
  have X : ∀ q a z, Sh q → Sh a → Sh z → ChordB (fun x => F 2 x q a z) 2 2.464 0.0087 ∧
      ChordB (fun x => F 2.464 x q a z) 2 2.464 0.0127 := fun q a z h1 h2 h3 => B g1 g2 h1 h3 h2
  have Q : ∀ x a z, Sh x → Sh a → Sh z → ChordB (fun q => F 2 x q a z) 2 2.464 0.0087 ∧
      ChordB (fun q => F 2.464 x q a z) 2 2.464 0.0127 := by
    intro x a z h1 h2 h3
    simp only [F]
    rw [swap_fun _ _ _ _ _ _ _ _ _ _ n2, swap_fun _ _ _ _ _ _ _ _ _ _ n3]
    exact B g1 g2 h1 h2 h3
  have Z : ∀ x q a, Sh x → Sh q → Sh a → ChordB (fun z => F 2 x q a z) 2 2.464 0.0087 ∧
      ChordB (fun z => F 2.464 x q a z) 2 2.464 0.0127 := by
    intro x q a h1 h2 h3
    simp only [F, Phi_face α f₁ f₂ (10/13) (13/10) x q a 2 _ 0 0 0 0]
    exact B g3 le_rfl h3 h1 h2
  have A : ∀ x q z, Sh x → Sh q → Sh z → ChordB (fun a => F 2 x q a z) 2 2.464 0.0087 ∧
      ChordB (fun a => F 2.464 x q a z) 2 2.464 0.0127 := by
    intro x q z h1 h2 h3
    simp only [F, Phi_swap α f₁ f₂ (10/13) (13/10) x q _ 2 z 0 0 0 0 n2,
      Phi_swap α f₁ f₂ (10/13) (13/10) x q _ 2 z 0 0 0 0 n3,
      Phi_face α f₁ f₂ (10/13) (13/10) q x z 2 _ 0 0 0 0]
    exact B g3 le_rfl h3 h2 h1
  have up : ∀ {f : ℝ → ℝ}, ChordB f 2 2.464 0.0087 → ChordB f 2 2.464 0.011 :=
    ChordB_mono two_pos (by norm_num)
  have br : ∀ {G : ℝ → ℝ → ℝ}, ChordB (G 2) 2 2.464 0.0087 ∧ ChordB (G 2.464) 2 2.464 0.0127 →
      ChordB (fun y => bar 2.464 (fun p => G p y)) 2 2.464 0.011 :=
    fun h => bar_chord two_pos (by norm_num) h.1 h.2 (by norm_num)
  refine ⟨four_costs hx hq ha hz (fun _ _ _ h1 h2 h3 => up (X _ _ _ h1 h2 h3).1)
      (fun _ _ _ h1 h2 h3 => up (Q _ _ _ h1 h2 h3).1) (fun _ _ _ h1 h2 h3 => up (A _ _ _ h1 h2 h3).1)
      (fun _ _ _ h1 h2 h3 => up (Z _ _ _ h1 h2 h3).1),
    four_costs (F := fun x q a z => bar 2.464 (fun p => F p x q a z)) hx hq ha hz ?_ ?_ ?_ ?_⟩
  · exact fun q a z h1 h2 h3 => br (G := fun p x => F p x q a z) (X q a z h1 h2 h3)
  · exact fun x a z h1 h2 h3 => br (G := fun p q => F p x q a z) (Q x a z h1 h2 h3)
  · exact fun x q z h1 h2 h3 => br (G := fun p a => F p x q a z) (A x q z h1 h2 h3)
  · exact fun x q a h1 h2 h3 => br (G := fun p z => F p x q a z) (Z x q a h1 h2 h3)

end Printed
end VolSpoke
end KeplerHand
