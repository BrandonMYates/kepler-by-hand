module

public import KeplerHand.Ch2C.SepA

/-! Chapter 2, section 7, "Now separate `b, c` at `a = 0`": the mixed derivative test, with upward
jumps of `∂_b` across `b = c`, and the mixed derivatives of the terms of `F(0,b,c)`. -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

lemma mono_of_deriv {f f' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (h : ∀ x, u ≤ x → x ≤ v → HasDerivAt f (f' x) x) (h0 : ∀ x, u ≤ x → x ≤ v → 0 ≤ f' x) :
    f u ≤ f v := by
  have : MonotoneOn f (Set.Icc u v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) (f' := f')
    · exact fun x hx => (h x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact (h x hx.1.le hx.2.le).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact h0 x hx.1.le hx.2.le
  exact this ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

/-- the mixed derivative test. `G₁` is the formula for `b ≤ c` and `G₂` the one for `b ≥ c`. -/
lemma mixed_jump {G₁ G₂ G₁b G₂b G₁bc G₂bc : ℝ → ℝ → ℝ} {m : ℝ}
    (h1 : ∀ b c, 0 ≤ b → b ≤ m → 0 ≤ c → c ≤ m → HasDerivAt (fun b => G₁ b c) (G₁b b c) b)
    (h2 : ∀ b c, 0 ≤ b → b ≤ m → 0 ≤ c → c ≤ m → HasDerivAt (fun b => G₂ b c) (G₂b b c) b)
    (h1' : ∀ b c, 0 ≤ b → b ≤ m → 0 ≤ c → c ≤ m → HasDerivAt (fun c => G₁b b c) (G₁bc b c) c)
    (h2' : ∀ b c, 0 ≤ b → b ≤ m → 0 ≤ c → c ≤ m → HasDerivAt (fun c => G₂b b c) (G₂bc b c) c)
    (p1 : ∀ b c, 0 ≤ b → b ≤ c → c ≤ m → 0 ≤ G₁bc b c)
    (p2 : ∀ b c, 0 ≤ c → c ≤ b → b ≤ m → 0 ≤ G₂bc b c)
    (jump : ∀ b, 0 ≤ b → b ≤ m → G₂b b b ≤ G₁b b b)
    (diag : ∀ b, 0 ≤ b → b ≤ m → G₁ b b = G₂ b b)
    {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ m) (hc : 0 ≤ c) (hc1 : c ≤ m) :
    G₂ b 0 + G₁ 0 c ≤ (if b < c then G₁ b c else G₂ b c) + G₂ 0 0 := by
  have hm : 0 ≤ m := hb.trans hb1
  -- `∂_b` increases in `c`
  have k2 : ∀ b c, 0 ≤ c → c ≤ b → b ≤ m → G₂b b 0 ≤ G₂b b c := by
    intro b c h0 h3 h4
    exact mono_of_deriv (f := fun c => G₂b b c) (f' := fun c => G₂bc b c) h0
      (fun x a1 a2 => h2' b x (by linarith) h4 a1 (by linarith))
      (fun x a1 a2 => p2 b x a1 (by linarith) h4)
  have k1 : ∀ b c, 0 ≤ b → b ≤ c → c ≤ m → G₂b b 0 ≤ G₁b b c := by
    intro b c h0 h3 h4
    have s1 := k2 b b h0 le_rfl (h3.trans h4)
    have s2 := jump b h0 (h3.trans h4)
    have s3 := mono_of_deriv (f := fun c => G₁b b c) (f' := fun c => G₁bc b c) h3
      (fun x a1 a2 => h1' b x h0 (h3.trans h4) (by linarith) (by linarith))
      (fun x a1 a2 => p1 b x h0 a1 (by linarith))
    exact s1.trans (s2.trans s3)
  -- integrate in `b`
  have low : ∀ b, 0 ≤ b → b ≤ c → G₁ 0 c - G₂ 0 0 ≤ G₁ b c - G₂ b 0 := by
    intro b h0 h3
    exact mono_of_deriv (f := fun b => G₁ b c - G₂ b 0) (f' := fun b => G₁b b c - G₂b b 0) h0
      (fun x a1 a2 => (h1 x c a1 (by linarith) hc hc1).sub (h2 x 0 a1 (by linarith) le_rfl hm))
      (fun x a1 a2 => sub_nonneg.2 (k1 x c a1 (by linarith) hc1))
  split_ifs with h
  · linarith [low b hb h.le]
  · push Not at h
    have s1 := low c hc le_rfl
    rw [diag c hc hc1] at s1
    have s2 := mono_of_deriv (f := fun b => G₂ b c - G₂ b 0) (f' := fun b => G₂b b c - G₂b b 0) h
      (fun x a1 a2 => (h2 x c (by linarith) (by linarith) hc hc1).sub
        (h2 x 0 (by linarith) (by linarith) le_rfl hm))
      (fun x a1 a2 => sub_nonneg.2 (k2 x c hc a1 (by linarith)))
    linarith

/-! ### The smooth part at `a = 0` -/

/-- first and second derivatives of `f` -/
noncomputable def f1 (t : ℝ) : ℝ := RB - 0.3928 * t + 0.309 * t ^ 2
noncomputable def f2 (t : ℝ) : ℝ := -0.3928 + 0.618 * t
lemma ff_deriv (t : ℝ) : HasDerivAt ff (f1 t) t := by
  have h := (((hasDerivAt_id t).const_mul RB).sub ((hasDerivAt_pow 2 t).const_mul 0.1964)).add
    ((hasDerivAt_pow 3 t).const_mul 0.103)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold f1; norm_num; ring
  · simp [ff]
lemma f1_deriv (t : ℝ) : HasDerivAt f1 (f2 t) t := by
  have h := (((hasDerivAt_id t).const_mul 0.3928).const_sub RB).add
    ((hasDerivAt_pow 2 t).const_mul 0.309)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold f2; norm_num; ring
  · simp [f1]

/-- `q_b = (1+q)/D'` and `q_c = -(1-q)/D'` with `D' = 2-b-c` -/
noncomputable def qb (b c : ℝ) : ℝ := (2 - 2 * c) / (2 - b - c) ^ 2
noncomputable def qc (b c : ℝ) : ℝ := -((2 - 2 * b) / (2 - b - c) ^ 2)
noncomputable def qbc (b c : ℝ) : ℝ := 2 * qr b c / (2 - b - c) ^ 2

section
variable {b c : ℝ}
lemma y_b : HasDerivAt (fun b => (b + c) / 2) (1 / 2) b :=
  ((hasDerivAt_id b).add_const c).div_const 2
lemma y_c : HasDerivAt (fun c => (b + c) / 2) (1 / 2) c :=
  ((hasDerivAt_id c).const_add b).div_const 2
lemma q_b (h : 2 - b - c ≠ 0) : HasDerivAt (fun b => qr b c) (qb b c) b := by
  have h1 : HasDerivAt (fun b : ℝ => b - c) 1 b := (hasDerivAt_id b).sub_const c
  have h2 : HasDerivAt (fun b : ℝ => 2 - b - c) (-1) b := ((hasDerivAt_id b).const_sub 2).sub_const c
  refine (h1.div h2 h).congr_deriv ?_
  unfold qb; congr 1; ring
lemma q_c (h : 2 - b - c ≠ 0) : HasDerivAt (fun c => qr b c) (qc b c) c := by
  have h1 : HasDerivAt (fun c : ℝ => b - c) (-1) c := (hasDerivAt_id c).const_sub b
  have h2 : HasDerivAt (fun c : ℝ => 2 - b - c) (-1) c := (hasDerivAt_id c).const_sub (2 - b)
  refine (h1.div h2 h).congr_deriv ?_
  unfold qc; rw [← neg_div]; congr 1; ring
lemma qb_c (h : 2 - b - c ≠ 0) : HasDerivAt (fun c => qb b c) (qbc b c) c := by
  have h1 : HasDerivAt (fun c : ℝ => 2 - 2 * c) (-2) c := by
    simpa using ((hasDerivAt_id c).const_mul 2).const_sub 2
  have h2 : HasDerivAt (fun c : ℝ => (2 - b - c)^2) (2 * (2 - b - c) * (-1)) c := by
    exact (((hasDerivAt_id c).const_sub (2 - b)).pow 2).congr_deriv (by norm_num)
  refine (h1.div h2 (pow_ne_zero 2 h)).congr_deriv ?_
  unfold qbc qr; field_simp; ring
end

/-- The part of `F(0,b,c)` that is not affine, without its skew term. `ε = 1` if `p = 0`, and
`ε = 0` if `p = y`. -/
noncomputable def Sm (m0 sj sk k ε B0 β γ D b c : ℝ) : ℝ :=
  -((m0 + (sj * b + sk * c) / 2) * (ff ((b + c) / 2) + 0.16 * qr b c ^ 2))
    - D * ((B0 + β * b + γ * c) * (1 + ε * (((b + c) / 2) / 3 - k * ((b + c) / 2) ^ 2)))
noncomputable def Smb (m0 sj sk k ε B0 β γ D b c : ℝ) : ℝ :=
  -(sj / 2 * (ff ((b + c) / 2) + 0.16 * qr b c ^ 2)
      + (m0 + (sj * b + sk * c) / 2) * (f1 ((b + c) / 2) / 2 + 0.32 * (qr b c * qb b c)))
    - D * (β * (1 + ε * (((b + c) / 2) / 3 - k * ((b + c) / 2) ^ 2))
        + (B0 + β * b + γ * c) * (ε * ((1 / 3 - 2 * k * ((b + c) / 2)) / 2)))
noncomputable def Smbc (m0 sj sk k ε B0 β γ D b c : ℝ) : ℝ :=
  -(sj / 2 * (f1 ((b + c) / 2) / 2 + 0.32 * (qr b c * qc b c))
      + sk / 2 * (f1 ((b + c) / 2) / 2 + 0.32 * (qr b c * qb b c))
      + (m0 + (sj * b + sk * c) / 2) * (f2 ((b + c) / 2) / 4
          + 0.32 * (qc b c * qb b c + qr b c * qbc b c)))
    + D * (ε * ((k * (B0 + β * b + γ * c) - (β + γ) * (1 / 3 - 2 * k * ((b + c) / 2))) / 2))

lemma Sm_b {m0 sj sk k ε B0 β γ D b c : ℝ} (h : 2 - b - c ≠ 0) :
    HasDerivAt (fun b => Sm m0 sj sk k ε B0 β γ D b c) (Smb m0 sj sk k ε B0 β γ D b c) b := by
  have hM : HasDerivAt (fun b => m0 + (sj * b + sk * c) / 2) (sj / 2) b := by
    simpa using ((((hasDerivAt_id b).const_mul sj).add_const (sk * c)).div_const 2).const_add m0
  have hB : HasDerivAt (fun b => B0 + β * b + γ * c) β b := by
    simpa using (((hasDerivAt_id b).const_mul β).const_add B0).add_const (γ * c)
  have hy := y_b (b := b) (c := c)
  have hf : HasDerivAt (fun b => ff ((b + c) / 2)) (f1 ((b + c) / 2) * (1 / 2)) b :=
    (ff_deriv _).comp b hy
  have hq2 := ((q_b (b := b) (c := c) h).pow 2).const_mul 0.16
  have hg := ((((hy.div_const 3).sub ((hy.pow 2).const_mul k)).const_mul ε).const_add 1)
  refine (((hM.mul (hf.add hq2)).neg).sub ((hB.mul hg).const_mul D)).congr_deriv ?_
  unfold Smb; norm_num; ring

lemma Smb_c {m0 sj sk k ε B0 β γ D b c : ℝ} (h : 2 - b - c ≠ 0) :
    HasDerivAt (fun c => Smb m0 sj sk k ε B0 β γ D b c) (Smbc m0 sj sk k ε B0 β γ D b c) c := by
  have hM : HasDerivAt (fun c => m0 + (sj * b + sk * c) / 2) (sk / 2) c := by
    simpa using ((((hasDerivAt_id c).const_mul sk).const_add (sj * b)).div_const 2).const_add m0
  have hB : HasDerivAt (fun c => B0 + β * b + γ * c) γ c := by
    simpa using ((hasDerivAt_id c).const_mul γ).const_add (B0 + β * b)
  have hy := y_c (b := b) (c := c)
  have hf : HasDerivAt (fun c => ff ((b + c) / 2)) (f1 ((b + c) / 2) * (1 / 2)) c :=
    (ff_deriv _).comp c hy
  have hf1 : HasDerivAt (fun c => f1 ((b + c) / 2)) (f2 ((b + c) / 2) * (1 / 2)) c :=
    (f1_deriv _).comp c hy
  have q := q_c (b := b) (c := c) h
  have hq2 := (q.pow 2).const_mul 0.16
  have hqq := (q.mul (qb_c (b := b) (c := c) h)).const_mul 0.32
  have hg := ((((hy.div_const 3).sub ((hy.pow 2).const_mul k)).const_mul ε).const_add 1)
  have hg1 := ((((hy.const_mul (2 * k)).const_sub (1/3)).div_const 2).const_mul ε)
  refine (((((hf.add hq2).const_mul (sj / 2)).add (hM.mul ((hf1.div_const 2).add hqq))).neg).sub
    (((hg.const_mul β).add (hB.mul hg1)).const_mul D)).congr_deriv ?_
  unfold Smbc; norm_num; ring

end KeplerHand.Ch2C
