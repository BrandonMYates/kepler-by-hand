module

public import KeplerHand.Contracts.Trig
public import KeplerHand.Contracts.Ch17
public import KeplerHand.Contracts.LongDefs

/-! Calculus for Chapter 17: the derivative of an angle along a path, the quadratic on a ray and the chord. -/

@[expose] public section

namespace KeplerHand.Ch17
open Real Set

theorem hasDerivAt_ang {x y z : ℝ → ℝ} {x' y' z' s : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s)
    (h : TriDots (x s) (y s) (z s)) :
    HasDerivAt (fun s => ang (x s) (y s) (z s))
      ((-x' + (z s - x s * y s) / (1 - y s ^ 2) * y' + (y s - x s * z s) / (1 - z s ^ 2) * z')
        / √(gramD (x s) (y s) (z s))) s := by
  have hb : 0 < 1 - y s ^ 2 := by nlinarith [h.lo₂, h.hi₂]
  have hc : 0 < 1 - z s ^ 2 := by nlinarith [h.lo₃, h.hi₃]
  have hD := h.pos
  have eD := gramD_eq (x s) (y s) (z s)
  set D := gramD (x s) (y s) (z s)
  have hB := sqrt_pos.2 hb
  have hC := sqrt_pos.2 hc
  have hB2 := sq_sqrt hb.le
  have hC2 := sq_sqrt hc.le
  have hS := sqrt_pos.2 hD
  have hS2 := sq_sqrt hD.le
  set B := √(1 - y s ^ 2) with eB
  set C := √(1 - z s ^ 2) with eC
  set c := (x s - y s * z s) / (B * C) with hcdef
  have h1 : 1 - c ^ 2 = (√D / (B * C)) ^ 2 := by
    rw [hcdef, div_pow, div_pow, hS2, mul_pow, hB2, hC2, eD]
    field_simp
  have h2 : √(1 - c ^ 2) = √D / (B * C) := by rw [h1, sqrt_sq (by positivity)]
  have h3 : 0 < 1 - c ^ 2 := by rw [h1]; positivity
  have hn := (hx.sub (hy.mul hz))
  have hdB := ((hy.pow 2).const_sub 1).sqrt hb.ne'
  have hdC := ((hz.pow 2).const_sub 1).sqrt hc.ne'
  have hq := hn.div (hdB.mul hdC) (by simpa [← eB, ← eC] using (mul_pos hB hC).ne')
  have := (hasDerivAt_arccos (x := c) (by rintro h; rw [h] at h3; norm_num at h3)
    (by rintro h; rw [h] at h3; norm_num at h3)).comp s hq
  refine HasDerivAt.congr_deriv (f := fun s => ang (x s) (y s) (z s)) this ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [h2]
  simp only [← eB, ← eC]
  rw [← hB2, ← hC2]
  field_simp
  have e1 : y s ^ 2 = 1 - B ^ 2 := by rw [hB2]; ring
  have e2 : z s ^ 2 = 1 - C ^ 2 := by rw [hC2]; ring
  ring_nf
  simp only [e1, e2]
  ring

/-! ### Quartics -/

def p4 (a b c d e x : ℝ) : ℝ := a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4

theorem p4_deriv (a b c d e x : ℝ) :
    HasDerivAt (p4 a b c d e) (p4 b (2 * c) (3 * d) (4 * e) 0 x) x := by
  have h := ((((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    ((hasDerivAt_pow 2 x).const_mul c)).add ((hasDerivAt_pow 3 x).const_mul d)).add
    ((hasDerivAt_pow 4 x).const_mul e)
  refine HasDerivAt.congr_deriv (f := p4 a b c d e) h ?_
  simp only [p4]; push_cast; ring

/-! ### The quadratic on a ray -/

/-- `g` minus the quadratic matching `g 0, g' 0, g 1`. -/
def Er (g : ℝ → ℝ) (d x : ℝ) : ℝ := g x - (g 0 + d * x + (g 1 - g 0 - d) * x ^ 2)

/-- Rolle's theorem: `F[0,0,x,1] = F'''(ξ)/6`. -/
theorem er_rolle {g g1 g2 g3 : ℝ → ℝ} (h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 x) x) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, Er g (g1 0) x = -(x ^ 2 * (1 - x) * (g3 ξ / 6)) := by
  obtain ⟨x0, x1⟩ := hx
  have w : x ^ 2 * (1 - x) ≠ 0 := (mul_pos (pow_pos x0 2) (sub_pos.2 x1)).ne'
  set k := Er g (g1 0) x / (x ^ 2 * (1 - x)) with hk
  have ek : k * (x ^ 2 * (1 - x)) = Er g (g1 0) x := div_mul_cancel₀ _ w
  set e := g 1 - g 0 - g1 0 with he
  -- `ψ` is the error less `k t²(1-t)`; it vanishes at `0, x, 1` and `ψ'(0) = 0`
  have d0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g t - p4 (g 0) (g1 0) (e + k) (-k) 0 t)
      (g1 t - p4 (g1 0) (2 * (e + k)) (3 * -k) (4 * 0) 0 t) t := fun t ht =>
    (h0 t ht).sub (p4_deriv _ _ _ _ _ t)
  have d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g1 t - p4 (g1 0) (2 * (e + k)) (3 * -k) (4 * 0) 0 t)
      (g2 t - p4 (2 * (e + k)) (2 * (3 * -k)) (3 * (4 * 0)) (4 * 0) 0 t) t := fun t ht =>
    (h1 t ht).sub (p4_deriv _ _ _ _ _ t)
  have d2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t => g2 t - p4 (2 * (e + k)) (2 * (3 * -k)) (3 * (4 * 0)) (4 * 0) 0 t)
      (g3 t - p4 (2 * (3 * -k)) (2 * (3 * (4 * 0))) (3 * (4 * 0)) (4 * 0) 0 t) t := fun t ht =>
    (h2 t ht).sub (p4_deriv _ _ _ _ _ t)
  have rolle : ∀ {f f' : ℝ → ℝ} {a b : ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) →
      0 ≤ a → a < b → b ≤ 1 → f a = f b → ∃ c ∈ Ioo a b, f' c = 0 := fun h a0 ab b1 e =>
    exists_hasDerivAt_eq_zero ab
      (fun t ht => (h t ⟨a0.trans ht.1, ht.2.trans b1⟩).continuousAt.continuousWithinAt) e
      (fun t ht => h t ⟨a0.trans ht.1.le, ht.2.le.trans b1⟩)
  have z0 : g 0 - p4 (g 0) (g1 0) (e + k) (-k) 0 0 = 0 := by simp [p4]
  have z1 : g 1 - p4 (g 0) (g1 0) (e + k) (-k) 0 1 = 0 := by simp only [p4, he]; ring
  have zx : g x - p4 (g 0) (g1 0) (e + k) (-k) 0 x = 0 := by
    simp only [Er] at ek; simp only [p4, he]; linarith
  obtain ⟨a, ha, a'⟩ := rolle d0 le_rfl x0 x1.le (z0.trans zx.symm)
  obtain ⟨b, hb, b'⟩ := rolle d0 x0.le x1 le_rfl (zx.trans z1.symm)
  obtain ⟨c, hc, c'⟩ := rolle d1 le_rfl ha.1 (by linarith [ha.2]) (by rw [a']; simp [p4])
  obtain ⟨d, hd, d'⟩ := rolle d1 ha.1.le (ha.2.trans hb.1) hb.2.le (a'.trans b'.symm)
  obtain ⟨ξ, hξ, ξ'⟩ := rolle d2 hc.1.le (hc.2.trans hd.1) (hd.2.le.trans hb.2.le) (c'.trans d'.symm)
  refine ⟨ξ, ⟨hc.1.trans hξ.1, hξ.2.trans (hd.2.trans hb.2)⟩, ?_⟩
  have : g3 ξ = -6 * k := by simp only [p4] at ξ'; linarith
  rw [this, ← ek]; ring

theorem er_nonneg {g g1 g2 g3 : ℝ → ℝ} (h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 x) x)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, g3 x ≤ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Er g (g1 0) x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp [Er]
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp [Er]
  obtain ⟨ξ, hξ, e⟩ := er_rolle h0 h1 h2 ⟨hx0, hx1⟩
  rw [e, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (pow_pos hx0 2) (sub_pos.2 hx1)).le
    (by linarith [h3 ξ ⟨hξ.1.le, hξ.2.le⟩])

/-- comparison with a function `Q` whose third derivative is larger -/
theorem er_ge {g g1 g2 g3 Q Q1 Q2 Q3 : ℝ → ℝ}
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 x) x)
    (k0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Q (Q1 x) x)
    (k1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Q1 (Q2 x) x)
    (k2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Q2 (Q3 x) x)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 1, g3 x ≤ Q3 x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Er Q (Q1 0) x ≤ Er g (g1 0) x := by
  have := er_nonneg (g := fun x => g x - Q x) (g1 := fun x => g1 x - Q1 x)
    (g2 := fun x => g2 x - Q2 x) (g3 := fun x => g3 x - Q3 x)
    (fun x hx => (h0 x hx).sub (k0 x hx)) (fun x hx => (h1 x hx).sub (k1 x hx))
    (fun x hx => (h2 x hx).sub (k2 x hx)) (fun x hx => by linarith [h3 x hx]) hx
  simp only [Er] at this ⊢; linarith

/-! ### The chord -/

theorem chord {g g1 g2 : ℝ → ℝ} {s M : ℝ} (h0 : ∀ x ∈ Icc (0 : ℝ) s, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) s, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) s, g2 x ≤ 2 * M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = s) (hs0 : 0 < s) :
    a / s * g 0 + b / s * g s - M * (a * b) ≤ g b := by
  have c : ConcaveOn ℝ (Icc 0 s) (fun x => g x - M * x ^ 2) := by
    have d0 : ∀ x ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun x => g x - M * x ^ 2) (g1 x - 2 * M * x) x := fun x hx =>
      HasDerivAt.congr_deriv ((h0 x hx).sub ((hasDerivAt_pow 2 x).const_mul M)) (by simp; ring)
    have d1 : ∀ x ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun x => g1 x - 2 * M * x) (g2 x - 2 * M) x := fun x hx =>
      HasDerivAt.congr_deriv ((h1 x hx).sub ((hasDerivAt_id x).const_mul (2 * M))) (by simp)
    exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 s)
      (fun x hx => (d0 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d0 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (d1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by linarith [h2 x (interior_subset hx)])
  have := c.2 (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs0.le⟩)
    (show s ∈ Icc 0 s from ⟨hs0.le, le_rfl⟩) 
    (show 0 ≤ a / s by positivity) (show 0 ≤ b / s by positivity) (by rw [← add_div, hs, div_self hs0.ne'])
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs0.ne'] at this
  have e : b / s * (M * s ^ 2) - M * b ^ 2 = M * (a * b) := by
    rw [← hs] at hs0 ⊢; field_simp; ring
  linarith [this]

end KeplerHand.Ch17
