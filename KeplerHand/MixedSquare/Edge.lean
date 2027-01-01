module

public import KeplerHand.MixedSquare.Mean

/-! Chapter 12 (`MixedSquare.tex`), "By direct subtraction the first edge contributes `-A₁ s H(s,r)`".

* `edge_diff`: the subtraction; `H s r` is the paper's `H(s,r)` at the lift `.26 l`.
* `H_mono`: `H` increases in `s`.
* `H_chord_r`, `H_chord_l`: at `s = m` two positive factors decrease convexly in `r` and increase
  convexly in `u`, so chords bound the product.
* `H00 … H11`: the four corners. `H_le`: `H(s,r) ≤ J - I r`. -/

@[expose] public section

namespace KeplerHand.MixedSquare
open Real

/-- `H(s,r) = (1 - (a-s)/(c + √(c(c+r)))) / M`, `a = (1 - .26 l)/2`, `c = 16/27` -/
noncomputable def H (l s r : ℝ) : ℝ :=
  (1 - ((1 - 0.26 * l) / 2 - s) / (16 / 27 + √(16 / 27) * √(16 / 27 + r))) *
    (1 / (√(1 - 0.26 * l) * √(16 / 27 + s) * √(16 / 27 + r)))

theorem chord_inv {x y z θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : (1 - θ) * x + θ * y ≤ z) : 1 / z ≤ (1 - θ) * (1 / x) + θ * (1 / y) := by
  have hc : 0 < (1 - θ) * x + θ * y := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using hx
    · have : 0 ≤ (1 - θ) * x := mul_nonneg (by linarith) hx.le
      have := mul_pos h hy
      linarith
  refine (one_div_le_one_div_of_le hc h).trans ?_
  rw [div_le_iff₀ hc]
  have : ((1 - θ) * (1 / x) + θ * (1 / y)) * ((1 - θ) * x + θ * y) - 1 =
      θ * (1 - θ) * (x - y) ^ 2 * (1 / x * (1 / y)) := by field_simp; ring
  have : 0 ≤ θ * (1 - θ) * (x - y) ^ 2 * (1 / x * (1 / y)) := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  linarith

/-- chords multiply when both factors are monotone in the same direction -/
theorem chord_mul {f g f0 f1 g0 g1 θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hg : 0 ≤ g)
    (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1)
    (hf : f ≤ (1 - θ) * f0 + θ * f1) (hg' : g ≤ (1 - θ) * g0 + θ * g1)
    (hm : 0 ≤ (f0 - f1) * (g0 - g1)) : f * g ≤ (1 - θ) * (f0 * g0) + θ * (f1 * g1) := by
  have t0 : 0 ≤ 1 - θ := by linarith
  have a := mul_le_mul_of_nonneg_right hf hg
  have b := mul_le_mul_of_nonneg_left hg' (add_nonneg (mul_nonneg t0 hf0) (mul_nonneg h0 hf1))
  have c := mul_nonneg (mul_nonneg h0 t0) hm
  nlinarith

theorem sqrt_chord {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * √x + θ * √y ≤ √((1 - θ) * x + θ * y) := by
  apply le_sqrt_of_sq_le
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (√x - √y))
  nlinarith [sq_sqrt hx, sq_sqrt hy]

/-- `q = √(c (c + m))` -/
theorem qm_bounds : 0.8457 ≤ √(16 / 27) * √(16 / 27 + mm) ∧ √(16 / 27) * √(16 / 27 + mm) ≤ 0.8458 := by
  rw [← sqrt_mul (by norm_num)]
  constructor
  · apply le_sqrt_of_sq_le; unfold mm; norm_num
  · apply sqrt_le_iff.2; unfold mm; norm_num

section
variable {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
include h0 h1

theorem H_mono {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ mm) (hr : 0 ≤ r) (hr' : r ≤ mm) :
    H l s r ≤ H l mm r := by
  have hm : mm = 11 / 27 + 0.207 := rfl
  set a := (1 - 0.26 * l) / 2 with ha
  have a1 : 0.37 ≤ a := by linarith
  have a2 : a ≤ 0.5 := by linarith
  set q := √(16 / 27) * √(16 / 27 + r) with hq
  have q2 : q ≤ 0.8458 := le_trans (by rw [hq]; gcongr) qm_bounds.2
  have q1 : 16 / 27 ≤ q := by
    rw [hq, ← sqrt_mul (by norm_num)]; exact le_sqrt_of_sq_le (by nlinarith)
  have qp : 0 < 16 / 27 + q := by linarith
  set e := 16 / 27 + q - a with he
  have e0 : 0 < e := by linarith
  -- `(s + e)/√(c + s)` increases since `2c + a + s > c + q`
  have key : (s + e) * √(16 / 27 + mm) ≤ (mm + e) * √(16 / 27 + s) := by
    have mp : 0 ≤ mm := by rw [hm]; norm_num
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    have h : 0 ≤ mm * s + 16 / 27 * (mm + s) + e * (2 * (16 / 27) - e) := by
      have h1 : 0 ≤ 2 * (16 / 27) - e := by linarith
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hs') h]
  have up : 0 < 1 - 0.26 * l := by linarith
  have mp : 0 ≤ mm := by rw [hm]; norm_num
  have fr : ∀ x, 0 ≤ x → H l x r = (x + e) / √(16 / 27 + x) *
      (1 / ((16 / 27 + q) * (√(1 - 0.26 * l) * √(16 / 27 + r)))) := by
    intro x hx
    have := sqrt_pos.2 up
    have : 0 < √(16 / 27 + x) := sqrt_pos.2 (by positivity)
    have : 0 < √(16 / 27 + r) := sqrt_pos.2 (by positivity)
    unfold H; rw [← ha, ← hq, he]; field_simp; ring
  rw [fr s hs, fr mm mp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by positivity))]
  exact key

/-- the chord in `r` -/
theorem H_chord_r {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ mm) :
    H l mm r ≤ (1 - r / mm) * H l mm 0 + r / mm * H l mm mm := by
  have hm : mm = 11 / 27 + 0.207 := rfl
  have mp : 0 < mm := by rw [hm]; norm_num
  have t0 : 0 ≤ r / mm := by positivity
  have t1 : r / mm ≤ 1 := (div_le_one mp).2 hr'
  set θ := r / mm with hθ
  have up : 0 < 1 - 0.26 * l := by linarith
  set c0 := √(16 / 27 : ℝ) with hc0
  have cp : 0 < c0 := sqrt_pos.2 (by norm_num)
  set Bm := √(16 / 27 + mm) with hBm
  have Bp : 0 < Bm := sqrt_pos.2 (by positivity)
  set B := √(16 / 27 + r) with hB
  have B0 : 0 < B := sqrt_pos.2 (by positivity)
  have cB : c0 ≤ Bm := by rw [hc0, hBm]; gcongr; linarith
  have ch : (1 - θ) * c0 + θ * Bm ≤ B := by
    have := sqrt_chord (x := 16 / 27) (y := 16 / 27 + mm) (by norm_num) (by positivity) t0 t1
    have e : (1 - θ) * (16 / 27) + θ * (16 / 27 + mm) = 16 / 27 + r := by
      rw [hθ]; field_simp; ring
    rwa [e] at this
  set k := mm - (1 - 0.26 * l) / 2 with hk
  have k0 : 0 ≤ k := by rw [hk, hm]; linarith
  set A := √(1 - 0.26 * l) * Bm with hA
  have Ap : 0 < A := mul_pos (sqrt_pos.2 up) Bp
  have i1 : 1 / (16 / 27 + c0 * B) ≤
      (1 - θ) * (1 / (16 / 27 + c0 * c0)) + θ * (1 / (16 / 27 + c0 * Bm)) :=
    chord_inv (by positivity) (by positivity) t0 t1 (by nlinarith)
  have i2 : 1 / (A * B) ≤ (1 - θ) * (1 / (A * c0)) + θ * (1 / (A * Bm)) :=
    chord_inv (by positivity) (by positivity) t0 t1 (by nlinarith)
  have fr : ∀ x y : ℝ, (1 - ((1 - 0.26 * l) / 2 - mm) / x) = 1 + k * (1 / x) := by
    intro x _; rw [hk]; ring
  unfold H
  rw [add_zero, ← hc0, ← hBm, ← hB, ← hA, fr _ 0, fr _ 0, fr _ 0]
  apply chord_mul t0 t1 (by positivity) (by positivity) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left i1 k0]) i2
  have j1 : 1 / (16 / 27 + c0 * Bm) ≤ 1 / (16 / 27 + c0 * c0) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have j2 : 1 / (A * Bm) ≤ 1 / (A * c0) := one_div_le_one_div_of_le (by positivity) (by gcongr)
  apply mul_nonneg _ (sub_nonneg.2 j2)
  nlinarith [mul_le_mul_of_nonneg_left j1 k0]

/-- the chord in `u` -/
theorem H_chord_l {r : ℝ} (hr : 0 ≤ r) : H l mm r ≤ (1 - l) * H 0 mm r + l * H 1 mm r := by
  have hm : mm = 11 / 27 + 0.207 := rfl
  have mp : 0 < mm := by rw [hm]; norm_num
  set c0 := √(16 / 27 : ℝ) with hc0
  have cp : 0 < c0 := sqrt_pos.2 (by norm_num)
  set B := √(16 / 27 + mm) * √(16 / 27 + r) with hB
  have Bp : 0 < B := mul_pos (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by positivity))
  set E := 1 / (16 / 27 + c0 * √(16 / 27 + r)) with hE
  have Ep : 0 < E := by positivity
  have ch : (1 - l) * √(1 - 0.26 * 0) + l * √(1 - 0.26 * 1) ≤ √(1 - 0.26 * l) := by
    have := sqrt_chord (x := 1 - 0.26 * 0) (y := 1 - 0.26 * 1) (by norm_num) (by norm_num) h0 h1
    have e : (1 - l) * (1 - 0.26 * 0) + l * (1 - 0.26 * 1) = 1 - 0.26 * l := by ring
    rwa [e] at this
  have p0 : 0 < √(1 - 0.26 * 0 : ℝ) := sqrt_pos.2 (by norm_num)
  have p1 : 0 < √(1 - 0.26 * 1 : ℝ) := sqrt_pos.2 (by norm_num)
  have i2 : 1 / (√(1 - 0.26 * l) * B) ≤
      (1 - l) * (1 / (√(1 - 0.26 * 0) * B)) + l * (1 / (√(1 - 0.26 * 1) * B)) :=
    chord_inv (by positivity) (by positivity) h0 h1 (by nlinarith)
  have fr : ∀ x : ℝ, (1 - ((1 - 0.26 * x) / 2 - mm) / (16 / 27 + c0 * √(16 / 27 + r)))
      = 1 + (mm - (1 - 0.26 * x) / 2) * E := by intro x; rw [hE]; ring
  unfold H
  rw [← hc0]
  simp only [fr, mul_assoc, ← hB]
  apply chord_mul h0 h1 (by positivity)
  · have : 0 ≤ mm - (1 - 0.26 * 0) / 2 := by rw [hm]; norm_num
    positivity
  · have : 0 ≤ mm - (1 - 0.26 * 1) / 2 := by rw [hm]; norm_num
    positivity
  · apply le_of_eq; ring
  · simpa only [mul_assoc] using i2
  · have j2 : 1 / (√(1 - 0.26 * 0) * B) ≤ 1 / (√(1 - 0.26 * 1) * B) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr; norm_num
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.2 j2)
    nlinarith
end

/-- the four corners `(l, r) = (0,0), (1,0), (0,m), (1,m)` -/
theorem corners : H 0 mm 0 ≤ 1.30 ∧ H 1 mm 0 ≤ 1.66 ∧ H 0 mm mm ≤ 1.30 - 0.65 * mm ∧
    H 1 mm mm ≤ 1.66 - 0.86 * mm := by
  have hm : mm = 11 / 27 + 0.207 := rfl
  have mp : 0 < mm := by rw [hm]; norm_num
  obtain ⟨q1, q2⟩ := qm_bounds
  have c2 : √(16 / 27 : ℝ) * √(16 / 27) = 16 / 27 := mul_self_sqrt (by norm_num)
  have B2 : √(16 / 27 + mm) * √(16 / 27 + mm) = 16 / 27 + mm := mul_self_sqrt (by positivity)
  have r1 : √(1 - 0.26 * 0 : ℝ) = 1 := by norm_num
  have r2 : 0.86023 ≤ √(1 - 0.26 * 1 : ℝ) := by apply le_sqrt_of_sq_le; norm_num
  have r3 : 0 < √(1 - 0.26 * 1 : ℝ) := by linarith
  unfold H
  rw [add_zero, c2, r1, mul_assoc, mul_assoc, mul_assoc, mul_assoc, B2,
    mul_comm √(16 / 27 + mm) √(16 / 27)]
  generalize √(16 / 27) * √(16 / 27 + mm) = q at *
  generalize √(1 - 0.26 * 1 : ℝ) = g at *
  have qp : 0 < q := by linarith
  have sm : 1 / (16 / 27 + q) ≤ 1 / (16 / 27 + 0.8457) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have sq : 1 / q ≤ 1 / 0.8457 := one_div_le_one_div_of_le (by norm_num) q1
  have sg : 1 / g ≤ 1 / 0.86023 := one_div_le_one_div_of_le (by norm_num) r2
  have s1p : 0 < 1 / (16 / 27 + q) := by positivity
  have s2p : 0 < 1 / q := by positivity
  have s3p : 0 < 1 / g := by positivity
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1 / (1 * q) = 1 / q by ring]
    norm_num at sq ⊢; linarith
  · rw [show 1 / (g * q) = 1 / g * (1 / q) by ring]
    have := mul_le_mul sg sq s2p.le (by norm_num)
    norm_num at this ⊢; linarith
  · rw [div_eq_mul_one_div ((1 - 0.26 * 0) / 2 - (11 / 27 + 0.207))]
    norm_num at sm ⊢; linarith
  · rw [div_eq_mul_one_div ((1 - 0.26 * 1) / 2 - (11 / 27 + 0.207)),
      show 1 / (g * (16 / 27 + (11 / 27 + 0.207))) = 1 / g * (1 / (16 / 27 + (11 / 27 + 0.207))) by
        rw [one_div_mul_one_div]]
    have a1 : 1 - ((1 - 0.26 * 1) / 2 - (11 / 27 + 0.207)) * (1 / (16 / 27 + q)) ≤
        1 - ((1 - 0.26 * 1) / 2 - (11 / 27 + 0.207)) * (1 / (16 / 27 + 0.8457)) := by
      norm_num at sm ⊢; linarith
    have := mul_le_mul a1 (mul_le_mul_of_nonneg_right sg
      (by norm_num : (0 : ℝ) ≤ 1 / (16 / 27 + (11 / 27 + 0.207)))) (by positivity) (by norm_num)
    refine this.trans ?_
    norm_num

/-- `H(s,r) ≤ J - I r` with `J, I` affine in `u` -/
theorem H_le {l s r : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ mm) (hr : 0 ≤ r)
    (hr' : r ≤ mm) : H l s r ≤ (1.30 + 0.36 * l) - (0.65 + 0.21 * l) * r := by
  have mp : 0 < mm := by unfold mm; norm_num
  obtain ⟨c1, c2, c3, c4⟩ := corners
  have t0 : 0 ≤ r / mm := by positivity
  have t1 : 0 ≤ 1 - r / mm := by rw [sub_nonneg]; exact (div_le_one mp).2 hr'
  have l1 : 0 ≤ 1 - l := by linarith
  have a0 := H_chord_l h0 h1 (le_refl (0 : ℝ))
  have a1 := H_chord_l h0 h1 mp.le
  refine (H_mono h0 h1 hs hs' hr hr').trans ((H_chord_r h0 h1 hr hr').trans ?_)
  have b0 : H l mm 0 ≤ 1.30 + 0.36 * l := by nlinarith
  have b1 : H l mm mm ≤ (1.30 + 0.36 * l) - (0.65 + 0.21 * l) * mm := by nlinarith
  have e : (1.30 + 0.36 * l) - (0.65 + 0.21 * l) * r = (1 - r / mm) * (1.30 + 0.36 * l)
      + r / mm * ((1.30 + 0.36 * l) - (0.65 + 0.21 * l) * mm) := by field_simp; ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left b0 t1) (mul_le_mul_of_nonneg_left b1 t0)

/-- the direct subtraction -/
theorem edge_diff {s r l : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    s ^ 2 * ((1 - 0.26 * l) / 2 + r - s) / MM (0.26 * l) s r
      - s ^ 2 * ((1 - 0.26 * l) / 2 + 0 - s) / MM (0.26 * l) s 0 = s * r * (s * H l s r) := by
  have up : 0 < 1 - 0.26 * l := by linarith
  have e : ∀ x, 0 ≤ x → MM (0.26 * l) s x = √(1 - 0.26 * l) * √(16 / 27 + s) * √(16 / 27 + x) := by
    intro x _; unfold MM; rw [sqrt_mul (by positivity), sqrt_mul up.le]
  rw [e r hr, e 0 le_rfl]
  simp only [add_zero]
  unfold H
  have A1 := sqrt_pos.2 up
  have A2 : 0 < √(16 / 27 + s) := sqrt_pos.2 (by positivity)
  have c2 : √(16 / 27 : ℝ) ^ 2 = 16 / 27 := sq_sqrt (by norm_num)
  have cp : 0 < √(16 / 27 : ℝ) := sqrt_pos.2 (by norm_num)
  have B2 : √(16 / 27 + r) ^ 2 = 16 / 27 + r := sq_sqrt (by positivity)
  have Bp : 0 < √(16 / 27 + r) := sqrt_pos.2 (by positivity)
  generalize √(16 / 27 + r) = B at *
  generalize √(16 / 27 : ℝ) = c0 at *
  have hr2 : r = (B - c0) * (B + c0) := by nlinarith
  have h3 : c0 + B ≠ 0 := by positivity
  rw [show (16 / 27 : ℝ) + c0 * B = c0 * (c0 + B) by rw [← c2]; ring, hr2]
  field_simp; ring

theorem edge_part {s r l : ℝ} (hs : 0 ≤ s) (hs' : s ≤ mm) (hr : 0 ≤ r) (hr' : r ≤ mm)
    (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    s ^ 2 * ((1 - 0.26 * l) / 2 + r - s) / MM (0.26 * l) s r
      - s ^ 2 * ((1 - 0.26 * l) / 2 + 0 - s) / MM (0.26 * l) s 0 ≤
      s * r * (s * ((1.30 + 0.36 * l) - (0.65 + 0.21 * l) * r)) := by
  rw [edge_diff hs hr h0 h1]
  have := H_le h0 h1 hs hs' hr hr'
  gcongr

end KeplerHand.MixedSquare
