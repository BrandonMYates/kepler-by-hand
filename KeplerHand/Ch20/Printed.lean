module

public import KeplerHand.Ch20

/-! Section 20 of the paper, "Curvature along the long side", item by item as printed. Everything is
written in the coordinates `(v,d)` of the text; fourth derivatives are `iteratedDerivWithin 4` on
`[0,1]`. The estimates come from the files of `Ch20/`. See `coverage/Sec20.md` for the list. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KeplerHand.Ch20Printed
open KeplerHand KeplerHand.Ch20 KeplerHand.Long Set Finset

/-! ### "The five entries": the notation -/

/-- `K = 11/27` -/
noncomputable def K : ℝ := 11 / 27
/-- `c = 1 - K` -/
noncomputable def c : ℝ := 1 - K
/-- `X = (1+v+d)/2` -/
noncomputable def X (v d : ℝ) : ℝ := (1 + v + d) / 2
/-- `Y = (1+v-d)/2` -/
noncomputable def Y (v d : ℝ) : ℝ := (1 + v - d) / 2
/-- `g = 1 - v` -/
def g (v : ℝ) : ℝ := 1 - v
/-- `ℓ = .6 g` -/
noncomputable def ell (v : ℝ) : ℝ := 0.6 * g v
/-- `t = K - ℓ f` -/
noncomputable def t (v f : ℝ) : ℝ := K - ell v * f
/-- `p = 1 - t` -/
noncomputable def p (v f : ℝ) : ℝ := 1 - t v f
/-- `S = 1 + t` -/
noncomputable def S (v f : ℝ) : ℝ := 1 + t v f
/-- `D = 1 + 2tXY - t² - X² - Y²` -/
noncomputable def D (v d f : ℝ) : ℝ :=
  1 + 2 * t v f * X v d * Y v d - t v f ^ 2 - X v d ^ 2 - Y v d ^ 2
/-- `Z = D^{-1/2}` -/
noncomputable def Z (v d f : ℝ) : ℝ := D v d f ^ (-(1 / 2) : ℝ)
/-- the angles opposite `t, X, Y` -/
noncomputable def alpha (i : Fin 3) (v d f : ℝ) : ℝ :=
  ![ang (t v f) (X v d) (Y v d), ang (X v d) (Y v d) (t v f), ang (Y v d) (t v f) (X v d)] i
/-- the corrected edge term `Û` of Section 19, `λ = .6 f`, `p₀ = c + λ`,
`H(g) = g √p - g²/√p` -/
noncomputable def Uh (v d f : ℝ) : ℝ :=
  √2 * (0.6 * f) ^ 2 * ((g v * √(p v f) - g v ^ 2 / √(p v f)) +
    (0.6 * f - K) / (2 * √(c + 0.6 * f)) * d ^ 2)
/-- "Use `O = (0,0)`, `A = (.13,.13)`, `B = (.26,0)` in the `(v,d)` plane", and the mixed entries
`F_{OP} = F_O + ½ d/dx F(xP)|_{x=0}`, holding `f` fixed. Order: `O, A, B, OA, OB`. -/
noncomputable def entry (F : ℝ → ℝ → ℝ → ℝ) (I : Fin 5) (f : ℝ) : ℝ :=
  ![F 0 0 f, F 0.13 0.13 f, F 0.26 0 f,
    F 0 0 f + 1 / 2 * deriv (fun x => F (x * 0.13) (x * 0.13) f) 0,
    F 0 0 f + 1 / 2 * deriv (fun x => F (x * 0.26) (x * 0) f) 0] I
/-- the point whose data an entry uses: `OA, OB` "use the data of `O`" -/
noncomputable def vI (I : Fin 5) : ℝ := ![0, 0.13, 0.26, 0, 0] I
noncomputable def dI (I : Fin 5) : ℝ := ![0, 0.13, 0, 0, 0] I
/-- `β = 0` at the ordinary entries, `.065, .13` at `OA, OB` -/
noncomputable def beta (I : Fin 5) : ℝ := ![0, 0, 0, 0.065, 0.13] I

/-- "For the data `L, M, R` take `f = 0, ½, 1`. For `N` take half the `f` derivative at `½`, since
`z = 2f - 1`": the three nodes, and the derivative in `z` at `z = 0`. -/
theorem nodes {F : ℝ → ℝ} {F' : ℝ} (h : HasDerivAt F F' (1 / 2)) :
    (2 * (0 : ℝ) - 1 = -1 ∧ 2 * (1 / 2 : ℝ) - 1 = 0 ∧ 2 * (1 : ℝ) - 1 = 1) ∧
      HasDerivAt (fun z => F ((z + 1) / 2)) (1 / 2 * F') 0 := by
  refine ⟨by norm_num, ?_⟩
  have hi : HasDerivAt (fun z : ℝ => (z + 1) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
  have h' : HasDerivAt F F' (((0 : ℝ) + 1) / 2) := by simpa using h
  exact (HasDerivAt.comp (h₂ := F) (0 : ℝ) h' hi).congr_deriv (by ring)

/-! ### Links to the coordinates of `LongDefs` -/

theorem t_eq (a b f : ℝ) : t (0.13 * (a + 2 * b)) f = lt a b f := by
  unfold t lt ell g K; ring
theorem X_eq (a b : ℝ) : X (0.13 * (a + 2 * b)) (0.13 * a) = lX a b := by unfold X lX; ring
theorem Y_eq (a b : ℝ) : Y (0.13 * (a + 2 * b)) (0.13 * a) = lY b := by unfold Y lY; ring
theorem alpha_dev (i : Fin 3) (a b f : ℝ) :
    alpha i (0.13 * (a + 2 * b)) (0.13 * a) f - Astar = dev i a b f := by
  unfold alpha dev; rw [t_eq, X_eq, Y_eq]
theorem alpha_O (i : Fin 3) (f : ℝ) : alpha i 0 0 f - Astar = dev i 0 0 f := by
  rw [← alpha_dev]; norm_num
theorem alpha_A (i : Fin 3) (f : ℝ) : alpha i 0.13 0.13 f - Astar = dev i 1 0 f := by
  rw [← alpha_dev]; norm_num
theorem alpha_B (i : Fin 3) (f : ℝ) : alpha i 0.26 0 f - Astar = dev i 0 1 f := by
  rw [← alpha_dev]; norm_num
theorem D_gram (v d f : ℝ) : D v d f = gramD (t v f) (X v d) (Y v d) := rfl
theorem rp (n : ℕ) {x : ℝ} (h : 0 < x) : x ^ ((n : ℝ) + 1 / 2) = x ^ n * √x := by
  rw [Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]
theorem Z_eq {v d f : ℝ} (h : 0 < D v d f) : Z v d f = 1 / √(D v d f) := by
  unfold Z; rw [Real.rpow_neg h.le, Real.sqrt_eq_rpow, one_div (_ ^ _)]

theorem dots_of {v d f : ℝ} (hP : (v, d) = (0, 0) ∨ (v, d) = (0.13, 0.13) ∨ (v, d) = (0.26, 0))
    (hf : f ∈ Icc (0 : ℝ) 1) :
    TriDots (t v f) (X v d) (Y v d) ∧ 0 < D v d f ∧ 0 < S v f ∧ 0 < p v f := by
  obtain ⟨h0, h1⟩ := hf
  have key : 0 < D v d f ∧ 0 < S v f ∧ 0 < p v f ∧ X v d < 1 ∧ -1 < X v d ∧ Y v d < 1 ∧ -1 < Y v d := by
    rcases hP with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      simp only [D, S, p, t, ell, g, X, Y, K] <;>
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨a, b, e, h2, h3, h4, h5⟩ := key
  refine ⟨⟨?_, ?_, h3, h2, h5, h4, a⟩, a, b, e⟩
  · unfold S at b; linarith
  · unfold p at e; linarith

/-! ### "The angles": the first derivatives -/

/-- "At `O, A, B` the cosine rule gives `(α₁,-α₂,-α₃)' = ℓ Z (1, (Y-Xt)/(Sp), (X-Yt)/(Sp))`." -/
theorem angles_first {v d f : ℝ}
    (hP : (v, d) = (0, 0) ∨ (v, d) = (0.13, 0.13) ∨ (v, d) = (0.26, 0)) (hf : f ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (alpha 0 v d) (ell v * Z v d f) f ∧
    HasDerivAt (fun f => -alpha 1 v d f)
      (ell v * Z v d f * ((Y v d - X v d * t v f) / (S v f * p v f))) f ∧
    HasDerivAt (fun f => -alpha 2 v d f)
      (ell v * Z v d f * ((X v d - Y v d * t v f) / (S v f * p v f))) f := by
  obtain ⟨h, hD, hS, hp⟩ := dots_of hP hf
  have dt : HasDerivAt (t v) (-ell v) f := by
    have := ((hasDerivAt_id f).const_mul (ell v)).const_sub K
    exact this.congr_deriv (by simp)
  have dX := hasDerivAt_const f (X v d)
  have dY := hasDerivAt_const f (Y v d)
  have e : 1 - t v f ^ 2 = S v f * p v f := by unfold S p; ring
  have hr := Real.sqrt_pos.2 hD
  rw [Z_eq hD]
  refine ⟨?_, ?_, ?_⟩
  · refine (angDeriv _ _ _ _ _ _ f dt dX dY h).congr_deriv ?_
    rw [← D_gram]; simp; ring
  · refine (angDeriv _ _ _ _ _ _ f dX dY dt h.rot).neg.congr_deriv ?_
    rw [gramD_rot, ← D_gram, e]; field_simp; ring
  · refine (angDeriv _ _ _ _ _ _ f dY dt dX h.rot.rot).neg.congr_deriv ?_
    rw [gramD_rot, gramD_rot, ← D_gram, e]; field_simp; ring

/-- "the variations of `(t,X,Y)` per unit `v` are `(.6f,1,0)` and `(.6f,1/2,1/2)`", along `OA`
(where `d = v`) and `OB` (where `d = 0`). -/
theorem variations (f v : ℝ) :
    (HasDerivAt (fun v => t v f) (0.6 * f) v ∧ HasDerivAt (fun v => X v v) 1 v ∧
      HasDerivAt (fun v => Y v v) 0 v) ∧
    (HasDerivAt (fun v => t v f) (0.6 * f) v ∧ HasDerivAt (fun v => X v 0) (1 / 2) v ∧
      HasDerivAt (fun v => Y v 0) (1 / 2) v) := by
  have i := hasDerivAt_id v
  have h1 : HasDerivAt (fun v => t v f) (0.6 * f) v := by
    refine (((((i.const_sub 1).const_mul 0.6).mul_const f).const_sub K)).congr_deriv ?_
    ring
  refine ⟨⟨h1, ?_, ?_⟩, h1, ?_, ?_⟩
  · exact (((i.const_add 1).add i).div_const 2).congr_deriv (by norm_num)
  · exact (((i.const_add 1).sub i).div_const 2).congr_deriv (by norm_num)
  · exact (((i.const_add 1).add_const 0).div_const 2).congr_deriv (by norm_num)
  · exact (((i.const_add 1).sub_const 0).div_const 2).congr_deriv (by norm_num)

/-- `H = (2c - .6 f)/3` -/
noncomputable def H (f : ℝ) : ℝ := (2 * c - 0.6 * f) / 3
/-- `J = (1+K)/2` -/
noncomputable def J : ℝ := (1 + K) / 2

/-- derivatives of the three angles at `O` along a direction `(v₀,d₀)` -/
theorem ray_deriv {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (v₀ d₀ : ℝ) :
    HasDerivAt (fun x => alpha 0 (x * v₀) (x * d₀) f) (v₀ * (Z 0 0 f * H f)) 0 ∧
    HasDerivAt (fun x => -alpha 1 (x * v₀) (x * d₀) f)
      (v₀ * (Z 0 0 f * (1 / 2 + 2 * p 0 f / 3 - J / S 0 f))
        + d₀ * (Z 0 0 f * (1 - 2 * p 0 f / 3))) 0 ∧
    HasDerivAt (fun x => -alpha 2 (x * v₀) (x * d₀) f)
      (v₀ * (Z 0 0 f * (1 / 2 + 2 * p 0 f / 3 - J / S 0 f))
        - d₀ * (Z 0 0 f * (1 - 2 * p 0 f / 3))) 0 := by
  obtain ⟨h, hD, hS, hp⟩ := dots_of (Or.inl rfl) hf
  have i := (hasDerivAt_id (0 : ℝ)).mul_const v₀
  have j := (hasDerivAt_id (0 : ℝ)).mul_const d₀
  simp only [id, one_mul] at i j
  have dt : HasDerivAt (fun x => t (x * v₀) f) (0.6 * f * v₀) 0 := by
    refine (((i.const_sub 1).const_mul 0.6).mul_const f).const_sub K |>.congr_deriv ?_
    ring
  have dX : HasDerivAt (fun x => X (x * v₀) (x * d₀)) ((v₀ + d₀) / 2) 0 :=
    ((i.const_add 1).add j).div_const 2
  have dY : HasDerivAt (fun x => Y (x * v₀) (x * d₀)) ((v₀ - d₀) / 2) 0 :=
    ((i.const_add 1).sub j).div_const 2
  have h' : TriDots (t (0 * v₀) f) (X (0 * v₀) (0 * d₀)) (Y (0 * v₀) (0 * d₀)) := by simpa using h
  have hr := Real.sqrt_pos.2 hD
  have e : 1 - t 0 f ^ 2 = S 0 f * p 0 f := by unfold S p; ring
  have eX : X 0 0 = 1 / 2 := by unfold X; norm_num
  have eY : Y 0 0 = 1 / 2 := by unfold Y; norm_num
  have e4 : 0.6 * f = K - t 0 f := by unfold t ell g; ring
  have eS : S 0 f = 1 + t 0 f := rfl
  have ep : p 0 f = 1 - t 0 f := rfl
  rw [Z_eq hD]
  refine ⟨?_, ?_, ?_⟩
  · refine (angDeriv _ _ _ _ _ _ 0 dt dX dY h').congr_deriv ?_
    simp only [zero_mul]
    rw [← D_gram, eX, eY]; unfold H c; rw [e4]; field_simp; ring
  · refine (angDeriv _ _ _ _ _ _ 0 dX dY dt h'.rot).neg.congr_deriv ?_
    simp only [zero_mul]
    rw [gramD_rot, ← D_gram, e, eX, eY, e4]; unfold J; field_simp
    rw [eS, ep]; ring
  · refine (angDeriv _ _ _ _ _ _ 0 dY dt dX h'.rot.rot).neg.congr_deriv ?_
    simp only [zero_mul]
    rw [gramD_rot, gramD_rot, ← D_gram, e, eX, eY, e4]; unfold J; field_simp
    rw [eS, ep]; ring

/-- "For the mixed entries add to `(α₁,-α₂,-α₃)` at `O` the vector
`β Z (H, 1.5 - J/S, -.5 + 4p/3 - J/S)`": the entry `OA`, `β = .065`. -/
theorem mixed_OA {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    entry (alpha 0) 3 f = alpha 0 0 0 f + 0.065 * Z 0 0 f * H f ∧
    -entry (alpha 1) 3 f = -alpha 1 0 0 f + 0.065 * Z 0 0 f * (1.5 - J / S 0 f) ∧
    -entry (alpha 2) 3 f =
      -alpha 2 0 0 f + 0.065 * Z 0 0 f * (-0.5 + 4 * p 0 f / 3 - J / S 0 f) := by
  obtain ⟨a, b, d⟩ := ray_deriv hf 0.13 0.13
  have b' := b.neg; have d' := d.neg
  simp only [neg_neg, Pi.neg_def] at b' d'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [entry, Matrix.cons_val]
  · rw [a.deriv]; ring
  · rw [b'.deriv]; ring
  · rw [d'.deriv]; ring
/-- "At `OB` average the last two components", `β = .13`. -/
theorem mixed_OB {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    entry (alpha 0) 4 f = alpha 0 0 0 f + 0.13 * Z 0 0 f * H f ∧
    -entry (alpha 1) 4 f = -alpha 1 0 0 f +
      0.13 * Z 0 0 f * (((1.5 - J / S 0 f) + (-0.5 + 4 * p 0 f / 3 - J / S 0 f)) / 2) ∧
    -entry (alpha 2) 4 f = -alpha 2 0 0 f +
      0.13 * Z 0 0 f * (((1.5 - J / S 0 f) + (-0.5 + 4 * p 0 f / 3 - J / S 0 f)) / 2) := by
  obtain ⟨a, b, d⟩ := ray_deriv hf 0.26 0
  have b' := b.neg; have d' := d.neg
  simp only [neg_neg, Pi.neg_def] at b' d'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [entry, Matrix.cons_val]
  · rw [a.deriv]; ring
  · rw [b'.deriv]; ring
  · rw [d'.deriv]; ring

/-! ### Fourth derivatives on `[0,1]` -/

theorem D4_iter {F G : ℝ → ℝ} (h : D4 F G) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 F (Icc 0 1) f = G f := by
  obtain ⟨a, b, d, h⟩ := h
  have u : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have step : ∀ {A B C : ℝ → ℝ}, EqOn A B (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt B (C x) x) →
      EqOn (derivWithin A (Icc 0 1)) C (Icc 0 1) := fun {A B C} e k x hx => by
    rw [derivWithin_congr e (e hx)]; exact (k x hx).hasDerivWithinAt.derivWithin (u x hx)
  have e0 : EqOn (iteratedDerivWithin 0 F (Icc 0 1)) F (Icc 0 1) := fun x _ => by simp
  have e1 : EqOn (iteratedDerivWithin 1 F (Icc 0 1)) a (Icc 0 1) := by
    rw [iteratedDerivWithin_succ]; exact step e0 fun x hx => (h x hx).1
  have e2 : EqOn (iteratedDerivWithin 2 F (Icc 0 1)) b (Icc 0 1) := by
    rw [iteratedDerivWithin_succ]; exact step e1 fun x hx => (h x hx).2.1
  have e3 : EqOn (iteratedDerivWithin 3 F (Icc 0 1)) d (Icc 0 1) := by
    rw [iteratedDerivWithin_succ]; exact step e2 fun x hx => (h x hx).2.2.1
  have e4 : EqOn (iteratedDerivWithin 4 F (Icc 0 1)) G (Icc 0 1) := by
    rw [iteratedDerivWithin_succ]; exact step e3 fun x hx => (h x hx).2.2.2
  exact e4 hf
/-- the same when the function agrees with `F` on `[0,1]` only -/
theorem D4_iter' {F F' G : ℝ → ℝ} (h : D4 F G) (e : EqOn F' F (Icc 0 1)) {f : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) : iteratedDerivWithin 4 F' (Icc 0 1) f = G f := by
  rw [iteratedDerivWithin_congr e hf]; exact D4_iter h hf

/-! ### "The edge" -/

/-- the coefficients `a = 1 - 1.5β`, `b = -g + β(3+c)/2`, `e = cβ/2` -/
noncomputable def ca (β : ℝ) : ℝ := 1 - 1.5 * β
noncomputable def cb (v β : ℝ) : ℝ := -g v + β * (3 + c) / 2
noncomputable def ce (β : ℝ) : ℝ := c * β / 2
/-- `E = (√2/g)(p-c)²(ap+b+e/p)p^{-1/2}` -/
noncomputable def E (v β f : ℝ) : ℝ :=
  √2 / g v * (p v f - c) ^ 2 * (ca β * p v f + cb v β + ce β / p v f) * p v f ^ (-(1 / 2) : ℝ)
/-- `15ap⁴ + 9(2ca-b)p³ + 15(c²a-2cb+e)p² + 105(2ce-c²b)p - 945c²e` -/
noncomputable def Q (a b e p : ℝ) : ℝ :=
  15 * a * p ^ 4 + 9 * (2 * c * a - b) * p ^ 3 + 15 * (c ^ 2 * a - 2 * c * b + e) * p ^ 2
    + 105 * (2 * c * e - c ^ 2 * b) * p - 945 * c ^ 2 * e
/-- the five pairs `(v,β)` in use -/
def Five (v β : ℝ) : Prop := (v, β) = (0, 0) ∨ (v, β) = (0.13, 0) ∨ (v, β) = (0.26, 0) ∨
  (v, β) = (0, 0.065) ∨ (v, β) = (0, 0.13)

theorem p_eq (v f : ℝ) : p v f = 16 / 27 + 0.6 * g v * f := by unfold p t K ell; ring
theorem p_ell (v f : ℝ) : p v f = c + ell v * f := by unfold p t c; ring
theorem c_eq : c = 16 / 27 := by unfold c K; norm_num

theorem E_EE {v β f : ℝ} (h : 0 < p v f) : E v β f = EE (g v) (ca β) (cb v β) (ce β) f := by
  unfold E EE
  rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow, ← p_eq, ← c_eq]
  ring

/-- "using `p_v = -.6f`" -/
theorem p_v (v f : ℝ) : HasDerivAt (fun v => p v f) (-(0.6 * f)) v :=
  (variations f v).1.1.const_sub 1

theorem p_pos {v f : ℝ} (hv : v ∈ Icc (0 : ℝ) 0.26) (hf : 0 ≤ f) : 0 < p v f := by
  rw [p_eq]; unfold g
  have : 0 ≤ 0.6 * (1 - v) * f := by
    have : 0 ≤ 1 - v := by linarith [hv.2]
    positivity
  linarith

/-- "by differentiating in `v` at `O`": the derivative of `Û` along `x ↦ (x v₀, x d₀)` at `0`. The
`d²` term does not contribute. -/
theorem Uh_ray {f : ℝ} (hf : 0 ≤ f) (v₀ d₀ : ℝ) :
    HasDerivAt (fun x => Uh (x * v₀) (x * d₀) f)
      (v₀ * (√2 * (0.6 * f) ^ 2 * (-√(p 0 f) - 0.6 * f / (2 * √(p 0 f)) + 2 / √(p 0 f)
        - 0.6 * f / (2 * p 0 f * √(p 0 f))))) 0 := by
  have hp : 0 < p 0 f := p_pos (by norm_num) hf
  have i := (hasDerivAt_id (0 : ℝ)).mul_const v₀
  have j := (hasDerivAt_id (0 : ℝ)).mul_const d₀
  simp only [id, one_mul] at i j
  have dg : HasDerivAt (fun x => g (x * v₀)) (-v₀) 0 := i.const_sub 1
  have dp : HasDerivAt (fun x => p (x * v₀) f) (-(0.6 * f) * v₀) 0 := by
    have h := p_v (0 * v₀) f
    exact HasDerivAt.comp (h₂ := fun v => p v f) (0 : ℝ) h i
  have hp' : p (0 * v₀) f ≠ 0 := by rw [zero_mul]; exact hp.ne'
  have ds := dp.sqrt hp'
  have hr := Real.sqrt_pos.2 hp
  have hr2 := Real.sq_sqrt hp.le
  have hs0 : √(p (0 * v₀) f) ≠ 0 := by rw [zero_mul]; exact hr.ne'
  refine ((((dg.mul ds).sub ((dg.pow 2).div ds hs0)).add
    ((j.pow 2).const_mul ((0.6 * f - K) / (2 * √(c + 0.6 * f))))).const_mul
      (√2 * (0.6 * f) ^ 2)).congr_deriv ?_
  have g0 : g 0 = 1 := by unfold g; norm_num
  simp only [zero_mul, g0, Pi.pow_apply]
  obtain ⟨r, er⟩ : ∃ r, r = √(p 0 f) := ⟨_, rfl⟩
  rw [← er] at hr hr2 ⊢
  rw [← hr2]
  field_simp
  ring

/-- "Then `Û = E` except at `A`, where it is `E(A) + (.13)² E(O)/2`." -/
theorem Uh_entry {f : ℝ} (hf : 0 ≤ f) :
    entry Uh 0 f = E 0 0 f ∧ entry Uh 1 f = E 0.13 0 f + 0.13 ^ 2 * E 0 0 f / 2 ∧
    entry Uh 2 f = E 0.26 0 f ∧ entry Uh 3 f = E 0 0.065 f ∧ entry Uh 4 f = E 0 0.13 f := by
  have h0 : 0 < p 0 f := p_pos (by norm_num) hf
  have h1 : 0 < p 0.13 f := p_pos (by norm_num) hf
  have h2 : 0 < p 0.26 f := p_pos (by norm_num) hf
  have ho : c + 0.6 * f = p 0 f := by rw [p_eq, c_eq]; unfold g; ring
  have gen : ∀ v, 0 < p v f → 0 < g v →
      √2 * (0.6 * f) ^ 2 * (g v * √(p v f) - g v ^ 2 / √(p v f)) = E v 0 f := by
    intro v h h0
    have hr := Real.sqrt_pos.2 h
    have hr2 := Real.sq_sqrt h.le
    unfold E ca cb ce
    rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow, show p v f - c = 0.6 * g v * f by
      rw [p_eq, c_eq]; ring]
    field_simp
    rw [hr2]; ring
  have g0 : g 0 = 1 := by unfold g; norm_num
  have n0 := gen 0 h0 (by unfold g; norm_num)
  have n1 := gen 0.13 h1 (by unfold g; norm_num)
  have n2 := gen 0.26 h2 (by unfold g; norm_num)
  have hr := Real.sqrt_pos.2 h0
  have hr2 := Real.sq_sqrt h0.le
  have hf6 : 0.6 * f = p 0 f - c := by rw [← ho]; ring
  have mix : ∀ β : ℝ, Uh 0 0 f + 1 / 2 * (2 * β * (√2 * (0.6 * f) ^ 2 * (-√(p 0 f)
      - 0.6 * f / (2 * √(p 0 f)) + 2 / √(p 0 f) - 0.6 * f / (2 * p 0 f * √(p 0 f)))))
      = E 0 β f := by
    intro β
    unfold Uh E ca cb ce
    rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ho, g0, hf6]
    obtain ⟨r, er⟩ : ∃ r, r = √(p 0 f) := ⟨_, rfl⟩
    rw [← er] at hr hr2 ⊢
    rw [← hr2]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [entry, Matrix.cons_val]
  · rw [← n0]; unfold Uh; ring
  · rw [← n1, ← n0]; unfold Uh
    rw [ho, g0, hf6]
    have : K = 1 - c := by unfold c; ring
    rw [this]
    generalize √(p 0.13 f) = q
    generalize √2 = w
    obtain ⟨r, er⟩ : ∃ r, r = √(p 0 f) := ⟨_, rfl⟩
    rw [← er] at hr hr2 ⊢
    rw [← hr2]
    have : (r ^ 2 - c - (1 - c)) / (2 * r) = (1 * r - 1 ^ 2 / r) / 2 := by field_simp; ring
    rw [this]; ring
  · rw [← n2]; unfold Uh; ring
  · rw [(Uh_ray hf 0.13 0.13).deriv, ← mix]; ring
  · rw [(Uh_ray hf 0.26 0).deriv, ← mix]; ring

/-- "Expanding in powers of `p`" -/
theorem E_expand (a b e : ℝ) {p : ℝ} (hp : p ≠ 0) :
    (p - c) ^ 2 * (a * p + b + e / p) = a * p ^ 3 + (b - 2 * c * a) * p ^ 2
      + (c ^ 2 * a - 2 * c * b + e) * p + (c ^ 2 * b - 2 * c * e) + c ^ 2 * e / p := by
  field_simp; ring

theorem g_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 0.26) : 0 < g v ∧ g v ≤ 1 := by
  unfold g; constructor <;> linarith [hv.1, hv.2]

theorem E_D4 {v : ℝ} (β : ℝ) (hv : v ∈ Icc (0 : ℝ) 0.26) :
    D4 (E v β) (E4 (g v) (ca β) (cb v β) (ce β)) := by
  refine (EE_D4 _ _ _ (g_pos hv).1 (g_pos hv).2).congr' fun f hf _ => E_EE ?_
  rw [p_eq]; nlinarith [(g_pos hv).1, (g_pos hv).2]

theorem rp11 {x : ℝ} (h : 0 < x) : x ^ (11 / 2 : ℝ) = x ^ 5 * √x := by
  rw [← rp 5 h]; norm_num

/-- the displayed formula for the fourth derivative:
`-16 g p^{11/2} E⁗ / (√2 ℓ⁴) = 15ap⁴ + 9(2ca-b)p³ + 15(c²a-2cb+e)p² + 105(2ce-c²b)p - 945c²e` -/
theorem E_fourth {v : ℝ} (β : ℝ) (hv : v ∈ Icc (0 : ℝ) 0.26) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    -16 * g v * p v f ^ (11 / 2 : ℝ) * iteratedDerivWithin 4 (E v β) (Icc 0 1) f
      / (√2 * ell v ^ 4) = Q (ca β) (cb v β) (ce β) (p v f) := by
  have hp := p_pos hv hf.1
  have hg := (g_pos hv).1
  have hr := Real.sqrt_pos.2 hp
  have h2 := s2p
  rw [D4_iter (E_D4 β hv) hf, rp11 hp]
  unfold E4
  rw [← p_eq]
  have : EQ (ca β) (cb v β) (ce β) (p v f) = Q (ca β) (cb v β) (ce β) (p v f) := by
    unfold EQ Q; rw [c_eq]
  rw [this]; unfold ell
  field_simp

/-- "Absorb the last term into the preceding one using `p ≥ c`." -/
theorem absorb {e p : ℝ} (he : 0 ≤ e) (hp : c ≤ p) : 945 * c ^ 2 * e ≤ 945 * c * e * p := by
  have hc : 0 < c := by rw [c_eq]; norm_num
  have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 945 * c * e)
  linarith
theorem c_le_p {v f : ℝ} (hv : v ∈ Icc (0 : ℝ) 0.26) (hf : 0 ≤ f) : c ≤ p v f := by
  rw [p_ell]; unfold ell
  have := (g_pos hv).1
  have : 0 ≤ 0.6 * g v * f := by positivity
  linarith

theorem five_good {v β : ℝ} (h : Five v β) : Good (ca β) (cb v β) (ce β) := by
  unfold ca cb ce g; rw [c_eq]
  rcases h with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> apply good_of <;>
    norm_num
/-- "Substitution gives a lower bound `12p⁴ + 15p³ + 18p² + 11p`." -/
theorem Q_ge {v β : ℝ} (h : Five v β) {p : ℝ} (hp : c ≤ p) :
    12 * p ^ 4 + 15 * p ^ 3 + 18 * p ^ 2 + 11 * p ≤ Q (ca β) (cb v β) (ce β) p := by
  have := five_good h p (by rw [← c_eq]; exact hp)
  unfold EQ at this; unfold Q; rw [c_eq] at *; exact this

/-- the bound divided by `p^{11/2}` -/
noncomputable def low (p : ℝ) : ℝ :=
  (12 * p ^ 4 + 15 * p ^ 3 + 18 * p ^ 2 + 11 * p) / p ^ (11 / 2 : ℝ)
/-- "After division by `p^{11/2}` this decreases in `p`." -/
theorem low_anti : StrictAntiOn low (Ioi 0) := by
  intro p hp q hq hpq
  have hp : 0 < p := hp
  have hq : 0 < q := hq
  have e : ∀ x : ℝ, 0 < x → low x =
      (12 * (1 / x) + 15 * (1 / x) ^ 2 + 18 * (1 / x) ^ 3 + 11 * (1 / x) ^ 4) * (1 / √x) := by
    intro x hx
    have := Real.sqrt_pos.2 hx
    unfold low; rw [rp11 hx]; field_simp
  rw [e p hp, e q hq]
  have hi : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp hpq
  have hr := Real.sqrt_pos.2 hp
  have hs := Real.sqrt_pos.2 hq
  have hj : 1 / √q < 1 / √p := one_div_lt_one_div_of_lt hr (Real.sqrt_lt_sqrt hp.le hpq)
  have hq' : 0 < 1 / q := by positivity
  gcongr

/-- "At `A, OA`, setting `p = c + ℓ` gives `-E⁗ > 1/4` by squaring": the value there. -/
theorem quarter {v : ℝ} (hv : v = 0.13 ∨ v = 0) :
    1 / 4 < √2 * ell v ^ 4 / (16 * g v) * low (c + ell v) := by
  have h2 : 1.414 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have key : ∀ q s r : ℝ, 0 < q → 0 < s → q ≤ s ^ 2 → 0 < r →
      1 / 4 < 1.414 * r * ((12 * q ^ 4 + 15 * q ^ 3 + 18 * q ^ 2 + 11 * q) / (q ^ 5 * s)) →
      1 / 4 < √2 * r * low q := by
    intro q s r hq hs hqs hr hv
    have hrs : √q ≤ s := by rw [Real.sqrt_le_left hs.le]; exact hqs
    have := Real.sqrt_pos.2 hq
    refine hv.trans_le ?_
    unfold low; rw [rp11 hq]
    gcongr
  rw [mul_div_assoc]
  rcases hv with rfl | rfl
  · refine key _ 1.0558 _ ?_ ?_ ?_ ?_ ?_ <;> (try unfold ell g) <;> (try rw [c_eq]) <;> norm_num
  · refine key _ 1.0921 _ ?_ ?_ ?_ ?_ ?_ <;> (try unfold ell g) <;> (try rw [c_eq]) <;> norm_num

theorem E_low {v β : ℝ} (h : Five v β) (hv : v ∈ Icc (0 : ℝ) 0.26) {f : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) :
    √2 * ell v ^ 4 / (16 * g v) * low (c + ell v) ≤
      -iteratedDerivWithin 4 (E v β) (Icc 0 1) f := by
  have hp := p_pos hv hf.1
  have hg := (g_pos hv).1
  have hl : 0 < ell v := by unfold ell; positivity
  have h2 := s2p
  have hle : p v f ≤ c + ell v := by rw [p_ell]; nlinarith [hf.2]
  have hc := c_le_p hv hf.1
  have hP : 0 < p v f ^ (11 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
  have e : -iteratedDerivWithin 4 (E v β) (Icc 0 1) f =
      √2 * ell v ^ 4 / (16 * g v) * (Q (ca β) (cb v β) (ce β) (p v f) / p v f ^ (11 / 2 : ℝ)) := by
    rw [← E_fourth β hv hf]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (low_anti.antitoneOn hp (hp.trans_le hle) hle).trans ?_
  unfold low
  exact div_le_div_of_nonneg_right (Q_ge h hc) hP.le
theorem low_pos {q : ℝ} (hq : 0 < q) : 0 < low q := by
  have := Real.rpow_pos_of_pos hq (11 / 2 : ℝ)
  unfold low; positivity
theorem E_neg {v β : ℝ} (h : Five v β) (hv : v ∈ Icc (0 : ℝ) 0.26) {f : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) : iteratedDerivWithin 4 (E v β) (Icc 0 1) f < 0 := by
  have hg := (g_pos hv).1
  have hl : 0 < ell v := by unfold ell; positivity
  have hc : 0 < c := by rw [c_eq]; norm_num
  have h1 := low_pos (add_pos hc hl)
  have h2 := E_low h hv hf
  have h3 := s2p
  have : 0 < √2 * ell v ^ 4 / (16 * g v) * low (c + ell v) := by positivity
  linarith
/-- "gives `-E⁗ > 1/4`" at `A, OA`, for all `f` in `[0,1]` -/
theorem E_quarter {v β : ℝ} (h : (v, β) = (0.13, 0) ∨ (v, β) = (0, 0.065)) {f : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) : 1 / 4 < -iteratedDerivWithin 4 (E v β) (Icc 0 1) f := by
  rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact (quarter (Or.inl rfl)).trans_le (E_low (Or.inr (Or.inl rfl)) (by norm_num) hf)
  · exact (quarter (Or.inr rfl)).trans_le
      (E_low (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by norm_num) hf)

theorem Uh_D4 (I : Fin 5) : ∃ F G, D4 F G ∧ EqOn (entry Uh I) F (Icc 0 1) ∧
    (∀ f ∈ Icc (0 : ℝ) 1, G f ≤ 0) ∧ (I = 1 ∨ I = 3 → ∀ f ∈ Icc (0 : ℝ) 1, G f < -(1 / 4)) := by
  have v0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0.26 := by norm_num
  have v1 : (0.13 : ℝ) ∈ Icc (0 : ℝ) 0.26 := by norm_num
  have v2 : (0.26 : ℝ) ∈ Icc (0 : ℝ) 0.26 := by norm_num
  have f0 : Five 0 0 := Or.inl rfl
  have f3 : Five 0 0.065 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have neg : ∀ {v β}, Five v β → v ∈ Icc (0 : ℝ) 0.26 → ∀ f ∈ Icc (0 : ℝ) 1,
      E4 (g v) (ca β) (cb v β) (ce β) f < 0 := fun h hv f hf => by
    rw [← D4_iter (E_D4 _ hv) hf]; exact E_neg h hv hf
  fin_cases I
  · exact ⟨_, _, E_D4 0 v0, fun f hf => (Uh_entry hf.1).1, fun f hf => (neg f0 v0 f hf).le, by simp⟩
  · have q : ∀ f ∈ Icc (0 : ℝ) 1, E4 (g 0.13) (ca 0) (cb 0.13 0) (ce 0) f +
        0.13 ^ 2 / 2 * E4 (g 0) (ca 0) (cb 0 0) (ce 0) f < -(1 / 4) := fun f hf => by
      have a := E_quarter (Or.inl rfl) hf
      rw [D4_iter (E_D4 _ v1) hf] at a
      have b := neg f0 v0 f hf
      nlinarith
    exact ⟨_, _, (E_D4 0 v1).add ((E_D4 0 v0).smul (0.13 ^ 2 / 2)),
      fun f hf => ((Uh_entry hf.1).2.1).trans (by ring), fun f hf => (q f hf).le.trans (by norm_num),
      fun _ => q⟩
  · exact ⟨_, _, E_D4 0 v2, fun f hf => (Uh_entry hf.1).2.2.1,
      fun f hf => (neg (Or.inr (Or.inr (Or.inl rfl))) v2 f hf).le, by simp⟩
  · exact ⟨_, _, E_D4 0.065 v0, fun f hf => (Uh_entry hf.1).2.2.2.1,
      fun f hf => (neg f3 v0 f hf).le, fun _ f hf => by
        have a := E_quarter (Or.inr rfl) hf
        rw [D4_iter (E_D4 _ v0) hf] at a; linarith⟩
  · exact ⟨_, _, E_D4 0.13 v0, fun f hf => (Uh_entry hf.1).2.2.2.2,
      fun f hf => (neg (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) v0 f hf).le, by simp⟩

/-- "Thus `Û⁗ ≤ 0` everywhere and is below `-1/4` at those two entries." -/
theorem Uh_fourth (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry Uh I) (Icc 0 1) f ≤ 0 ∧
    (I = 1 ∨ I = 3 → iteratedDerivWithin 4 (entry Uh I) (Icc 0 1) f < -(1 / 4)) := by
  obtain ⟨F, G, h, e, a, b⟩ := Uh_D4 I
  rw [D4_iter' h e hf]; exact ⟨a f hf, fun hI => b hI f hf⟩

/-! ### "The angles": the polynomial vectors, the table, the recurrence -/

/-- the polynomial vectors `(U, V, Z)` of the five entries, with their degrees `n` -/
def T (I : Fin 5) : Tab := ![tO, tA, tB, tOA, tOB] I
def Nn (I : Fin 5) : Nd := ![nO, nA, nB, nO, nO] I
def hh (I : Fin 5) : ℕ := ![3, 3, 3, 4, 4] I
def ii (I : Fin 5) : ℕ := ![4, 4, 4, 5, 5] I
def kk (I : Fin 5) : ℕ := ![0, 4, 0, 0, 0] I
/-- the multiplier `B_* = D^{7/2} S⁴`, "including a further factor `p⁴` at `A` and `DS` at
`OA, OB`" -/
noncomputable def Bst (I : Fin 5) (f : ℝ) : ℝ :=
  D (vI I) (dI I) f ^ (7 / 2 : ℝ) * S (vI I) f ^ 4 *
    ![1, p (vI I) f ^ 4, 1, D (vI I) (dI I) f * S (vI I) f, D (vI I) (dI I) f * S (vI I) f] I

theorem node (I : Fin 5) (f : ℝ) : ev (Nn I).DL f = D (vI I) (dI I) f ∧
    ev (Nn I).SL f = S (vI I) f ∧ ev (Nn I).pL f = p (vI I) f := by
  rw [ev_DL, ev_SL, ev_pL, ev_tL]
  fin_cases I <;>
    simp only [Nn, vI, dI, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nO, nA, nB, D, S, p, t, ell, g, X, Y, K, gramD] <;>
    push_cast <;> refine ⟨by ring, by ring, by ring⟩
theorem node_pos (I : Fin 5) : (Nn I).Pos := by
  fin_cases I
  exacts [pos_O, pos_A, pos_B, pos_O, pos_O]
theorem Bst_eq (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    Bst I f = Bs (Nn I) (hh I) (ii I) (kk I) f := by
  obtain ⟨a, b, e⟩ := node I f
  have hD := (node_pos I f hf).1
  rw [a] at hD
  unfold Bst Bs
  rw [a, b, e, show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, rp 3 hD]
  fin_cases I <;> simp [hh, ii, kk] <;> ring
theorem Bst_pos (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) : 0 < Bst I f := by
  rw [Bst_eq I hf]; exact Bs_pos (node_pos I) _ _ _ hf

/-- the entries of the angles are those of `LongDefs` -/
theorem entry_ent (I : Fin 5) (i : Fin 3) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    entry (alpha i) I f = ent I i f + Astar := by
  have hD := (dots_of (Or.inl rfl) hf).2.1
  have eZ : Z 0 0 f = 1 / √(gramD (lt 0 0 f) (1 / 2) (1 / 2)) := by
    rw [Z_eq hD, D_gram, show t 0 f = lt 0 0 f by rw [← t_eq]; norm_num,
      show X 0 0 = 1 / 2 by unfold X; norm_num, show Y 0 0 = 1 / 2 by unfold Y; norm_num]
  have eS : S 0 f = 1 + lt 0 0 f := by unfold S; rw [← t_eq]; norm_num
  have ep : p 0 f = 1 - lt 0 0 f := by unfold p; rw [← t_eq]; norm_num
  have eH : H f = (2 * (16 / 27) - 0.6 * f) / 3 := by unfold H; rw [c_eq]
  have eJ : J = (1 + 11 / 27) / 2 := rfl
  have o0 := alpha_O 0 f
  have o1 := alpha_O 1 f
  have o2 := alpha_O 2 f
  fin_cases I
  · change alpha i 0 0 f = dev i 0 0 f + _; linarith [alpha_O i f]
  · change alpha i 0.13 0.13 f = dev i 1 0 f + _; linarith [alpha_A i f]
  · change alpha i 0.26 0 f = dev i 0 1 f + _; linarith [alpha_B i f]
  · obtain ⟨a, b, e⟩ := mixed_OA hf
    rw [eZ, eH] at a; rw [eZ, eS, eJ] at b; rw [eZ, eS, ep, eJ] at e
    fin_cases i
    · change entry (alpha 0) 3 f = dev 0 0 0 f + mixInc 0 0.065 0 0 f + _
      simp only [mixInc, Matrix.cons_val_zero]; linear_combination o0 + a
    · change entry (alpha 1) 3 f = dev 1 0 0 f + mixInc 1 0.065 1.5 0 f + _
      simp only [mixInc, Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination o1 - b
    · change entry (alpha 2) 3 f = dev 2 0 0 f + mixInc 1 0.065 (-0.5) 1 f + _
      simp only [mixInc, Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination o2 - e
  · obtain ⟨a, b, e⟩ := mixed_OB hf
    rw [eZ, eH] at a; rw [eZ, eS, ep, eJ] at b; rw [eZ, eS, ep, eJ] at e
    fin_cases i
    · change entry (alpha 0) 4 f = dev 0 0 0 f + mixInc 0 0.13 0 0 f + _
      simp only [mixInc, Matrix.cons_val_zero]; linear_combination o0 + a
    · change entry (alpha 1) 4 f = dev 1 0 0 f + mixInc 1 0.13 0.5 0.5 f + _
      simp only [mixInc, Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination o1 - b
    · change entry (alpha 2) 4 f = dev 2 0 0 f + mixInc 1 0.13 0.5 0.5 f + _
      simp only [mixInc, Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination o2 - e

/-- the fourth derivative of an angle entry -/
noncomputable def GG (I : Fin 5) (i : Fin 3) (f : ℝ) : ℝ :=
  -(ev ((T I).P i) f) / Bs (Nn I) (hh I) (ii I) (kk I) f
theorem ent_D4 (I : Fin 5) (i : Fin 3) : D4 (ent I i) (GG I i) := by
  fin_cases I
  exacts [dev_O i, dev_A i, dev_B i, ent_OA i, ent_OB i]
theorem const_D4 (a : ℝ) : D4 (fun _ => a) (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun f _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩
theorem ang_iter (I : Fin 5) (i : Fin 3) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f = GG I i f := by
  rw [D4_iter' ((ent_D4 I i).add (const_D4 Astar)) (fun x hx => entry_ent I i hx) hf, add_zero]
theorem ok_T (I : Fin 5) : (T I).ok = true := by
  fin_cases I
  exacts [ok_O, ok_A, ok_B, ok_OA, ok_OB]

/-- the rows `(U_j, V_j, Z_j)` -/
def row (I : Fin 5) (i : Fin 3) (j : ℕ) : ℚ := ![(T I).Uj j, (T I).Vj j, (T I).Zj j] i
/-- "clear the denominators in `-(α₁,α₂,α₃)⁗` by the positive multiplier `B_*`. Write the resulting
polynomial vector as `∑_{j=0}^n C(n,j) f^j (1-f)^{n-j} (U_j,V_j,Z_j)`." -/
theorem angles_fourth (I : Fin 5) (i : Fin 3) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    0 < Bst I f ∧ -iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f * Bst I f =
      ∑ j ∈ range ((T I).n + 1), (((T I).n).choose j : ℝ) * f ^ j * (1 - f) ^ ((T I).n - j)
        * row I i j := by
  have hB := Bst_pos I hf
  refine ⟨hB, ?_⟩
  rw [ang_iter I i hf, Bst_eq I hf]
  rw [Bst_eq I hf] at hB
  have h := ok_T I
  simp only [Tab.ok, Bool.and_eq_true] at h
  have e : -GG I i f * Bs (Nn I) (hh I) (ii I) (kk I) f = ev ((T I).P i) f := by
    unfold GG; field_simp
  rw [e]
  fin_cases i
  exacts [ev_bern h.1.1 f, ev_bern h.1.2 f, ev_bern h.2 f]

/-- the row "`n`" of the table: `7, 11, 7, 10, 10` -/
theorem table_n : (fun I => (T I).n) = ![7, 11, 7, 10, 10] := by
  funext I; fin_cases I <;> rfl
/-- the first row counted: "Omit `j = 0,1` at `A, OA` only." -/
def j₀ (I : Fin 5) : ℕ := ![0, 2, 0, 2, 0] I
/-- the two printed rows of minima, in millionths -/
def tab1 (I : Fin 5) : ℚ := ![14095, 1236, 23681, 49797, 37779] I
def tab2 (I : Fin 5) : ℚ := ![54686, 2657, 2229, 11631, 8814] I
/-- The table, "rounded down in millionths", with `m_j = min(V_j,Z_j)`: every entry is a lower bound
for all `j` counted, and some `j` is less than one millionth above it. -/
theorem table_minima (I : Fin 5) :
    (∀ j < (T I).n + 1, j₀ I ≤ j →
      tab1 I / 10 ^ 6 ≤ min (row I 1 j) (row I 2 j) ∧
      tab2 I / 10 ^ 6 ≤ min (row I 1 j) (row I 2 j) + 8 / 10 * row I 0 j) ∧
    (∃ j < (T I).n + 1, j₀ I ≤ j ∧ min (row I 1 j) (row I 2 j) < (tab1 I + 1) / 10 ^ 6) ∧
    (∃ j < (T I).n + 1, j₀ I ≤ j ∧
      min (row I 1 j) (row I 2 j) + 8 / 10 * row I 0 j < (tab2 I + 1) / 10 ^ 6) := by
  fin_cases I <;> decide +kernel

/-- the two exceptional entries -/
def Two (I : Fin 5) : Prop := I = 1 ∨ I = 3
theorem omitted_T {I : Fin 5} (hI : Two I) :
    ∃ B2 : ℚ, (B2 : ℝ) = Bst I 0 ^ 2 ∧ (T I).omitted B2 := by
  rcases hI with rfl | rfl
  · refine ⟨_, ?_, omitted_A⟩
    rw [Bst_eq 1 (by simp)]
    change _ = Bs nA 3 4 4 0 ^ 2
    rw [Bs0_sq _ _ _ _ (pos_A 0 (by simp)).1, ev_zero, ev_zero, ev_zero]; push_cast; ring
  · refine ⟨_, ?_, omitted_OA⟩
    rw [Bst_eq 3 (by simp)]
    change _ = Bs nO 4 5 0 0 ^ 2
    rw [Bs0_sq _ _ _ _ (pos_O 0 (by simp)).1, ev_zero, ev_zero]; push_cast; ring
/-- "For the four omitted rows direct substitution gives `U_j + .95 Z_j ≥ 0`, `V_j + Z_j ≥ 0`,
`0 ≤ -Z_j/B_*(0) ≤ .5` for `j = 0` and `≤ .271` for `j = 1`." -/
theorem omitted_rows {I : Fin 5} (hI : Two I) {j : ℕ} (hj : j < 2) :
    0 ≤ (row I 0 j : ℝ) + 0.95 * row I 2 j ∧ 0 ≤ (row I 1 j : ℝ) + row I 2 j ∧
      0 ≤ -(row I 2 j : ℝ) / Bst I 0 ∧
      -(row I 2 j : ℝ) / Bst I 0 ≤ if j = 0 then 0.5 else 0.271 := by
  obtain ⟨B2, hB2, h⟩ := omitted_T hI
  have hB := Bst_pos I (f := 0) (by simp)
  obtain ⟨o1, o2, o3, o4⟩ := h j hj
  have o3' : (row I 2 j : ℝ) ≤ 0 := by exact_mod_cast o3
  refine ⟨?_, by exact_mod_cast o2, div_nonneg (by linarith) hB.le, ?_⟩
  · have : (0 : ℝ) ≤ ((T I).Uj j + 95 / 100 * (T I).Zj j : ℚ) := by exact_mod_cast o1
    push_cast at this
    have e : (0.95 : ℝ) = 95 / 100 := by norm_num
    rw [e]; exact this
  · rw [div_le_iff₀ hB]
    have o4' : (row I 2 j : ℝ) ^ 2 ≤ (((if j = 0 then 1 / 2 else 271 / 1000 : ℚ) : ℝ)) ^ 2 * B2 := by
      exact_mod_cast o4
    rw [hB2, ← mul_pow] at o4'
    have e : ((if j = 0 then 1 / 2 else 271 / 1000 : ℚ) : ℝ) = if j = 0 then 0.5 else 0.271 := by
      split_ifs <;> norm_num
    rw [e] at o4'
    have hq : (0 : ℝ) ≤ if j = 0 then 0.5 else 0.271 := by split_ifs <;> norm_num
    exact le_of_sq_le_sq (by rw [neg_sq]; exact o4') (by positivity)

/-- "Cancel `p` first if `X = Y`." -/
theorem cancel_p {X t : ℝ} (h1 : 1 - t ≠ 0) (h2 : 1 + t ≠ 0) :
    (X - X * t) / ((1 + t) * (1 - t)) = X / (1 + t) := by field_simp

/-- "Differentiating a term `P/(D^{h+1/2} S^i p^k)` replaces its numerator by
`D T P' + {ℓ D (iT/S - kT/p) - (h+1/2) D' T} P`, `T = S^{[i>0]} p^{[k>0]}`, increasing `h` and each
positive exponent `i, k` by one", for any differentiable `P`, `D` and `S' = -ℓ`, `p' = ℓ`. -/
theorem recurrence {P D S p : ℝ → ℝ} {P' D' ℓ f : ℝ} (h i k : ℕ)
    (dP : HasDerivAt P P' f) (dD : HasDerivAt D D' f) (dS : HasDerivAt S (-ℓ) f)
    (dp : HasDerivAt p ℓ f) (hD : 0 < D f) (hS : 0 < S f) (hp : 0 < p f) :
    let T := S f ^ (if 0 < i then 1 else 0) * p f ^ (if 0 < k then 1 else 0)
    HasDerivAt (fun f => P f / (D f ^ ((h : ℝ) + 1 / 2) * S f ^ i * p f ^ k))
      ((D f * T * P' + (ℓ * D f * (i * T / S f - k * T / p f) - ((h : ℝ) + 1 / 2) * D' * T) * P f) /
        (D f ^ (((h + 1 : ℕ) : ℝ) + 1 / 2) * S f ^ (if 0 < i then i + 1 else 0)
          * p f ^ (if 0 < k then k + 1 else 0))) f := by
  intro T
  have hT : 0 < T := by positivity
  have hr := Real.rpow_pos_of_pos hD ((h : ℝ) + 1 / 2)
  have hG : HasDerivAt (fun f => D f ^ ((h : ℝ) + 1 / 2))
      (D f ^ ((h : ℝ) + 1 / 2) * (((h : ℝ) + 1 / 2) * D' / D f)) f := by
    refine (dD.rpow_const (p := (h : ℝ) + 1 / 2) (Or.inl hD.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hD.ne']; field_simp
  have hS1 : HasDerivAt S (S f * (-ℓ / S f)) f := dS.congr_deriv (by field_simp)
  have hp1 : HasDerivAt p (p f * (ℓ / p f)) f := dp.congr_deriv (by field_simp)
  refine (div_logd dP (mul_logd (mul_logd hG (pow_logd hS1 i)) (pow_logd hp1 k))
    (by positivity)).congr_deriv ?_
  have e1 : D f ^ (((h + 1 : ℕ) : ℝ) + 1 / 2) = D f ^ ((h : ℝ) + 1 / 2) * D f := by
    rw [← Real.rpow_add_one hD.ne']; congr 1; push_cast; ring
  have e2 : D f ^ (((h + 1 : ℕ) : ℝ) + 1 / 2) * S f ^ (if 0 < i then i + 1 else 0)
      * p f ^ (if 0 < k then k + 1 else 0) =
      D f ^ ((h : ℝ) + 1 / 2) * S f ^ i * p f ^ k * (D f * T) := by
    rw [e1]; simp only [T]
    rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos k with rfl | hk <;>
      simp [*] <;> ring
  rw [e2]
  generalize D f ^ ((h : ℝ) + 1 / 2) = r at *
  clear_value T
  field_simp
  ring

/-- "Use `C(j,a)/C(n,a)` for `f^a` in row `j`." -/
theorem power_rows {n a : ℕ} (ha : a ≤ n) (f : ℝ) :
    f ^ a = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * f ^ j * (1 - f) ^ (n - j)
      * ((j.choose a : ℝ) / n.choose a) := by
  have hc : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have h1 : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * f ^ j * (1 - f) ^ (n - j)
      * ((j.choose a : ℝ) / n.choose a) =
      ∑ j ∈ Finset.Ico a (n + 1), (n.choose j : ℝ) * f ^ j * (1 - f) ^ (n - j)
      * ((j.choose a : ℝ) / n.choose a) := by
    symm
    refine Finset.sum_subset (fun j hj => by simp at hj ⊢; omega) fun j hj hj' => ?_
    have : j < a := by simp at hj hj'; omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  rw [h1, Finset.sum_Ico_eq_sum_range, show n + 1 - a = (n - a) + 1 by omega]
  have h2 : ∀ i ∈ range (n - a + 1), (n.choose (a + i) : ℝ) * f ^ (a + i)
      * (1 - f) ^ (n - (a + i)) * (((a + i).choose a : ℝ) / n.choose a) =
      f ^ a * (f ^ i * (1 - f) ^ (n - a - i) * (n - a).choose i) := by
    intro i hi
    have hi : i ≤ n - a := by simp at hi; omega
    have e : (n.choose (a + i) : ℝ) * (a + i).choose a = n.choose a * (n - a).choose i := by
      have := Nat.choose_mul (n := n) (k := a + i) (s := a) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    rw [show n - (a + i) = n - a - i by omega, pow_add]
    rw [← mul_div_assoc, div_eq_iff hc]
    linear_combination (f ^ a * f ^ i * (1 - f) ^ (n - a - i)) * e
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← add_pow]
  simp

/-- "For `(HZ)⁗` at `O` the same rule after multiplying by `D^{9/2}` gives five coefficients in degree
four, all at least `.041`." -/
theorem HZ_fourth {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (fun f => H f * Z 0 0 f) (Icc 0 1) f * D 0 0 f ^ (9 / 2 : ℝ) =
      ∑ j ∈ range 5, (Nat.choose 4 j : ℝ) * f ^ j * (1 - f) ^ (4 - j) * bcoef 4 h4 j ∧
    ∀ j < 5, 0.041 ≤ (bcoef 4 h4 j : ℝ) := by
  constructor
  · have e : EqOn (fun f => H f * Z 0 0 f) (R nO 0 0 0 HL) (Icc 0 1) := fun x hx => by
      have hD := (dots_of (Or.inl rfl) hx).2.1
      have n := (node 0 x).1
      change ev nO.DL x = D 0 0 x at n
      simp only [R, n]
      rw [Z_eq hD]
      unfold H HL; rw [c_eq]; simp; ring
    rw [D4_iter' (R_D4 pos_O 0 0 HL) e hf]
    have hD := (dots_of (Or.inl rfl) hf).2.1
    have hr := Real.sqrt_pos.2 hD
    have n := (node 0 f).1
    change ev nO.DL f = D 0 0 f at n
    have h := ev_bern h4_ok.1 f
    unfold bas at h
    rw [← h, show (9 / 2 : ℝ) = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num, rp 4 hD]
    simp only [R, n, ex, ite_true, pow_zero, mul_one, h4]
    field_simp
  · intro j hj
    have : ((41 / 1000 : ℚ) : ℝ) ≤ bcoef 4 h4 j := by exact_mod_cast h4_ok.2 j hj
    norm_num at this ⊢; linarith

/-! ### "Combining the estimates" -/

/-- a lift, linear homogeneous in `v, d` -/
def u (l m : Fin 3 → ℝ) (i : Fin 3) (v d : ℝ) : ℝ := l i * v + m i * d
/-- the angular sum `∑ (w_i + s_i u_i)(α_i - A_*)` -/
noncomputable def angSum (w s l m : Fin 3 → ℝ) (v d f : ℝ) : ℝ :=
  ∑ i, (w i + s i * u l m i v d) * (alpha i v d f - Astar)
/-- the hypotheses of the lemma: nonnegative data, lifts in `[0,.26]` at `A, B`, and (20.1) -/
structure Hyp (w s l m : Fin 3 → ℝ) (A₁ : ℝ) : Prop where
  w0 : ∀ i, 0 ≤ w i
  s0 : ∀ i, 0 ≤ s i
  A0 : 0 ≤ A₁
  uA : ∀ i, u l m i 0.13 0.13 ∈ Icc (0 : ℝ) 0.26
  uB : ∀ i, u l m i 0.26 0 ∈ Icc (0 : ℝ) 0.26
  c1 : w 0 + 0.26 * s 0 ≤ 0.8 * (w 1 + w 2)
  c3 : w 2 + 0.26 * s 2 ≤ 0.95 * w 0 + w 1 + A₁ / 2

/-- the lift at an entry: `u_i` at `O, A, B`, and `u_{i,OP} = u_i(P)/2` -/
noncomputable def uI (l m : Fin 3 → ℝ) (I : Fin 5) (i : Fin 3) : ℝ :=
  ![0, u l m i 0.13 0.13, u l m i 0.26 0, u l m i 0.13 0.13 / 2, u l m i 0.26 0 / 2] I
theorem u_ray (l m : Fin 3 → ℝ) (i : Fin 3) (v₀ d₀ : ℝ) :
    HasDerivAt (fun x => u l m i (x * v₀) (x * d₀)) (u l m i v₀ d₀) 0 := by
  have a := (hasDerivAt_id (0 : ℝ)).mul_const v₀
  have b := (hasDerivAt_id (0 : ℝ)).mul_const d₀
  exact ((a.const_mul (l i)).add (b.const_mul (m i))).congr_deriv (by unfold u; ring)
theorem lift_entry (l m : Fin 3 → ℝ) (I : Fin 5) (i : Fin 3) (f : ℝ) :
    entry (fun v d _ => u l m i v d) I f = uI l m I i := by
  fin_cases I <;> simp only [entry, uI, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · unfold u; ring
  · rw [(u_ray l m i _ _).deriv]; unfold u; ring
  · rw [(u_ray l m i _ _).deriv]; unfold u; ring

/-- the entry whose angles the lift terms use: "the lift terms use the derivatives at `O`" -/
def bs (I : Fin 5) : Fin 5 := ![0, 1, 2, 0, 0] I

theorem alpha_ray {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (v₀ d₀ : ℝ) (i : Fin 3) :
    ∃ a, HasDerivAt (fun x => alpha i (x * v₀) (x * d₀) f) a 0 := by
  obtain ⟨a, b, e⟩ := ray_deriv hf v₀ d₀
  have b' := b.neg; have e' := e.neg
  simp only [neg_neg, Pi.neg_def] at b' e'
  fin_cases i
  exacts [⟨_, a⟩, ⟨_, b'⟩, ⟨_, e'⟩]

/-- half the derivative of the angular sum along a ray at `O`; the lift part is
`s_i (u_i(P)/2) (α_i(O) - A_*)`, "since the lifts vanish there" -/
theorem angSum_ray (w s l m : Fin 3 → ℝ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (v₀ d₀ : ℝ) :
    HasDerivAt (fun x => angSum w s l m (x * v₀) (x * d₀) f)
      (∑ i, (w i * deriv (fun x => alpha i (x * v₀) (x * d₀) f) 0
        + s i * u l m i v₀ d₀ * (alpha i 0 0 f - Astar))) 0 := by
  unfold angSum
  refine HasDerivAt.fun_sum fun i _ => ?_
  obtain ⟨a, ha⟩ := alpha_ray hf v₀ d₀ i
  rw [ha.deriv]
  refine ((((u_ray l m i v₀ d₀).const_mul (s i)).const_add (w i)).mul
    (ha.sub_const Astar)).congr_deriv ?_
  have : u l m i (0 * v₀) (0 * d₀) = 0 := by unfold u; ring
  rw [this]; simp only [zero_mul]; ring

/-- the entries of the angular sum -/
theorem entry_angSum (w s l m : Fin 3 → ℝ) (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    entry (angSum w s l m) I f =
      ∑ i, w i * (entry (alpha i) I f - Astar)
        + ∑ i, s i * uI l m I i * (entry (alpha i) (bs I) f - Astar) := by
  rw [← Finset.sum_add_distrib]
  have u0 : ∀ i, u l m i 0 0 = 0 := fun i => by unfold u; ring
  fin_cases I <;> simp only [entry, uI, bs, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · unfold angSum; exact Finset.sum_congr rfl fun i _ => by rw [u0]; ring
  · unfold angSum; exact Finset.sum_congr rfl fun i _ => by ring
  · unfold angSum; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [(angSum_ray w s l m hf _ _).deriv, Finset.mul_sum]
    unfold angSum; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [u0]; ring
  · rw [(angSum_ray w s l m hf _ _).deriv, Finset.mul_sum]
    unfold angSum; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [u0]; ring

/-- the fourth derivative of the angular sum, in terms of those of the angles -/
noncomputable def GA (w s l m : Fin 3 → ℝ) (I : Fin 5) (f : ℝ) : ℝ :=
  ∑ i, w i * GG I i f + ∑ i, s i * uI l m I i * GG (bs I) i f
theorem angSum_D4 (w s l m : Fin 3 → ℝ) (I : Fin 5) :
    ∃ F, D4 F (GA w s l m I) ∧ EqOn (entry (angSum w s l m) I) F (Icc 0 1) := by
  refine ⟨_, (D4.sum (ent_D4 I) w).add (D4.sum (ent_D4 (bs I)) fun i => s i * uI l m I i),
    fun f hf => ?_⟩
  rw [entry_angSum w s l m I hf]
  simp only [entry_ent _ _ hf, add_sub_cancel_right]
theorem angSum_iter (w s l m : Fin 3 → ℝ) (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f =
      ∑ i, w i * iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f
        + ∑ i, s i * uI l m I i * iteratedDerivWithin 4 (entry (alpha i) (bs I)) (Icc 0 1) f := by
  obtain ⟨F, h, e⟩ := angSum_D4 w s l m I
  rw [D4_iter' h e hf]
  simp only [ang_iter _ _ hf]; rfl

/-- "At ordinary entries use `W_i = w_i + s_i u_i`. At mixed entries take `W₁ = w₁ + s₁ u_{1,OP}` and
`W₂ = w₂, W₃ = w₃`." -/
noncomputable def W (w s l m : Fin 3 → ℝ) (I : Fin 5) (i : Fin 3) : ℝ :=
  if I = 3 ∨ I = 4 then ![w 0 + s 0 * uI l m I 0, w 1, w 2] i else w i + s i * uI l m I i

theorem uI_mem {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) (I : Fin 5) (i : Fin 3) :
    0 ≤ uI l m I i ∧ uI l m I i ≤ 0.26 := by
  have a := h.uA i; have b := h.uB i
  have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
  fin_cases I <;> simp only [uI, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith

/-- "By (20.1) `W₁ ≤ .8(W₂+W₃)`" and "`W₃ ≤ .95W₁+W₂+A₁/2`", at every entry -/
theorem W_cond {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) (I : Fin 5) :
    (∀ i, 0 ≤ W w s l m I i) ∧ W w s l m I 0 ≤ 0.8 * (W w s l m I 1 + W w s l m I 2) ∧
      W w s l m I 2 ≤ 0.95 * W w s l m I 0 + W w s l m I 1 + A₁ / 2 := by
  have q : ∀ i, 0 ≤ s i * uI l m I i ∧ s i * uI l m I i ≤ 0.26 * s i := fun i => by
    obtain ⟨a, b⟩ := uI_mem h I i
    have := h.s0 i
    exact ⟨by positivity, by nlinarith⟩
  have h1 := h.c1; have h3 := h.c3
  have s2 := h.s0 2
  unfold W
  split_ifs with hI
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      exacts [add_nonneg (h.w0 0) (q 0).1, h.w0 1, h.w0 2]
    · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [q 0]
    · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [q 0]
  · exact ⟨fun i => add_nonneg (h.w0 i) (q i).1, by linarith [q 0, q 1, q 2],
      by linarith [q 0, q 1, q 2]⟩

/-- "The last two angle derivatives of order four at `O` are nonpositive by its row above" -/
theorem O_last {i : Fin 3} (hi : i ≠ 0) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (alpha i) 0) (Icc 0 1) f ≤ 0 := by
  rw [ang_iter 0 i hf]; exact O_nonpos hi hf
/-- "`α₁⁗` at `O` is at most `α₁⁗` at `OP` by the sign of `(HZ)⁗`" -/
theorem O_first {I : Fin 5} (hI : I = 3 ∨ I = 4) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (alpha 0) 0) (Icc 0 1) f ≤
      iteratedDerivWithin 4 (entry (alpha 0) I) (Icc 0 1) f := by
  rw [ang_iter 0 0 hf, ang_iter I 0 hf]
  rcases hI with rfl | rfl
  · exact O_le_mix (β := 65 / 1000) (by norm_num) _ _ _ _ hf
  · exact O_le_mix (β := 13 / 100) (by norm_num) _ _ _ _ hf

/-- the `W_i` give the fourth derivative at the ordinary entries, and "an upper bound on the fourth
derivative" at the mixed ones -/
theorem W_upper {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) (I : Fin 5) {f : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f ≤
      ∑ i, W w s l m I i * iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f ∧
    (¬ (I = 3 ∨ I = 4) → iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f =
      ∑ i, W w s l m I i * iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f) := by
  have ord : ¬ (I = 3 ∨ I = 4) → iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f =
      ∑ i, W w s l m I i * iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f := by
    intro hI
    have hb : bs I = I := by
      revert hI; fin_cases I <;> simp [bs]
    rw [angSum_iter _ _ _ _ _ hf, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold W; rw [ite_eq_right hI]; ring
  refine ⟨?_, ord⟩
  by_cases hI : I = 3 ∨ I = 4
  · have hb : bs I = 0 := by rcases hI with rfl | rfl <;> rfl
    have q : ∀ i, 0 ≤ s i * uI l m I i := fun i => mul_nonneg (h.s0 i) (uI_mem h I i).1
    rw [angSum_iter _ _ _ _ _ hf, hb]
    simp only [W, ite_eq_left hI, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have a0 := mul_le_mul_of_nonneg_left (O_first hI hf) (q 0)
    have a1 := mul_nonpos_of_nonneg_of_nonpos (q 1) (O_last (i := 1) (by decide) hf)
    have a2 := mul_nonpos_of_nonneg_of_nonpos (q 2) (O_last (i := 2) (by decide) hf)
    linarith
  · exact (ord hI).le

theorem good_T (I : Fin 5) : (T I).good (j₀ I) := by
  fin_cases I
  exacts [good_O, good_A, good_B, good_OA, good_OB]
/-- "every row of the table has nonnegative scalar product with `W`" -/
theorem row_nonneg {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) (I : Fin 5) {j : ℕ}
    (hj : j < (T I).n + 1) (hj₀ : j₀ I ≤ j) :
    0 ≤ ∑ i, W w s l m I i * row I i j := by
  obtain ⟨a, b, _⟩ := W_cond h I
  rw [Fin.sum_univ_three]
  exact row_good (good_T I) hj hj₀ a b
/-- "For an omitted row the product is at least `Z_j A₁/2` by `W₃ ≤ .95W₁+W₂+A₁/2`." -/
theorem row_omitted {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) {I : Fin 5} (hI : Two I)
    {j : ℕ} (hj : j < 2) : row I 2 j * A₁ / 2 ≤ ∑ i, W w s l m I i * row I i j := by
  obtain ⟨a, _, b⟩ := W_cond h I
  obtain ⟨o1, o2, o3, _⟩ := omitted_rows hI hj
  have hB := Bst_pos I (f := 0) (by simp)
  have o3 : (row I 2 j : ℝ) ≤ 0 := by
    have := mul_nonneg o3 hB.le
    rw [div_mul_cancel₀ _ hB.ne'] at this; linarith
  rw [Fin.sum_univ_three]
  have b1 := mul_nonneg (a 0) o1
  have b2 := mul_nonneg (a 1) o2
  have b3 := mul_le_mul_of_nonpos_right b o3
  linarith

/-! The comparison of `B_*(f)` with `B_*(0)`. -/

/-- "`D/D(0) ≥ 1 - .4f` by concavity and the endpoint": concavity of `D` in `f` -/
theorem D_concave (v d : ℝ) : ConcaveOn ℝ univ (D v d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : D v d (a • x + b • y) - (a • D v d x + b • D v d y) =
      a * b * ell v ^ 2 * (x - y) ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    simp only [D, t, smul_eq_mul]; ring
  have : 0 ≤ a * b * ell v ^ 2 * (x - y) ^ 2 := by positivity
  linarith
theorem D_ratio {I : Fin 5} (hI : Two I) :
    1 - 0.4 * 1 ≤ D (vI I) (dI I) 1 / D (vI I) (dI I) 0 ∧
    ∀ f ∈ Icc (0 : ℝ) 1, 1 - 0.4 * f ≤ D (vI I) (dI I) f / D (vI I) (dI I) 0 := by
  have h0 : 0 < D (vI I) (dI I) 0 := by
    have := (node_pos I 0 (by simp)).1
    rwa [(node I 0).1] at this
  have h1 : 1 - 0.4 * 1 ≤ D (vI I) (dI I) 1 / D (vI I) (dI I) 0 := by
    rw [le_div_iff₀ h0]
    rcases hI with rfl | rfl <;>
      simp only [vI, dI, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, D, t, ell, g,
        X, Y, K] <;> norm_num
  refine ⟨h1, fun f hf => ?_⟩
  rw [le_div_iff₀ h0] at h1 ⊢
  have h := (D_concave (vI I) (dI I)).2 (mem_univ 0) (mem_univ 1)
    (sub_nonneg.2 hf.2) hf.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have := mul_le_mul_of_nonneg_left h1 hf.1
  linarith
/-- "`S/S(0) ≥ 1 - .43f`" -/
theorem S_ratio {I : Fin 5} (hI : Two I) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    1 - 0.43 * f ≤ S (vI I) f / S (vI I) 0 := by
  have h0 : 0 < S (vI I) 0 := by
    have := (node_pos I 0 (by simp)).2.1
    rwa [(node I 0).2.1] at this
  rw [le_div_iff₀ h0]
  rcases hI with rfl | rfl <;>
    simp only [vI, Matrix.cons_val, Matrix.cons_val_one, S, t, ell, g, K] <;> linarith [hf.1]
/-- "and `p` increases" -/
theorem p_mono (I : Fin 5) : StrictMono (p (vI I)) := by
  intro x y h
  have : 0 < g (vI I) := by
    fin_cases I <;> simp only [vI, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g] <;> norm_num
  rw [p_eq, p_eq]; nlinarith
/-- "by `1 - qf ≥ (1-f)^q` for `0 ≤ q ≤ 1`" -/
theorem bern {q f : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hf : f ∈ Icc (0 : ℝ) 1) :
    (1 - f) ^ q ≤ 1 - q * f := bernoulli h0 h1 hf.2
/-- "Hence `B_*(f)/B_*(0) ≥ (1-f)⁴`", with the value `f = 1` included ("continuity at `1`") -/
theorem B_ratio {I : Fin 5} (hI : Two I) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    (1 - f) ^ 4 ≤ Bst I f / Bst I 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h0 := Bst_pos I z
  have hD : ∀ f ∈ Icc (0 : ℝ) 1, ev (Nn I).DL 0 * (1 - 0.4 * f) ≤ ev (Nn I).DL f := fun f hf => by
    have := (D_ratio hI).2 f hf
    have p0 := (node_pos I 0 z).1
    rw [(node I 0).1] at p0 ⊢; rw [(node I f).1]
    rw [le_div_iff₀ p0] at this; linarith
  have hS : ∀ f ∈ Icc (0 : ℝ) 1, ev (Nn I).SL 0 * (1 - 0.43 * f) ≤ ev (Nn I).SL f := fun f hf => by
    have := S_ratio hI hf
    have p0 := (node_pos I 0 z).2.1
    rw [(node I 0).2.1] at p0 ⊢; rw [(node I f).2.1]
    rw [le_div_iff₀ p0] at this; linarith
  rw [le_div_iff₀ h0, Bst_eq I z, Bst_eq I hf]
  refine Bs_ge (node_pos I) ?_ hD hS ?_ hf
  · rcases hI with rfl | rfl
    · change (0 : ℚ) ≤ nA.l; norm_num [nA]
    · change (0 : ℚ) ≤ nO.l; norm_num [nO]
  · rcases hI with rfl | rfl
    · change (0.4 : ℝ) * ((3 : ℕ) : ℝ) + 0.2 + 0.43 * ((4 : ℕ) : ℝ) ≤ 4; norm_num
    · change (0.4 : ℝ) * ((4 : ℕ) : ℝ) + 0.2 + 0.43 * ((5 : ℕ) : ℝ) ≤ 4; norm_num
/-- "Use `10 ≤ n ≤ 11`" -/
theorem n_range {I : Fin 5} (hI : Two I) : 10 ≤ (T I).n ∧ (T I).n ≤ 11 := by
  rcases hI with rfl | rfl <;> decide
/-- "and `(1-f)⁵(1+5f) ≤ 1`" -/
theorem five_le {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) : (1 - f) ^ 5 * (1 + 5 * f) ≤ 1 := five hf.1 hf.2

/-- "At `A, OA` the possible positive fourth derivative of the angular sum is thus at most
`A₁B_*(0)/(4B_*(f)) (1-f)^{n-1}(1-f+.542nf) ≤ A₁/4`." -/
theorem loss_display {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) {I : Fin 5}
    (hI : Two I) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f ≤
      A₁ * Bst I 0 / (4 * Bst I f) * ((1 - f) ^ ((T I).n - 1) * (1 - f + 0.542 * (T I).n * f)) ∧
    A₁ * Bst I 0 / (4 * Bst I f) * ((1 - f) ^ ((T I).n - 1) * (1 - f + 0.542 * (T I).n * f)) ≤
      A₁ / 4 := by
  have hB := Bst_pos I hf
  have hB0 := Bst_pos I (f := 0) (by simp)
  obtain ⟨c0, c1, c3⟩ := W_cond h I
  obtain ⟨B2, hB2, ho⟩ := omitted_T hI
  obtain ⟨n1, n2⟩ := n_range hI
  have hn : (T I).n = 10 ∨ (T I).n = 11 := by omega
  have hg : (T I).good 2 := by
    have := good_T I
    rcases hI with rfl | rfl <;> exact this
  have eq : (1 - f) ^ ((T I).n - 1) * (1 - f + 0.542 * (T I).n * f) =
      2 * (0.5 * bas (T I).n 0 f + 0.271 * bas (T I).n 1 f) := by
    obtain ⟨n, hn⟩ : ∃ n, (T I).n = n + 1 := ⟨(T I).n - 1, by omega⟩
    rw [hn]; simp [bas]; ring
  have A0 := h.A0
  rw [eq]
  constructor
  · refine (W_upper h I hf).1.trans ?_
    have k := sum_ge_of_omitted (ok_T I) hg ho (by omega) hB0.le hB2 A0 c0 c1 c3 hf
    have e : ∑ i, W w s l m I i * iteratedDerivWithin 4 (entry (alpha i) I) (Icc 0 1) f =
        -(∑ i, W w s l m I i * ev ((T I).P i) f) / Bst I f := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ang_iter I i hf, Bst_eq I hf]; unfold GG; ring
    rw [e, div_le_iff₀ hB]
    have : A₁ * Bst I 0 / (4 * Bst I f) * (2 * (0.5 * bas (T I).n 0 f + 0.271 * bas (T I).n 1 f))
        * Bst I f = A₁ / 2 * Bst I 0 * (0.5 * bas (T I).n 0 f + 0.271 * bas (T I).n 1 f) := by
      field_simp; ring
    rw [this]; linarith
  · have r := rows_le hn hf
    have b := B_ratio hI hf
    rw [le_div_iff₀ hB0] at b
    have : 0.5 * bas (T I).n 0 f + 0.271 * bas (T I).n 1 f ≤ Bst I f / Bst I 0 / 2 := by
      refine r.trans ?_
      have := B_ratio hI hf
      linarith
    calc _ ≤ A₁ * Bst I 0 / (4 * Bst I f) * (2 * (Bst I f / Bst I 0 / 2)) := by gcongr
      _ = A₁ / 4 := by field_simp

/-- at the other three entries the angles alone have nonpositive fourth derivative -/
theorem ang_nonpos {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (h : Hyp w s l m A₁) {I : Fin 5}
    (hI : ¬ Two I) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) f ≤ 0 := by
  obtain ⟨c0, c1, _⟩ := W_cond h I
  have hg : (T I).good 0 := by
    have := good_T I
    revert this hI; fin_cases I <;> simp [Two, j₀]
  refine (W_upper h I hf).1.trans ?_
  simp only [ang_iter _ _ hf]
  exact gain (node_pos I) (ok_T I) hg c0 c1 hf

/-- "At two of them the angles alone can have a positive fourth derivative": at `A` and `OA`, with
admissible weights, at `f = 0`. -/
theorem angles_can_be_positive {I : Fin 5} (hI : Two I) :
    ∃ (w s l m : Fin 3 → ℝ) (A₁ : ℝ), Hyp w s l m A₁ ∧
      0 < iteratedDerivWithin 4 (entry (angSum w s l m) I) (Icc 0 1) 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨![0, 0, 1], 0, 0, 0, 2, ⟨?_, by simp, by norm_num, by simp [u]; norm_num,
    by simp [u]; norm_num, by simp; norm_num, by simp⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  rw [angSum_iter _ _ _ _ _ z]
  simp only [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, zero_mul, one_mul, add_zero, zero_add]
  obtain ⟨hB, e⟩ := angles_fourth I 2 z
  have hneg : row I 2 0 < 0 := by rcases hI with rfl | rfl <;> decide +kernel
  rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ => by simp)] at e
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, sub_zero, one_pow, mul_one, one_mul,
    zero_add] at e
  have : (row I 2 0 : ℝ) < 0 := by exact_mod_cast hneg
  rw [← e] at this
  by_contra hc
  have := mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hB.le
  linarith

/-- the sum in (20.2) -/
noncomputable def total (w s l m : Fin 3 → ℝ) (A₁ v d f : ℝ) : ℝ :=
  ∑ i, (w i + s i * u l m i v d) * (alpha i v d f - Astar) + A₁ * Uh v d f
theorem entry_total (w s l m : Fin 3 → ℝ) (A₁ : ℝ) (I : Fin 5) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    entry (total w s l m A₁) I f = entry (angSum w s l m) I f + A₁ * entry Uh I f := by
  have d : ∀ v₀ d₀, deriv (fun x => total w s l m A₁ (x * v₀) (x * d₀) f) 0 =
      deriv (fun x => angSum w s l m (x * v₀) (x * d₀) f) 0
        + A₁ * deriv (fun x => Uh (x * v₀) (x * d₀) f) 0 := fun v₀ d₀ => by
    have a := angSum_ray w s l m hf v₀ d₀
    have b := Uh_ray hf.1 v₀ d₀
    rw [a.deriv, b.deriv]; exact (a.add (b.const_mul A₁)).deriv
  fin_cases I <;> simp only [entry, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rfl
  · rfl
  · rfl
  · rw [d]; unfold total angSum; ring
  · rw [d]; unfold total angSum; ring

/-- **The lemma of Section 20, (20.2)**, for arbitrary lifts linear homogeneous in `v, d` with values
in `[0,.26]` at `A, B`: at all five entries the fourth derivative in `f` of
`∑ (w_i + s_i u_i)(α_i - A_*) + A₁ Û` is nonpositive on `[0,1]`. The function is four times
differentiable there, so the fourth derivative is a true one. -/
theorem fourth_nonpos {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hA : 0 ≤ A₁) (hu : ∀ i, u l m i 0.13 0.13 ∈ Icc (0 : ℝ) 0.26 ∧ u l m i 0.26 0 ∈ Icc (0 : ℝ) 0.26)
    (h1 : w 0 + 0.26 * s 0 ≤ 0.8 * (w 1 + w 2)) (h3 : w 2 + 0.26 * s 2 ≤ 0.95 * w 0 + w 1 + A₁ / 2)
    (I : Fin 5) :
    (∃ F, Fourth F ∧ EqOn (entry (total w s l m A₁) I) F (Icc 0 1)) ∧
    ∀ f ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 4 (entry (total w s l m A₁) I) (Icc 0 1) f ≤ 0 := by
  have h : Hyp w s l m A₁ := ⟨hw, hs, hA, fun i => (hu i).1, fun i => (hu i).2, h1, h3⟩
  obtain ⟨F, dF, eF⟩ := angSum_D4 w s l m I
  obtain ⟨F', G', dU, eU, n0, n1⟩ := Uh_D4 I
  have dT := dF.add (dU.smul A₁)
  have eT : EqOn (entry (total w s l m A₁) I) (fun f => F f + A₁ * F' f) (Icc 0 1) := fun f hf => by
    rw [entry_total w s l m A₁ I hf, eF hf, eU hf]
  have neg : ∀ f ∈ Icc (0 : ℝ) 1, GA w s l m I f + A₁ * G' f ≤ 0 := fun f hf => by
    rw [← D4_iter' dF eF hf]
    by_cases hI : Two I
    · have a := (loss_display h hI hf).1.trans (loss_display h hI hf).2
      have b := mul_le_mul_of_nonneg_left (n1 hI f hf).le hA
      linarith
    · have a := ang_nonpos h hI hf
      have b := mul_nonpos_of_nonneg_of_nonpos hA (n0 f hf)
      linarith
  exact ⟨⟨_, dT.fourth neg, eT⟩, fun f hf => by rw [D4_iter' dT eT hf]; exact neg f hf⟩

end KeplerHand.Ch20Printed
