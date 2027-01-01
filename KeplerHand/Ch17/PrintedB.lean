module

public import KeplerHand.Ch17
public import KeplerHand.Ch9A.Draw

/-! Section 17 of the paper, opening, 17.1 and 17.2: the printed statements that the other files of
this folder contain only inside proofs, or in another form. Nothing depends on this file.
Here `K = 11/27`, `c = 1 - K = 16/27`, `λ = l = .6 f`. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KeplerHand.Ch17PrintedB
open Real Set Long Ch17

variable {l v : ℝ}

/-! ### 17.1 The interpolation bound -/

/-- "`v = X+Y-1`, `t = K-λ(1-v)`, `p = 1-t`" with `X = .5+.13(a+b)`, `Y = .5+.13b`, `λ = .6f`;
`p = c + λ(1-v)`. -/
theorem dots_eq (a b f : ℝ) :
    lX a b = 0.5 + 0.13 * (a + b) ∧ lY b = 0.5 + 0.13 * b ∧
    lt a b f = 11 / 27 - 0.6 * f * (1 - (lX a b + lY b - 1)) ∧
    1 - lt a b f = (1 - 11 / 27) + 0.6 * f * (1 - (lX a b + lY b - 1)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [lt, lX, lY] <;> ring

/-- `αᵢ(a,b)`, opposite `t, X, Y` -/
noncomputable def al (i : Fin 3) (a b f : ℝ) : ℝ :=
  ![ang (lt a b f) (lX a b) (lY b), ang (lX a b) (lY b) (lt a b f),
    ang (lY b) (lt a b f) (lX a b)] i
/-- "`(uᵢ)/.26` equal to `(0,b,a+b), (a+b,0,0), (b,0,a)`, respectively" -/
def u (n i : Fin 3) (a b : ℝ) : ℝ := 0.26 * (![![0, b, a + b], ![a + b, 0, 0], ![b, 0, a]] : _) n i
/-- "`F = ∑ᵢ (wᵢ + sᵢ uᵢ) αᵢ`" -/
noncomputable def Fal (w s : Fin 3 → ℝ) (n : Fin 3) (f a b : ℝ) : ℝ :=
  ∑ i, (w i + s i * u n i a b) * al i a b f

/-- "`F_{OA} = F_O + ½ ∂ₓF(xA)|₀`" and the same for `B` -/
noncomputable def FOA (F : ℝ → ℝ → ℝ) : ℝ := F 0 0 + 1 / 2 * deriv (fun x => F x 0) 0
noncomputable def FOB (F : ℝ → ℝ → ℝ) : ℝ := F 0 0 + 1 / 2 * deriv (fun x => F 0 x) 0
/-- the entries `F_{IJ}` of two draws, `0,1,2 = O,A,B`: "diagonal entries `F_O,F_A,F_B`, the two
entries just defined, and `F_{AB} = (F_A+F_B-M)/2`" -/
noncomputable def FIJ (F : ℝ → ℝ → ℝ) (M : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![F 0 0, FOA F, FOB F], ![FOA F, F 1 0, (F 1 0 + F 0 1 - M) / 2],
    ![FOB F, (F 1 0 + F 0 1 - M) / 2, F 0 1]]
/-- `𝔼 F_{IJ}` for two independent draws with probabilities `o, a, b` -/
noncomputable def EIJ (F : ℝ → ℝ → ℝ) (M a b : ℝ) : ℝ :=
  ∑ i, ∑ j, ![1 - a - b, a, b] i * ![1 - a - b, a, b] j * FIJ F M i j

theorem EIJ_eq (F : ℝ → ℝ → ℝ) (M a b : ℝ) : EIJ F M a b =
    (1 - a - b) ^ 2 * F 0 0 + a ^ 2 * F 1 0 + b ^ 2 * F 0 1 + 2 * (1 - a - b) * a * FOA F +
    2 * (1 - a - b) * b * FOB F + a * b * (F 1 0 + F 0 1 - M) := by
  simp only [EIJ, FIJ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  ring

/-- "Subtracting affine terms preserves the claim": two draws reproduce an affine function exactly,
so both sides of the claim change by the same amount. -/
theorem EIJ_affine {F : ℝ → ℝ → ℝ} (hA : DifferentiableAt ℝ (fun x => F x 0) 0)
    (hB : DifferentiableAt ℝ (fun x => F 0 x) 0) (M g0 ga gb a b : ℝ) :
    EIJ (fun a b => F a b + (g0 + ga * a + gb * b)) M a b
      = EIJ F M a b + (g0 + ga * a + gb * b) := by
  have dA : deriv (fun x => F x 0 + (g0 + ga * x + gb * 0)) 0 = deriv (fun x => F x 0) 0 + ga := by
    have h : HasDerivAt (fun x : ℝ => g0 + ga * x + gb * 0) ga 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul ga).const_add g0).add_const (gb * 0)).congr_deriv (by simp)
    exact (hA.hasDerivAt.add h).deriv
  have dB : deriv (fun x => F 0 x + (g0 + ga * 0 + gb * x)) 0 = deriv (fun x => F 0 x) 0 + gb := by
    have h : HasDerivAt (fun x : ℝ => g0 + ga * 0 + gb * x) gb 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul gb).const_add (g0 + ga * 0)).congr_deriv (by simp)
    exact (hB.hasDerivAt.add h).deriv
  rw [EIJ_eq, EIJ_eq]
  simp only [FOA, FOB, dA, dB]
  ring

theorem l_mem {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) : 0 ≤ 3 / 5 * f ∧ 3 / 5 * f ≤ 3 / 5 :=
  ⟨by linarith, by linarith⟩
theorem n0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp

/-- ray `A`: the `x` derivative at `0` of each angle is twice the increment of the mixed entry -/
theorem dev_dA (i : Fin 3) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    HasDerivAt (fun x => dev i x 0 f) (2 * (ent 3 i f - ent 0 i f)) 0 := by
  obtain ⟨h0, h1⟩ := l_mem hf hf'
  obtain ⟨m1, m2, m3⟩ := mixA_facts hf hf'
  obtain rfl | rfl | rfl := n3 i
  · have e : (fun x => dev 0 x 0 f) = _ := funext fun x => (dev_a f x).1
    rw [e, ent30, ent00, m1]
    exact (lineD1 h0 h1 n0 Astar).1.congr_deriv (by unfold dA1; ring)
  · have e : (fun x => dev 1 x 0 f) = _ := funext fun x => (dev_a f x).2.1
    rw [e, ent31, ent01, m2]
    exact (lineD2 h0 h1 n0 Astar).1.congr_deriv (by unfold dA2; ring)
  · have e : (fun x => dev 2 x 0 f) = _ := funext fun x => (dev_a f x).2.2
    rw [e, ent32, ent02, m3]
    exact (lineD3 h0 h1 n0 Astar).1.congr_deriv (by unfold dA3; ring)

/-- "`α̇₁ = .26 Z P`": the `x` derivative on ray `B`, `v = .26 x` -/
theorem al1_dx {x : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hx : |13 / 50 * x| < 3 / 10) :
    HasDerivAt (fun x => ang (tb l (13 / 50 * x)) (xb (13 / 50 * x)) (xb (13 / 50 * x)))
      (13 / 50 * (Zb l (13 / 50 * x) * Pf l (13 / 50 * x))) x :=
  (HasDerivAt.comp x (b1_dv h0 h1 hx) ((hasDerivAt_id x).const_mul (13 / 50))).congr_deriv (by ring)
theorem al2_dx {x : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hx : |13 / 50 * x| < 3 / 10) :
    HasDerivAt (fun x => ang (xb (13 / 50 * x)) (xb (13 / 50 * x)) (tb l (13 / 50 * x)))
      (13 / 50 * -(Zb l (13 / 50 * x) * (Pf l (13 / 50 * x) / 2 + Lf l (13 / 50 * x)))) x :=
  (HasDerivAt.comp x (b2_dv h0 h1 hx) ((hasDerivAt_id x).const_mul (13 / 50))).congr_deriv (by ring)

/-- ray `B`: the `x` derivative at `0` of each angle is twice the increment of the mixed entry -/
theorem dev_dB (i : Fin 3) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    HasDerivAt (fun x => dev i 0 x f) (2 * (ent 4 i f - ent 0 i f)) 0 := by
  obtain ⟨h0, h1⟩ := l_mem hf hf'
  obtain ⟨m1, m2⟩ := mixB_facts hf hf'
  have z : |13 / 50 * (0 : ℝ)| < 3 / 10 := by simp
  obtain rfl | rfl | rfl := n3 i
  · have e : (fun x => dev 0 0 x f) = fun x => ang (tb (3 / 5 * f) (13 / 50 * x)) (xb (13 / 50 * x))
        (xb (13 / 50 * x)) - Astar := funext fun x => by rw [(dev_b f x).1, bt_tb, pX_xb]
    rw [e, ent40, ent00, m1]
    exact ((al1_dx h0 h1 z).sub_const Astar).congr_deriv (by rw [mul_zero]; ring)
  · have e : (fun x => dev 1 0 x f) = fun x => ang (xb (13 / 50 * x)) (xb (13 / 50 * x))
        (tb (3 / 5 * f) (13 / 50 * x)) - Astar := funext fun x => by rw [(dev_b f x).2.1, bt_tb, pX_xb]
    rw [e, ent41, ent01, m2]
    exact ((al2_dx h0 h1 z).sub_const Astar).congr_deriv (by rw [mul_zero]; ring)
  · have e : (fun x => dev 2 0 x f) = fun x => ang (xb (13 / 50 * x)) (xb (13 / 50 * x))
        (tb (3 / 5 * f) (13 / 50 * x)) - Astar := funext fun x => by rw [(dev_b f x).2.2, bt_tb, pX_xb]
    rw [e, ent42, ent02, m2]
    exact ((al2_dx h0 h1 z).sub_const Astar).congr_deriv (by rw [mul_zero]; ring)

theorem lf_A (n i : Fin 3) (x : ℝ) : lf n i x 0 = lf n i 1 0 * x := by
  fin_cases n <;> fin_cases i <;> simp [lf]
theorem lf_B (n i : Fin 3) (x : ℝ) : lf n i 0 x = lf n i 0 1 * x := by
  fin_cases n <;> fin_cases i <;> simp [lf]

theorem term_d {g : ℝ → ℝ} {g' : ℝ} (w s c : ℝ) (h : HasDerivAt g g' 0) :
    HasDerivAt (fun x => (w + s * 0.26 * (c * x)) * g x) (w * g' + s * 0.26 * c * g 0) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).const_mul (s * 0.26 * c)).const_add w).mul h
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp; ring
  · simp only [id, Pi.mul_apply]; ring

/-- "`F_{OP} = F_O + ½ ∂ₓF(xP)|₀`", `P = A`, for the entry used in `twoRay` -/
theorem entW_OA (w s : Fin 3 → ℝ) (n : Fin 3) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    HasDerivAt (fun x => Fd w s n f x 0) (2 * (entW w s n 3 f - entW w s n 0 f)) 0 := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    term_d (w i) (s i) (lf n i 1 0) (dev_dA i hf hf')
  simp only [← lf_A] at this
  refine this.congr_deriv ?_
  rw [entW3, entW0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : dev i 0 0 f = ent 0 i f := by fin_cases i <;> rfl
  rw [this]; ring
/-- the same for `P = B` -/
theorem entW_OB (w s : Fin 3 → ℝ) (n : Fin 3) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    HasDerivAt (fun x => Fd w s n f 0 x) (2 * (entW w s n 4 f - entW w s n 0 f)) 0 := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    term_d (w i) (s i) (lf n i 0 1) (dev_dB i hf hf')
  simp only [← lf_B] at this
  refine this.congr_deriv ?_
  rw [entW4, entW0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : dev i 0 0 f = ent 0 i f := by fin_cases i <;> rfl
  rw [this]; ring

/-- the constants subtracted in `Fd` form an affine function of `(a,b)` -/
theorem Fal_eq (w s : Fin 3 → ℝ) (n : Fin 3) (f a b : ℝ) : Fal w s n f a b = Fd w s n f a b +
    ((∑ i, w i) * Astar + (∑ i, s i * 0.26 * lf n i 1 0) * Astar * a
      + (∑ i, s i * 0.26 * lf n i 0 1) * Astar * b) := by
  have e : ∀ i, al i a b f = dev i a b f + Astar := fun i => by simp only [al, dev]; ring
  have e2 : ∀ i, u n i a b = 0.26 * (lf n i 1 0 * a + lf n i 0 1 * b) := fun i => by
    fin_cases n <;> fin_cases i <;> simp [u, lf]
  have e3 : ∀ i, lf n i a b = lf n i 1 0 * a + lf n i 0 1 * b := fun i => by
    fin_cases n <;> fin_cases i <;> simp [lf]
  simp only [Fal, Fd, e, e2, e3, Fin.sum_univ_three]
  ring

/-- **The claim of 17.1 as printed**, for `F = ∑ (wᵢ + sᵢuᵢ) αᵢ`:
`F ≥ 𝔼 F_{IJ} - (a+b) o (a E_A + b E_B)`, with `E_A = .015 (w₁+s₁)`,
`E_B = .042 [w₁ + 1.14 s₁ - (w₂+w₃)/2]₊`, and `M = .06 w₁` plus `.02 s₂, .0156 s₁, .06 (s₁+s₃)`. -/
theorem interpolation_bound (w s : Fin 3 → ℝ) (n : Fin 3) (a b o f : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i) (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : 0 ≤ o) (hab : a + b + o = 1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) :
    EIJ (Fal w s n f) (0.06 * w 0 + ![0.02 * s 1, 0.0156 * s 0, 0.06 * (s 0 + s 2)] n) a b
      - (a + b) * o * (a * (0.015 * (w 0 + s 0))
        + b * (0.042 * max (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0)) ≤ Fal w s n f a b := by
  obtain rfl : o = 1 - a - b := by linarith
  have dA := entW_OA w s n hf hf'
  have dB := entW_OB w s n hf hf'
  have h := twoRay w s n a b f hw hs ha hb (by linarith) hf hf'
  have e : Fal w s n f = fun a b => Fd w s n f a b + _ := funext₂ fun a b => Fal_eq w s n f a b
  rw [e, EIJ_affine dA.differentiableAt dB.differentiableAt, EIJ_eq]
  simp only [FOA, FOB, dA.deriv, dB.deriv]
  have e0 : Fd w s n f 0 0 = entW w s n 0 f := by
    fin_cases n <;>
    simp [Fd, entW0, Fin.sum_univ_three, lf, ent00, ent01, ent02]
  have e1 : Fd w s n f 1 0 = entW w s n 1 f := by
    simp only [Fd, entW1, Fin.sum_univ_three, ent10, ent11, ent12]; ring
  have e2 : Fd w s n f 0 1 = entW w s n 2 f := by
    simp only [Fd, entW2, Fin.sum_univ_three, ent20, ent21, ent22]; ring
  rw [e0, e1, e2]
  change _ ≤ Fd w s n f a b at h
  simp only [draw, errM, errA, errB] at h
  linarith

/-- "Apply (D) with two rays": the claim also follows from the two-draw lemma of Section 9, with
the chord bound `M` and the ray bounds `E_A, E_B` as its two comparisons. -/
theorem twoRay_from_D : TwoRay := by
  intro w s n a b f hw hs ha hb hab hf hf'
  change _ ≤ Fd w s n f a b
  have H := Ch9.twoDraw (n := 2) (fun p => Fd w s n f (p 0) (p 1))
    ![![0, errM w s n], ![errM w s n, 0]]
    ![2 * (entW w s n 3 f - entW w s n 0 f), 2 * (entW w s n 4 f - entW w s n 0 f)]
    ![errA w s, errB w s] (by intro i; fin_cases i <;> rfl)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (by
      intro p i j hij hp h1
      have p0 := hp 0; have p1 := hp 1
      rw [Fin.sum_univ_two] at h1
      have k : p 0 * Fd w s n f (p 0 + p 1) 0 + p 1 * Fd w s n f 0 (p 0 + p 1)
          - (p 0 + p 1) * (errM w s n * p 0 * p 1) ≤ (p 0 + p 1) * Fd w s n f (p 0) (p 1) := by
        rcases (add_nonneg p0 p1).eq_or_lt with h0 | h0
        · have a0 : p 0 = 0 := by linarith
          have b0 : p 1 = 0 := by linarith
          simp [a0, b0]
        · have c := mul_le_mul_of_nonneg_left (chordF n hw hs p0 p1 h0 h1 hf hf') h0.le
          refine le_trans (le_of_eq ?_) c
          field_simp
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · linarith
      · rw [add_comm (p 1) (p 0)]; linarith)
    (by
      intro i x hx hx'
      have e0 : Fd w s n f 0 0 = entW w s n 0 f := by
        fin_cases n <;> simp [Fd, entW0, Fin.sum_univ_three, lf, ent00, ent01, ent02]
      have e1 : Fd w s n f 1 0 = entW w s n 1 f := by
        simp only [Fd, entW1, Fin.sum_univ_three, ent10, ent11, ent12]; ring
      have e2 : Fd w s n f 0 1 = entW w s n 2 f := by
        simp only [Fd, entW2, Fin.sum_univ_three, ent20, ent21, ent22]; ring
      have rA := rayA_F n hw hs ⟨hx, hx'⟩ hf hf'
      have rB := rayB_F n hw hs ⟨hx, hx'⟩ hf hf'
      fin_cases i <;> simp [e0, e1, e2] <;> linarith)
    ![a, b] (by intro i; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_two] using hab)
  have e0 : Fd w s n f 0 0 = entW w s n 0 f := by
    fin_cases n <;> simp [Fd, entW0, Fin.sum_univ_three, lf, ent00, ent01, ent02]
  have e1 : Fd w s n f 1 0 = entW w s n 1 f := by
    simp only [Fd, entW1, Fin.sum_univ_three, ent10, ent11, ent12]; ring
  have e2 : Fd w s n f 0 1 = entW w s n 2 f := by
    simp only [Fd, entW2, Fin.sum_univ_three, ent20, ent21, ent22]; ring
  simp [Fin.sum_univ_two, e0, e1, e2] at H
  simp only [draw]
  linarith

/-! ### Divided differences and (17.1) -/

/-- `F[0,0,x,1]`, by the recursion of divided differences with `F[0,0] = F'(0) = d` -/
noncomputable def dd4 (F : ℝ → ℝ) (d x : ℝ) : ℝ :=
  let F0x := (F x - F 0) / (x - 0)
  let Fx1 := (F 1 - F x) / (1 - x)
  let F00x := (F0x - d) / (x - 0)
  let F0x1 := (Fx1 - F0x) / (1 - 0)
  (F0x1 - F00x) / (1 - 0)
/-- `Q[0,0,1,1]`, with `Q[0,0] = d₀`, `Q[1,1] = d₁` -/
noncomputable def dd4' (Q : ℝ → ℝ) (d0 d1 : ℝ) : ℝ :=
  let Q01 := (Q 1 - Q 0) / (1 - 0)
  let Q001 := (Q01 - d0) / (1 - 0)
  let Q011 := (d1 - Q01) / (1 - 0)
  (Q011 - Q001) / (1 - 0)

theorem dd4'_eq (Q : ℝ → ℝ) (d0 d1 : ℝ) : dd4' Q d0 d1 = d0 + d1 - 2 * (Q 1 - Q 0) := by
  simp only [dd4']; ring

/-- "the quadratic with entries `F_O, F_{OP}, F_P` exceeds `F(xP)` by exactly
`x²(1-x) F[0,0,x,1]`" -/
theorem quad_sub (F : ℝ → ℝ) (d : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) ^ 2 * F 0 + 2 * x * (1 - x) * (F 0 + 1 / 2 * d) + x ^ 2 * F 1 - F x
      = x ^ 2 * (1 - x) * dd4 F d x := by
  have a : x ≠ 0 := hx.1.ne'
  have b : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  simp only [dd4]; field_simp; ring
theorem Er_dd4 (F : ℝ → ℝ) (d : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Er F d x = -(x ^ 2 * (1 - x) * dd4 F d x) := by
  rw [← quad_sub F d hx]; simp only [Er]; ring

/-- "a monomial of degree `n ≥ 3` contributes `1 + x + ⋯ + x^{n-3}`" -/
theorem dd4_pow {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dd4 (fun x => x ^ n) 0 x = ∑ i ∈ Finset.range (n - 3 + 1), x ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : x ^ 2 * (1 - x) ≠ 0 := (mul_pos (pow_pos hx.1 2) (sub_pos.2 hx.2)).ne'
  have := (Er_dd4 (fun x => x ^ (m + 3)) 0 hx).symm.trans (er_pow m x)
  rw [Nat.add_sub_cancel]
  exact mul_left_cancel₀ w (neg_injective this)

/-- **(17.1)**: if the Taylor coefficients of `F` from degree three on are at most those of `Q`, and
these are nonnegative, then `F[0,0,x,1] ≤ Q[0,0,1,1] = Q'(0)+Q'(1)-2(Q(1)-Q(0))`. The series
are taken on `|x| < r` with `r > 1`. -/
theorem eq17_1 {F Q : ℝ → ℝ} {a q : ℕ → ℝ} {r : ℝ} (hr : 1 < r) (ca : Conv a r) (cq : Conv q r)
    (hF : ∀ x, |x| < r → F x = ser a x) (hQ : ∀ x, |x| < r → Q x = ser q x)
    (le : ∀ n : ℕ, 3 ≤ n → a n ≤ q n) (nn : ∀ n : ℕ, 3 ≤ n → 0 ≤ q n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    dd4 F (deriv F 0) x ≤ dd4' Q (deriv Q 0) (deriv Q 1) ∧
    dd4' Q (deriv Q 0) (deriv Q 1) = deriv Q 0 + deriv Q 1 - 2 * (Q 1 - Q 0) := by
  refine ⟨?_, dd4'_eq _ _ _⟩
  have r0 : |(0 : ℝ)| < r := by simp; linarith
  have r1 : |(1 : ℝ)| < r := by simpa
  have rx : |x| < r := by rw [abs_of_pos hx.1]; linarith [hx.2]
  have dv : ∀ {F : ℝ → ℝ} {a : ℕ → ℝ}, Conv a r → (∀ x, |x| < r → F x = ser a x) →
      ∀ y, |y| < r → deriv F y = ser (dco a) y := fun c h y hy =>
    ((c.hasDerivAt hy).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with z hz
      exact h z hz)).deriv
  have d0 : deriv F 0 = a 1 := by rw [dv ca hF 0 r0, ser_zero]; simp [dco]
  have q0 : deriv Q 0 = q 1 := by rw [dv cq hQ 0 r0, ser_zero]; simp [dco]
  have q1 : HasSum (fun n : ℕ => (n : ℝ) * q n) (deriv Q 1) := by
    rw [dv cq hQ 1 r1, ← hasSum_nat_add_iff' 1]
    simpa [dco] using cq.d.sum r1
  have := interp (g := F) (a := a) (q := q) (Q1 := Q 1) (Q1' := deriv Q 1) (x := x)
    ⟨hx.1.le, hx.2.le⟩ (by rw [hF 0 r0, ser_zero]) (by rw [hF 1 r1]; simpa using ca.sum r1)
    (by rw [hF x rx]; exact ca.sum rx) (by rw [hQ 1 r1]; simpa using cq.sum r1) q1 le nn
  rw [← d0, Er_dd4 F _ hx, neg_le_neg_iff, ← q0] at this
  have w : 0 < x ^ 2 * (1 - x) := mul_pos (pow_pos hx.1 2) (sub_pos.2 hx.2)
  have e : q 0 = Q 0 := by rw [hQ 0 r0, ser_zero]
  rw [e] at this
  rw [dd4'_eq]
  exact le_of_mul_le_mul_left this w

/-- "Alternatively a third derivative bound gives `F[0,0,x,1] ≤ sup F'''/6` by Rolle's theorem" -/
theorem dd4_le_third {g g1 g2 g3 : ℝ → ℝ} {B : ℝ}
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 x) x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 x) x)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, g3 x ≤ B) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∃ ξ ∈ Ioo (0 : ℝ) 1, dd4 g (g1 0) x = g3 ξ / 6) ∧ dd4 g (g1 0) x ≤ B / 6 := by
  obtain ⟨ξ, hξ, e⟩ := er_rolle h0 h1 h2 hx
  rw [Er_dd4 g _ hx] at e
  have w : x ^ 2 * (1 - x) ≠ 0 := (mul_pos (pow_pos hx.1 2) (sub_pos.2 hx.2)).ne'
  have e' := mul_left_cancel₀ w (neg_injective e)
  exact ⟨⟨ξ, hξ, e'⟩, by rw [e']; linarith [hB ξ ⟨hξ.1.le, hξ.2.le⟩]⟩

/-! ### 17.2 The diagonal ray `B` -/

/-- on ray `B`, `X = Y = (1+v)/2` with `v = .26x`, and `t = K - λ(1-v)` -/
theorem rayB_dots (f x : ℝ) : lX 0 x = xb (0.26 * x) ∧ lY x = xb (0.26 * x) ∧
    lt 0 x f = tb (0.6 * f) (0.26 * x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [lX, lY, lt, xb, tb] <;> ring

/-- "`D = (p₀-λv)(q-(1-λ)v-v²/2) = Q₀(1-dv-jv²+kv³)`" -/
theorem D_factor (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (v : ℝ) :
    gramD (tb l v) (xb v) (xb v) = (p0 l - l * v) * (q0 l - (1 - l) * v - v ^ 2 / 2) ∧
    (p0 l - l * v) * (q0 l - (1 - l) * v - v ^ 2 / 2) =
      Q0 l * (1 - dd l * v - jj l * v ^ 2 + kk l * v ^ 3) :=
  ⟨Db_fac l v, (Db_fac l v).symm.trans (Db_eq h0 h1 v)⟩

/-- "The two summands of `d` are increasing." -/
theorem summand1_mono : MonotoneOn (fun l => (1 - l) / q0 l) (Icc 0 (3 / 5)) := by
  intro x hx y hy h
  change (1 - x) / q0 x ≤ (1 - y) / q0 y
  rw [div_le_div_iff₀ (q0_pos hx.2) (q0_pos hy.2)]; unfold q0 p0; nlinarith
theorem summand2_mono : MonotoneOn (fun l => l / p0 l) (Icc 0 (3 / 5)) := by
  intro x hx y hy h
  change x / p0 x ≤ y / p0 y
  rw [div_le_div_iff₀ (p0_pos hx.1) (p0_pos hy.1)]; unfold p0; nlinarith

/-- a quadratic with nonpositive leading coefficient, positive at `0` and `.6` -/
theorem quad_endpoints {a b c : ℝ} (ha : a ≤ 0) (e0 : 0 < c) (e1 : 0 < a * (3 / 5) ^ 2 + b * (3 / 5) + c)
    (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 0 < a * l ^ 2 + b * l + c := by
  have k := mul_nonneg (neg_nonneg.2 ha) (mul_nonneg h0 (sub_nonneg.2 h1))
  have m0 := mul_nonneg h0 e1.le
  have m1 := mul_nonneg (sub_nonneg.2 h1) e0.le
  have : 0 < 3 / 5 * (a * l ^ 2 + b * l + c) := by
    rcases h0.eq_or_lt with h | h
    · subst h; simpa using e0
    · have := mul_pos h e1; nlinarith
  linarith

/-- "For `j,k` clear `Q₀` and check endpoints for the upper bounds and the minimum of a quadratic for
`j > 0`": the cleared differences are quadratics with negative leading coefficients, positive at
both endpoints, and the numerator of `j` is `(λ-1/4)² + c/2 - 1/16`. -/
theorem jk_cleared (l : ℝ) :
    163 / 100 * Q0 l - (p0 l / 2 - l * (1 - l)) =
      (-263 / 100) * l ^ 2 + (163 / 100 * (3 / 2 - 32 / 27) + 1 / 2) * l
        + (163 / 100 * (16 / 27 * (3 / 2 - 16 / 27)) - 8 / 27) ∧
    83 / 100 * (2 * Q0 l) - l = (-166 / 100) * l ^ 2 + (166 / 100 * (3 / 2 - 32 / 27) - 1) * l
        + 166 / 100 * (16 / 27 * (3 / 2 - 16 / 27)) ∧
    p0 l / 2 - l * (1 - l) = (l - 1 / 4) ^ 2 + (8 / 27 - 1 / 16) := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold Q0 q0) <;> unfold p0 <;> ring
theorem jk_endpoints :
    (0 < 163 / 100 * Q0 0 - (p0 0 / 2 - 0 * (1 - 0)) ∧
      0 < 163 / 100 * Q0 (3 / 5) - (p0 (3 / 5) / 2 - 3 / 5 * (1 - 3 / 5))) ∧
    (0 < 83 / 100 * (2 * Q0 0) - 0 ∧ 0 < 83 / 100 * (2 * Q0 (3 / 5)) - 3 / 5) ∧
    (0 : ℝ) < 8 / 27 - 1 / 16 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (try unfold Q0 q0 p0) <;> norm_num
theorem jk_bounds (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    0 < jj l ∧ jj l < 1.63 ∧ 0 ≤ kk l ∧ kk l < 0.83 ∧ dd l < 1.81 := by
  have hQ := Q0_pos h0 h1
  obtain ⟨a, b, c⟩ := jk_cleared l
  refine ⟨?_, ?_, kk_nonneg h0 h1, ?_, ?_⟩
  · unfold jj; rw [c]; exact div_pos (by nlinarith [sq_nonneg (l - 1 / 4)]) hQ
  · have := quad_endpoints (a := -263 / 100) (b := 163 / 100 * (3 / 2 - 32 / 27) + 1 / 2)
      (c := 163 / 100 * (16 / 27 * (3 / 2 - 16 / 27)) - 8 / 27) (by norm_num) (by norm_num)
      (by norm_num) h0 h1
    unfold jj; rw [div_lt_iff₀ hQ]; norm_num at a this ⊢; linarith
  · have := quad_endpoints (a := -166 / 100) (b := 166 / 100 * (3 / 2 - 32 / 27) - 1)
      (c := 166 / 100 * (16 / 27 * (3 / 2 - 16 / 27))) (by norm_num) (by norm_num)
      (by norm_num) h0 h1
    unfold kk; rw [div_lt_iff₀ (by linarith)]; norm_num at b this ⊢; linarith
  · have := dd_lt h0 h1; norm_num at this ⊢; exact this

/-- "For convergence use `1.81v+1.63v²+.83v³ < 1` at `v = .26`" -/
theorem conv_check : (1.81 : ℝ) * 0.26 + 1.63 * 0.26 ^ 2 + 0.83 * 0.26 ^ 3 < 1 := by norm_num
/-- "the expansions below converge beyond `v = .26`": absolutely on `|v| < .3`, for `√Q₀ Z`, for
`√Q₀ Z P` and for `√Q₀ Z (P/2+L)`, hence for the angles -/
theorem conv_beyond (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : (0.26 : ℝ) < 3 / 10 ∧
    Conv (zz l) (3 / 10) ∧ Conv (ff l) (3 / 10) ∧ Conv (GG l) (3 / 10) :=
  ⟨by norm_num, conv_zz h0 h1, conv_ff h0 h1, (GG_ser h0 h1).1⟩

/-- **(17.2)** -/
theorem eq17_2 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => zz l n * v ^ n) (√(Q0 l) * Zb l v)) ∧
    ∀ n : ℕ, 2 ≤ n → (1.17 + 0.4 * l) * zz l (n - 1) ≤ zz l n := by
  refine ⟨fun v hv => by rw [← zz_ser h0 h1 hv]; exact (conv_zz h0 h1).sum hv, fun n hn => ?_⟩
  have := zz_ratio h0 h1 hn
  unfold RR at this; norm_num at this ⊢; exact this

/-- `z_n` with "zero for missing subscripts" -/
noncomputable def zi (l : ℝ) : ℤ → ℝ
  | Int.ofNat n => zz l n
  | Int.negSucc _ => 0
/-- "`z_n = (1-1/(2n)) d z_{n-1} + (1-1/n) j z_{n-2} - (1-3/(2n)) k z_{n-3}`", "`z₀ = 1`, `z₁ = h`" -/
theorem zi_rec (l : ℝ) : zi l 0 = 1 ∧ zi l 1 = hh l ∧ ∀ n : ℕ, 1 ≤ n →
    zi l n = (1 - 1 / (2 * (n : ℝ))) * dd l * zi l (n - 1) + (1 - 1 / (n : ℝ)) * jj l * zi l (n - 2)
      - (1 - 3 / (2 * (n : ℝ))) * kk l * zi l (n - 3) := by
  refine ⟨zz0 l, zz1 l, fun n hn => ?_⟩
  match n, hn with
  | 1, _ =>
    change zz l 1 = _ * zz l 0 + _ * 0 - _ * 0
    rw [zz0, zz1]; unfold hh; norm_num; ring
  | 2, _ =>
    change zz l 2 = _ * zz l 1 + _ * zz l 0 - _ * 0
    rw [zz2, zz0, zz1]; unfold hh; norm_num; ring
  | n + 3, _ =>
    have e1 : (((n + 3 : ℕ) : ℤ) - 1) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((n + 3 : ℕ) : ℤ) - 2) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e3 : (((n + 3 : ℕ) : ℤ) - 3) = ((n : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    change zz l (n + 3) = _ * zz l (n + 2) + _ * zz l (n + 1) - _ * zz l n
    rw [zz_succ]; push_cast; ring

theorem R0 (h0 : 0 ≤ l) : 0 < RR l := RR_pos h0
theorem d0 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 0 < dd l := by
  have := hh_gt h0 h1; unfold hh at this; linarith

/-- "For `n ≥ 4` induction gives `z_{n-1} ≤ (d+j/R) z_{n-2}`" -/
theorem step_upper (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 4 ≤ n) :
    zz l (n - 1) ≤ (dd l + jj l / RR l) * zz l (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 from rfl, show m + 4 - 2 = m + 2 from rfl, zz_succ]
  have R := R0 h0
  have p0 := zz_pos h0 h1 m; have p1 := zz_pos h0 h1 (m + 1); have p2 := zz_pos h0 h1 (m + 2)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a : 1 - 1 / (2 * ((m : ℝ) + 3)) ≤ 1 := by
    have : 0 ≤ 1 / (2 * ((m : ℝ) + 3)) := by positivity
    linarith
  have b : 1 - 1 / ((m : ℝ) + 3) ≤ 1 := by
    have : 0 ≤ 1 / ((m : ℝ) + 3) := by positivity
    linarith
  have c : 0 ≤ 1 - 3 / (2 * ((m : ℝ) + 3)) := by
    have : 3 / (2 * ((m : ℝ) + 3)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have k1 := mul_le_mul_of_nonneg_right a (mul_pos (d0 h0 h1) p2).le
  have k2 := mul_le_mul_of_nonneg_right b (mul_pos (jj_pos h0 h1) p1).le
  have k3 := mul_nonneg c (mul_nonneg (kk_nonneg h0 h1) p0.le)
  have r := zz_ratio h0 h1 (n := m + 2) (by omega)
  rw [show m + 2 - 1 = m + 1 from rfl] at r
  have k4 : jj l * zz l (m + 1) ≤ jj l / RR l * zz l (m + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ R]
    have := mul_le_mul_of_nonneg_left r (jj_pos h0 h1).le; linarith
  linarith
/-- "`z_n ≥ (7d/8) z_{n-1} + ¾ (j-k/R) z_{n-2} ≥ R z_{n-1}`, by rows 5 and 6" -/
theorem step_lower (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 4 ≤ n) :
    7 * dd l / 8 * zz l (n - 1) + 3 / 4 * (jj l - kk l / RR l) * zz l (n - 2) ≤ zz l n ∧
    RR l * zz l (n - 1) ≤
      7 * dd l / 8 * zz l (n - 1) + 3 / 4 * (jj l - kk l / RR l) * zz l (n - 2) := by
  have up := step_upper h0 h1 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 from rfl, show m + 4 - 2 = m + 2 from rfl] at *
  have R := R0 h0
  have p1 := zz_pos h0 h1 (m + 1); have p2 := zz_pos h0 h1 (m + 2); have p3 := zz_pos h0 h1 (m + 3)
  have r5 := row5.pos (by norm_num) h0 h1 (Q0_pos h0 h1)
  have r6 := row6.pos (by norm_num) h0 h1 (pow_pos (Q0_pos h0 h1) 2)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have J : 0 < jj l - kk l / RR l := by
    rw [sub_pos, div_lt_iff₀ R]; simpa using r5
  constructor
  · have e := zz_succ l (m + 1)
    rw [show m + 1 + 3 = m + 4 from rfl, show m + 1 + 2 = m + 3 from rfl,
      show m + 1 + 1 = m + 2 from rfl] at e
    push_cast at e
    have a : 7 / 8 ≤ 1 - 1 / (2 * ((m : ℝ) + 1 + 3)) := by
      have : 1 / (2 * ((m : ℝ) + 1 + 3)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have b : 3 / 4 ≤ 1 - 1 / ((m : ℝ) + 1 + 3) := by
      have : 1 / ((m : ℝ) + 1 + 3) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have c : 1 - 3 / (2 * ((m : ℝ) + 1 + 3)) ≤ 1 - 1 / ((m : ℝ) + 1 + 3) := by
      have : 1 / ((m : ℝ) + 1 + 3) ≤ 3 / (2 * ((m : ℝ) + 1 + 3)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    have r := zz_ratio h0 h1 (n := m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 from rfl] at r
    have k0 := kk_nonneg h0 h1
    have s : kk l * zz l (m + 1) ≤ kk l / RR l * zz l (m + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ R]
      have := mul_le_mul_of_nonneg_left r k0; linarith
    have k1 := mul_le_mul_of_nonneg_right a (mul_pos (d0 h0 h1) p3).le
    have k2 := mul_le_mul_of_nonneg_right b (mul_pos J p2).le
    have k3 := mul_le_mul_of_nonneg_right c (mul_nonneg k0 p1.le)
    have k4 := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ 1 - 1 / ((m : ℝ) + 1 + 3))
    rw [e]; linarith
  · have e : (7 * dd l / 8 - RR l) * (dd l + jj l / RR l) + 3 / 4 * (jj l - kk l / RR l) =
        ((7 * dd l / 8 - RR l) * (RR l * dd l + jj l) + 3 * (jj l * RR l - kk l) / 4) / RR l := by
      field_simp
    have k := mul_pos (e ▸ div_pos r6 R) p2
    rcases le_total 0 (7 * dd l / 8 - RR l) with hs | hs
    · have := mul_nonneg hs p3.le; have := mul_pos J p2; linarith
    · have := mul_le_mul_of_nonpos_left up hs; linarith

/-! #### The angles on the ray -/

/-- "`α₁' = ZP`, `-α₂' = -α₃' = Z(P/2+L)`", with `α₂` opposite `X` and `α₃` opposite `Y` -/
theorem angles_dv (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    HasDerivAt (fun v => ang (tb l v) (xb v) (xb v)) (Zb l v * Pf l v) v ∧
    HasDerivAt (fun v => ang (xb v) (xb v) (tb l v)) (-(Zb l v * (Pf l v / 2 + Lf l v))) v ∧
    HasDerivAt (fun v => ang (xb v) (tb l v) (xb v)) (-(Zb l v * (Pf l v / 2 + Lf l v))) v := by
  refine ⟨b1_dv h0 h1 hv, b2_dv h0 h1 hv, ?_⟩
  have e : (fun v => ang (xb v) (tb l v) (xb v)) = fun v => ang (xb v) (xb v) (tb l v) :=
    funext fun v => ang_swap _ _ _
  rw [e]; exact b2_dv h0 h1 hv

/-- "`P₀ = (2c-λ)/3` and `P_i = c-(-1)^i(c+4λ)/3^{i+1}` for `i > 0`", the coefficients of `P`, all
positive -/
theorem P_coef (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => Pc l n * v ^ n) (Pf l v)) ∧
    Pc l 0 = (2 * (16 / 27) - l) / 3 ∧
    (∀ i : ℕ, 0 < i → Pc l i = 16 / 27 - (-1) ^ i * (16 / 27 + 4 * l) / 3 ^ (i + 1)) ∧
    ∀ i, 0 < Pc l i := by
  refine ⟨fun v hv => by rw [← (conv_Pc l).2 v hv]; exact (conv_Pc l).1.sum hv, rfl, fun i hi => ?_,
    Pc_pos h0 h1⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rfl
/-- "`f_n = ∑_{i≤n} P_i z_{n-i}`", the coefficients of `√Q₀ α₁'`, positive -/
theorem f_coef (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    (∀ n, ff l n = ∑ i ∈ Finset.range (n + 1), Pc l i * zz l (n - i)) ∧ (∀ n, 0 < ff l n) ∧
    ∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => ff l n * v ^ n) (√(Q0 l) * (Zb l v * Pf l v)) :=
  ⟨fun _ => rfl, ff_pos h0 h1, fun v hv => by
    rw [← ff_ser h0 h1 hv]; exact (conv_ff h0 h1).sum hv⟩

/-- "`P_n > .58`, `P_{n-1} < .63`, `R-h < .86`" for `n ≥ 3`, and "`1.14R > 4/3`" -/
theorem P_consts (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {n : ℕ} (hn : 3 ≤ n) :
    0.58 < Pc l n ∧ Pc l (n - 1) < 0.63 ∧ RR l - hh l < 0.86 ∧ 4 / 3 < 1.14 * RR l := by
  have a := Pc_gt h0 h1 hn
  have b := Pc_lt h0 h1 (n := n - 1) (by omega)
  have c := hh_gt h0 h1
  refine ⟨by norm_num at a ⊢; exact a, by norm_num at b ⊢; exact b, ?_, ?_⟩ <;> unfold RR <;>
    norm_num at c ⊢ <;> linarith

/-- "For `u = 1/3, λ/m` one has `u < h`." -/
theorem u_lt_h (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : 1 / 3 < hh l ∧ l / m0 l < hh l :=
  ⟨by linarith [hh_gt h0 h1], hh_gt' h0 h1⟩
/-- "`[vⁿ] √Q₀ Z/(1+uv) ≥ z_n(1-u/R)` for `n ≥ 2`", for both values of `u` -/
theorem geom_coef (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) {u : ℝ} (hu : u = 1 / 3 ∨ u = l / m0 l) :
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => gg l u n * v ^ n) (√(Q0 l) * Zb l v / (1 + u * v))) ∧
    ∀ n : ℕ, 2 ≤ n → zz l n * (1 - u / RR l) ≤ gg l u n := by
  have k : 0 ≤ u ∧ u < hh l ∧ u ≤ 1 := by
    rcases hu with rfl | rfl
    · exact ⟨by norm_num, (u_lt_h h0 h1).1, by norm_num⟩
    · exact ⟨(lm_lt h0 h1).1, (u_lt_h h0 h1).2, (lm_lt h0 h1).2⟩
  obtain ⟨c, e⟩ := gg_ser h0 h1 k.1 k.2.2
  exact ⟨fun v hv => by rw [← e v hv]; exact c.sum hv, fun n hn => gg_ge h0 h1 k.1 k.2.1 k.2.2 hn⟩
/-- "Row 7 consequently makes `[vⁿ] ZL ≥ 0` there": the coefficients of `√Q₀ Z L` -/
theorem ZL_coef (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => LL l n * v ^ n) (√(Q0 l) * (Zb l v * Lf l v))) ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ LL l n := by
  refine ⟨fun v hv => ?_, fun n hn => LL_nonneg h0 h1 hn⟩
  have g := (GG_ser h0 h1).1.sum hv
  rw [(GG_ser h0 h1).2 v hv] at g
  have f := (f_coef h0 h1).2.2 v hv
  convert g.sub (f.mul_left (1 / 2)) using 1
  · funext n; unfold GG; ring
  · ring

/-- `λ/m` is convex, so `2(c+λ)/3 - λ/(2m)` is concave in `λ` -/
theorem PL0_concave : ConcaveOn ℝ (Icc 0 (3 / 5)) fun l => 2 * (16 / 27 + l) / 3 - l / (2 * m0 l) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have mx := m0_pos hx.2; have my := m0_pos hy.2
  have hz : a * x + b * y ≤ 3 / 5 := by
    have := mul_le_mul_of_nonneg_left hx.2 ha; have := mul_le_mul_of_nonneg_left hy.2 hb
    have : a * (3 / 5) + b * (3 / 5) = 3 / 5 := by rw [← add_mul, hab, one_mul]
    linarith
  have mz := m0_pos hz
  simp only [smul_eq_mul]
  have e : ∀ z, 0 < m0 z → z / (2 * m0 z) = 19 / 27 * (1 / m0 z) - 1 / 2 := fun z hz => by
    have : z = 38 / 27 - m0 z := by unfold m0; ring
    field_simp; linarith
  rw [e x mx, e y my, e _ mz]
  have em : m0 (a * x + b * y) = a * m0 x + b * m0 y := by
    unfold m0; linear_combination (-(38 / 27)) * hab
  have key : 1 / m0 (a * x + b * y) ≤ a * (1 / m0 x) + b * (1 / m0 y) := by
    rw [div_le_iff₀ mz, em]
    have : (a * (1 / m0 x) + b * (1 / m0 y)) * (a * m0 x + b * m0 y) =
        (a + b) ^ 2 + a * b * ((m0 x - m0 y) ^ 2 / (m0 x * m0 y)) := by field_simp; ring
    rw [this, hab]
    have : 0 ≤ a * b * ((m0 x - m0 y) ^ 2 / (m0 x * m0 y)) := by positivity
    linarith
  obtain rfl : b = 1 - a := by linarith
  linarith

/-- "`P/2+L` has constant coefficient `2(c+λ)/3-λ/(2m) ≥ .395`" -/
theorem PL_const (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) :
    Pf l 0 / 2 + Lf l 0 = 2 * (16 / 27 + l) / 3 - l / (2 * m0 l) ∧
    0.395 ≤ 2 * (16 / 27 + l) / 3 - l / (2 * m0 l) := by
  refine ⟨?_, by have := PL0 h0 h1; norm_num at this ⊢; exact this⟩
  have m := (m0_pos h1).ne'
  have e : l = 38 / 27 - m0 l := by unfold m0; ring
  unfold Pf Lf; generalize m0 l = M at *; subst e; field_simp; ring
/-- the endpoint values used for `.395` "by concavity in `λ`" -/
theorem PL0_ends : (0.395 : ℝ) ≤ 2 * (16 / 27 + 0) / 3 - 0 / (2 * m0 0) ∧
    (0.395 : ℝ) ≤ 2 * (16 / 27 + 3 / 5) / 3 - (3 / 5) / (2 * m0 (3 / 5)) := by
  unfold m0; norm_num
/-- "and linear coefficient at least `c/2-(c+2.4)/18-.6/(2(1+K)) > -.09`" -/
theorem PL_linear (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : ∃ e : ℝ,
    HasDerivAt (fun v => Pf l v / 2 + Lf l v) e 0 ∧
    (16 / 27 : ℝ) / 2 - (16 / 27 + 2.4) / 18 - 0.6 / (2 * (1 + 11 / 27)) ≤ e ∧
    (-0.09 : ℝ) < (16 / 27 : ℝ) / 2 - (16 / 27 + 2.4) / 18 - 0.6 / (2 * (1 + 11 / 27)) := by
  have m := m0_pos h1
  refine ⟨Pc l 1 / 2 - (16 / 27 + 4 * l) / 9 - (38 / 27 - 2 * l) / (2 * m0 l) * (l / m0 l), ?_, ?_,
    by norm_num⟩
  · have i := hasDerivAt_id (0 : ℝ)
    have a1 := (hasDerivAt_const (0 : ℝ) (16 / 27 : ℝ)).div (i.const_sub 1) (by norm_num)
    have a2 := (hasDerivAt_const (0 : ℝ) (16 / 27 + 4 * l)).div (i.const_add 3) (by norm_num)
    have a3 := (hasDerivAt_const (0 : ℝ) (38 / 27 - 2 * l)).div
      (((i.const_mul l).const_add (m0 l)).const_mul 2) (by simpa using m.ne')
    have := (((a1.add_const l).sub a2).div_const 2).add ((a2.add a3).sub_const ((1 + l) / 2))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => ?_)
    · simp [Pc]; field_simp; ring
    · simp [Pf, Lf]
  · have a : (38 / 27 - 2 * l) / (2 * m0 l) * (l / m0 l) ≤ (3 / 5) / (2 * (38 / 27)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      unfold m0; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg l]
    unfold Pc; norm_num at a ⊢; linarith

/-- "`-α₂` has nonnegative coefficients from degree two on, and from degree three they dominate those
of `α₁/2`", for the coefficients in `v` -/
theorem neg_al2_coef (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : ∃ a b : ℕ → ℝ,
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => a n * v ^ n) (ang (tb l v) (xb v) (xb v))) ∧
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => b n * v ^ n) (ang (xb v) (xb v) (tb l v))) ∧
    (∀ n : ℕ, 2 ≤ n → 0 ≤ -b n) ∧ (∀ n : ℕ, 3 ≤ n → a n / 2 ≤ -b n) ∧
    ∀ n : ℕ, 3 ≤ n → a (n - 1) ≤ 1.14 * a n := by
  obtain ⟨c, e⟩ := al1_ser h0 h1
  obtain ⟨c', e'⟩ := al2_ser h0 h1
  refine ⟨_, _, fun v hv => by rw [e v hv]; exact c.sum hv,
    fun v hv => by rw [e' v hv]; exact c'.sum hv, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := aco_neg h0 h1 (ang (xb 0) (xb 0) (tb l 0)) (m + 1); linarith
  · have := aco_half h0 h1 (ang (tb l 0) (xb 0) (xb 0)) (ang (xb 0) (xb 0) (tb l 0)) hn; linarith
  · have := aco_114 h0 h1 (ang (tb l 0) (xb 0) (xb 0)) hn; norm_num at this ⊢; exact this

/-- "every coefficient of `α₁` from degree two on [is] below its value at `λ = .6`" -/
theorem al1_coef_le (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) : ∃ a a' : ℕ → ℝ,
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => a n * v ^ n) (ang (tb l v) (xb v) (xb v))) ∧
    (∀ v : ℝ, |v| < 3 / 10 → HasSum (fun n => a' n * v ^ n) (ang (tb (3 / 5) v) (xb v) (xb v))) ∧
    ∀ n : ℕ, 2 ≤ n → a n ≤ a' n := by
  obtain ⟨c, e⟩ := al1_ser h0 h1
  obtain ⟨c', e'⟩ := al1_ser (l := 3 / 5) (by norm_num) le_rfl
  exact ⟨_, _, fun v hv => by rw [e v hv]; exact c.sum hv,
    fun v hv => by rw [e' v hv]; exact c'.sum hv, fun n hn => coef_lam h0 h1 _ _ hn⟩

/-- the coefficient in `v` of a power series times `v` -/
theorem shift_sum {a : ℕ → ℝ} {S : ℝ} (h : HasSum (fun n => a n * v ^ n) S) :
    HasSum (fun n => sh a n * v ^ n) (v * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, sh, zero_mul, sub_zero]
  exact (h.mul_left v).congr_fun fun n => by ring

/-- "Thus (17.1) applies with `Q = [w₁+1.14s₁-(w₂+w₃)/2]₊ α₁|_{λ=.6}`": the coefficients of `F` on the
ray `B` (in `v`) from degree three on are at most those of `Q`, which are nonnegative. -/
theorem Q_dominates (w s : Fin 3 → ℝ) (n : Fin 3) {f : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hf : 0 ≤ f) (hf' : f ≤ 1) : ∃ F q : ℕ → ℝ,
    (∀ x : ℝ, |0.26 * x| < 3 / 10 → HasSum (fun k => F k * (0.26 * x) ^ k) (Fal w s n f 0 x)) ∧
    (∀ x : ℝ, |0.26 * x| < 3 / 10 → HasSum (fun k => q k * (0.26 * x) ^ k)
      (max (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0 * al 0 0 x 1)) ∧
    (∀ k : ℕ, 3 ≤ k → F k ≤ q k) ∧ ∀ k : ℕ, 3 ≤ k → 0 ≤ q k := by
  have h0 : 0 ≤ 3 / 5 * f := by linarith
  have h1 : 3 / 5 * f ≤ 3 / 5 := by linarith
  have t0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  obtain ⟨cA, eA⟩ := al1_ser h0 h1
  obtain ⟨cB, eB⟩ := al2_ser h0 h1
  obtain ⟨cQ, eQ⟩ := al1_ser t0 le_rfl
  have k1 := fun n hn => aco_114 h0 h1 (ang (tb (3 / 5 * f) 0) (xb 0) (xb 0)) (n := n) hn
  have k2 := fun n hn => aco_half h0 h1 (ang (tb (3 / 5 * f) 0) (xb 0) (xb 0))
    (ang (xb 0) (xb 0) (tb (3 / 5 * f) 0)) (n := n) hn
  have k3 := fun n => aco_neg h0 h1 (ang (xb 0) (xb 0) (tb (3 / 5 * f) 0)) n
  have k4 := fun n => aco_pos h0 h1 (ang (tb (3 / 5 * f) 0) (xb 0) (xb 0)) n
  have k5 := fun n hn => coef_lam h0 h1 (ang (tb (3 / 5 * f) 0) (xb 0) (xb 0))
    (ang (tb (3 / 5) 0) (xb 0) (xb 0)) (n := n) hn
  have k6 := fun n => aco_pos t0 le_rfl (ang (tb (3 / 5) 0) (xb 0) (xb 0)) n
  generalize aco (3 / 5 * f) (ang (tb (3 / 5 * f) 0) (xb 0) (xb 0)) (ff (3 / 5 * f)) = A at *
  generalize aco (3 / 5 * f) (ang (xb 0) (xb 0) (tb (3 / 5 * f) 0)) (fun n => -GG (3 / 5 * f) n) = B at *
  generalize aco (3 / 5) (ang (tb (3 / 5) 0) (xb 0) (xb 0)) (ff (3 / 5)) = A' at *
  have e0 : ∀ x f, al 0 0 x f = ang (tb (3 / 5 * f) (0.26 * x)) (xb (0.26 * x)) (xb (0.26 * x)) := by
    intro x f; obtain ⟨a, b, c⟩ := rayB_dots f x
    change ang (lt 0 x f) (lX 0 x) (lY x) = _
    rw [a, b, c]; norm_num
  have e1 : ∀ x, al 1 0 x f = ang (xb (0.26 * x)) (xb (0.26 * x)) (tb (3 / 5 * f) (0.26 * x)) := by
    intro x; obtain ⟨a, b, c⟩ := rayB_dots f x
    change ang (lX 0 x) (lY x) (lt 0 x f) = _
    rw [a, b, c]; norm_num
  have e2 : ∀ x, al 2 0 x f = ang (xb (0.26 * x)) (xb (0.26 * x)) (tb (3 / 5 * f) (0.26 * x)) := by
    intro x; obtain ⟨a, b, c⟩ := rayB_dots f x
    change ang (lY x) (lt 0 x f) (lX 0 x) = _
    rw [a, b, c, ang_swap]; norm_num
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  have cmax := le_max_left (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0
  have cpos := le_max_right (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0
  generalize max (w 0 + 1.14 * s 0 - (w 1 + w 2) / 2) 0 = C at *
  -- `S` prices the first corner, `S2` the other two
  have key : ∀ S S2 : ℝ, 0 ≤ S → S ≤ s 0 → 0 ≤ S2 →
      (∀ x, Fal w s n f 0 x = (w 0 + S * (0.26 * x)) * al 0 0 x f
        + ((w 1 + w 2) + S2 * (0.26 * x)) * al 1 0 x f) → ∃ F q : ℕ → ℝ,
    (∀ x : ℝ, |0.26 * x| < 3 / 10 → HasSum (fun k => F k * (0.26 * x) ^ k) (Fal w s n f 0 x)) ∧
    (∀ x : ℝ, |0.26 * x| < 3 / 10 → HasSum (fun k => q k * (0.26 * x) ^ k) (C * al 0 0 x 1)) ∧
    (∀ k : ℕ, 3 ≤ k → F k ≤ q k) ∧ ∀ k : ℕ, 3 ≤ k → 0 ≤ q k := by
    intro S S2 hS hS' hS2 hF
    refine ⟨fun k => w 0 * A k + S * sh A k + ((w 1 + w 2) * B k + S2 * sh B k), fun k => C * A' k,
      fun x hx => ?_, fun x hx => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have a := cA.sum hx; have b := cB.sum hx
      rw [← eA _ hx] at a; rw [← eB _ hx] at b
      rw [hF, e0, e1]
      have := ((a.mul_left (w 0)).add ((shift_sum a).mul_left S)).add
        ((b.mul_left (w 1 + w 2)).add ((shift_sum b).mul_left S2))
      convert this using 1
      · funext k; ring
      · ring
    · have a := cQ.sum hx
      rw [← eQ _ hx] at a
      rw [e0, mul_one]
      exact (a.mul_left C).congr_fun fun k => by ring
    · have p1 := k1 k hk; have p2 := k2 k hk; have p5 := k5 k (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have p3 := k3 (m + 1); have p4 := k4 (m + 2)
      rw [show m + 3 - 1 = m + 1 + 1 from rfl] at p1
      rw [show m + 2 + 1 = m + 3 from rfl] at p4
      change w 0 * A (m + 3) + S * A (m + 2) + ((w 1 + w 2) * B (m + 3) + S2 * B (m + 2)) ≤ C * A' (m + 3)
      rw [show m + 1 + 1 = m + 2 from rfl] at p1 p3
      have j1 := mul_le_mul_of_nonneg_left p1 hS
      have j2 := mul_le_mul_of_nonneg_left p2 (add_nonneg w1 w2)
      have j3 := mul_nonpos_of_nonneg_of_nonpos hS2 p3
      have hC : w 0 + 114 / 100 * S - (w 1 + w 2) / 2 ≤ C := by norm_num at cmax; linarith
      have j4 := mul_le_mul_of_nonneg_right hC p4.le
      have j5 := mul_le_mul_of_nonneg_left p5 cpos
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact mul_nonneg cpos (k6 (m + 2)).le
  have e12 : ∀ x, al 2 0 x f = al 1 0 x f := fun x => (e2 x).trans (e1 x).symm
  obtain rfl | rfl | rfl := n3 n
  · refine key 0 (s 1 + s 2) le_rfl s0 (add_nonneg s1 s2) fun x => ?_
    simp [Fal, Fin.sum_univ_three, u, e12]; ring
  · refine key (s 0) 0 s0 le_rfl le_rfl fun x => ?_
    simp [Fal, Fin.sum_univ_three, u, e12]; ring
  · refine key (s 0) 0 s0 le_rfl le_rfl fun x => ?_
    simp [Fal, Fin.sum_univ_three, u, e12]; ring

/-- "`cot α₁ = (t-XY) Z`" on the ray -/
theorem cot_al1 (h0 : 0 ≤ l) (h1 : l ≤ 3 / 5) (hv : |v| < 3 / 10) :
    cot (ang (tb l v) (xb v) (xb v)) = (tb l v - xb v * xb v) * Zb l v := by
  rw [cot_eq_cos_div_sin, cot_ang (b_dots h0 h1 hv), div_eq_mul_inv]; rfl

/-- "the increment and the two `x` derivatives at `0,1` satisfy `Δ > .1708`, `α̇₁(0) < .0838`,
`α̇₁(1) < .2994`", for `α₁|_{λ=.6}` on `B`; "Substitution gives `.042` in (17.1)." -/
theorem three_values : ∃ d0 d1 : ℝ,
    HasDerivAt (fun x => al 0 0 x 1) d0 0 ∧ HasDerivAt (fun x => al 0 0 x 1) d1 1 ∧
    0.1708 < al 0 0 1 1 - al 0 0 0 1 ∧ d0 < 0.0838 ∧ d1 < 0.2994 ∧
    d0 + d1 - 2 * (al 0 0 1 1 - al 0 0 0 1) < 0.042 ∧
    (0.0838 : ℝ) + 0.2994 - 2 * 0.1708 < 0.042 := by
  have t0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  have e : (fun x => al 0 0 x 1) = fun x =>
      ang (tb (3 / 5) (13 / 50 * x)) (xb (13 / 50 * x)) (xb (13 / 50 * x)) := funext fun x => by
    obtain ⟨a, b, c⟩ := rayB_dots 1 x
    change ang (lt 0 x 1) (lX 0 x) (lY x) = _
    rw [a, b, c]; norm_num
  have a0 := al1_dx (x := 0) t0 le_rfl (by simp)
  have a1 := al1_dx (x := 1) t0 le_rfl (by rw [mul_one, abs_of_pos] <;> norm_num)
  rw [← e] at a0 a1
  rw [mul_zero] at a0; rw [mul_one] at a1
  have v0 := dot0_lt; have v1 := dot1_lt; have dl := delta_gt
  have q1 := congrFun e 1; have q0 := congrFun e 0
  simp only [mul_one, mul_zero] at q1 q0
  rw [← q1, ← q0] at dl
  refine ⟨_, _, a0, a1, ?_, ?_, ?_, ?_, by norm_num⟩ <;> norm_num at v0 v1 dl ⊢ <;> linarith

/-- "In degree `n` replace `(λ/.6)^i` by `C(ℓ,i)/C(n,i)` in entry `ℓ`" -/
theorem bern_monomial {n i : ℕ} (hi : i ≤ n) (s : ℝ) :
    s ^ i = bernS (n := n) (fun e => ((e : ℕ).choose i : ℝ) / (n.choose i : ℝ)) s := by
  unfold bernS
  rw [Fin.sum_univ_eq_sum_range
    (fun e => (e.choose i : ℝ) / (n.choose i : ℝ) * (n.choose e * s ^ e * (1 - s) ^ (n - e))) (n + 1)]
  have c0 : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [← Finset.sum_subset (s₁ := (Finset.range (n - i + 1)).map (addLeftEmbedding i))]
  · rw [Finset.sum_map]
    have := add_pow s (1 - s) (n - i)
    rw [add_sub_cancel, one_pow] at this
    calc s ^ i = s ^ i * _ := (mul_one _).symm.trans (congrArg (s ^ i * ·) this)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm := Finset.mem_range.1 hm
        have h := Nat.choose_mul (n := n) (k := i + m) (s := i) (by omega)
        rw [show i + m - i = m by omega] at h
        have h' : (n.choose (i + m) : ℝ) * ((i + m).choose i : ℝ) = n.choose i * (n - i).choose m := by
          exact_mod_cast h
        simp only [addLeftEmbedding_apply]
        rw [show n - (i + m) = n - i - m by omega, pow_add]
        field_simp
        linear_combination (-(s ^ i * s ^ m * (1 - s) ^ (n - i - m))) * h'
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx; omega
  · intro x hx hx'
    have : x < i := by
      by_contra h
      apply hx'
      simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hx ⊢
      exact ⟨x - i, by omega, by omega⟩
    rw [Nat.choose_eq_zero_of_lt this]; simp

end KeplerHand.Ch17PrintedB
