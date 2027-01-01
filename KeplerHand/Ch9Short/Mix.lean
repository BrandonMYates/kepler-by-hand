module

public import Mathlib

/-! Chapter 9, Section 8, three short sides: the mixture of nodes, the two independent draws
and the table of pair values, checked in integers. Units of the weights are `10⁻⁴`. -/

@[expose] public section

namespace KeplerHand.Short
open Finset

/-- One face in one order of its corners. `N i j` is the short-side coefficient on side `i`
(opposite corner `i`) at endpoint `j`; `N i i = 0`. -/
structure Dat where
  c : ℤ
  w : Fin 3 → ℤ
  s : Fin 3 → ℤ
  g : Fin 3 → ℤ
  m : Fin 3 → ℤ
  P : Fin 3 → ℤ
  D : Fin 3 → ℤ
  N : Fin 3 → Fin 3 → ℤ

def Dat.perm (d : Dat) (σ : Equiv.Perm (Fin 3)) : Dat where
  c := d.c
  w := d.w ∘ σ
  s := d.s ∘ σ
  g := d.g ∘ σ
  m := d.m ∘ σ
  P := d.P ∘ σ
  D := d.D ∘ σ
  N := fun i j => d.N (σ i) (σ j)

/-- Price of the lift at corner `j`. -/
noncomputable def Dat.price (d : Dat) (x δ : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  d.s j * δ j + d.m j * max (δ j) 0 + d.P j - ∑ i, (d.N i j : ℝ) * x i
noncomputable def Dat.base (d : Dat) (x δ : Fin 3 → ℝ) : ℝ :=
  d.c + ∑ i, (d.w i * δ i - d.g i * max (δ i) 0 - d.D i * x i)
/-- The score when all three dots `.5 + xᵢ` are at least `.5`, in units of `10⁻⁴`. -/
noncomputable def Dat.score (d : Dat) (x u δ : Fin 3 → ℝ) : ℝ :=
  d.base x δ + ∑ j, d.price x δ j * u j

theorem Dat.price_perm (d : Dat) (σ : Equiv.Perm (Fin 3)) (x δ : Fin 3 → ℝ) (j) :
    (d.perm σ).price (x ∘ σ) (δ ∘ σ) j = d.price x δ (σ j) := by
  simp only [price, perm, Function.comp]
  rw [Equiv.sum_comp σ (fun i => (d.N i (σ j) : ℝ) * x i)]
theorem Dat.score_perm (d : Dat) (σ : Equiv.Perm (Fin 3)) (x u δ : Fin 3 → ℝ) :
    (d.perm σ).score (x ∘ σ) (u ∘ σ) (δ ∘ σ) = d.score x u δ := by
  simp only [score, price_perm, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun j => d.price x δ j * u j)]
  congr 1
  simp only [base, perm, Function.comp]
  rw [Equiv.sum_comp σ (fun i => (d.w i * δ i - d.g i * max (δ i) 0 - d.D i * x i : ℝ))]

/-- The quadratic `L + Q` of (S). -/
noncomputable def LQ (x y z : ℝ) : ℝ :=
  -x + (y + z) / 3 - 0.43 * x ^ 2 - x * (y + z) / 2 + 13 / 36 * (y + z) ^ 2
    - (7 / 18 + 0.143) * (y - z) ^ 2
theorem LQ_swap (x y z : ℝ) : LQ x z y = LQ x y z := by unfold LQ; ring

/-- (S′) -/
theorem LQ_ge {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.13) (hy : 0 ≤ y) (hy' : y ≤ 0.13)
    (hz : 0 ≤ z) (hz' : z ≤ 0.13) :
    -x + (y + z) / 3 - 0.13 * (0.93 * x + (1 / 36 + 0.143) * |y - z|) ≤ LQ x y z := by
  have h1 : |y - z| ≤ 0.13 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : (y - z) ^ 2 ≤ 0.13 * |y - z| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (y - z)]
  have h3 : x ^ 2 ≤ 0.13 * x := by nlinarith
  have h4 : 0 ≤ (0.13 - y) * (0.13 - z) := mul_nonneg (by linarith) (by linarith)
  have h5 : x * (y + z - 0.13) / 2 ≤ 13 / 36 * (4 * (y * z)) := by
    rcases le_total (y + z) 0.13 with h | h
    · nlinarith [mul_nonneg hy hz, mul_nonneg hx (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 h)]
  unfold LQ
  nlinarith

/-! ### Nodes: `O, D₀, D₁, D₂, S₀₁, S₁₀` -/

def xi : Fin 6 → Fin 3 → ℤ := ![![0,0,0], ![0,1,1], ![1,0,1], ![1,1,0], ![0,1,0], ![1,0,0]]
def ep : Fin 6 → Fin 3 → ℤ := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![1,0,0], ![0,1,0]]
def nx : Fin 3 → Fin 3 := ![1, 2, 0]
def lfun (x y z : ℤ) : ℤ := -39000 * x + 13000 * (y + z)
def Hnum (x y z x' y' z' : ℤ) : ℤ :=
  1690 * (-3870 * (x * x') - 2250 * (x * (y' + z') + (y + z) * x')
    + 3250 * ((y + z) * (y' + z')) - 4787 * ((y - z) * (y' - z')))
def hnum (x y z : ℤ) : ℤ := -1690 * (8370 * x + 1537 * |y - z|)
def lp (p : Fin 6) (i : Fin 3) : ℤ := lfun (xi p i) (xi p (nx i)) (xi p (nx (nx i)))
def hp (p : Fin 6) (i : Fin 3) : ℤ := hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i))) / 9000
def Hp (p q : Fin 6) (i : Fin 3) : ℤ :=
  Hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i))) (xi q i) (xi q (nx i)) (xi q (nx (nx i))) / 9000
def Ap (p q : Fin 6) (i : Fin 3) : ℤ := lp p i + lp q i + 6 * Hp p q i
def Bp (p q : Fin 6) (i : Fin 3) : ℤ :=
  ep p i * (lp q i + 3 * hp q i) + ep q i * (lp p i + 3 * hp p i)

def Dat.V (d : Dat) (i : Fin 3) (A B : ℤ) : ℤ :=
  100 * (d.w i - d.g i) * A + (100 * d.g i - 26 * d.m i) * min A 0 + 26 * d.s i * B
    + 26 * d.m i * min A B
def Dat.J (d : Dat) (p q : Fin 6) : ℤ :=
  10000 * d.c + ∑ i, (1300 * d.P i * (ep p i + ep q i) - 650 * d.D i * (xi p i + xi q i))
    - 169 * ∑ i, ∑ j, d.N i j * (ep p j * xi q i + ep q j * xi p i)

/-- the sum of the three `Vᵢ` -/
def Dat.sV (d : Dat) (p q : Fin 6) : ℤ := ∑ i, d.V i (Ap p q i) (Bp p q i)
/-- the pair value `J + √2 ∑ Vᵢ / 600000`, scaled by `χ = 300 √2` and by `10⁹`, is nonnegative -/
def Dat.PairOK (d : Dat) (p q : Fin 6) : Prop := (0 : ℝ) ≤ (3000 * d.J p q : ℤ) * √2 + d.sV p q
def Dat.signOK (d : Dat) : Bool := decide (∀ i, 0 ≤ d.g i ∧ d.g i ≤ d.w i ∧ 0 ≤ d.s i ∧
  0 ≤ d.m i ∧ 26 * d.m i ≤ 100 * d.g i)
/-- the signs, and all pair values of the six nodes -/
def Dat.Good (d : Dat) : Prop := d.signOK = true ∧ ∀ p q, d.PairOK p q

section draws
variable (μ : Fin 6 → ℝ)

theorem dbl (F G : Fin 6 → ℝ) :
    ∑ p, ∑ q, μ p * μ q * (F p * G q) = (∑ p, μ p * F p) * (∑ p, μ p * G p) := by
  rw [Finset.sum_mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem dbl_add (F G : Fin 6 → Fin 6 → ℝ) :
    ∑ p, ∑ q, μ p * μ q * (F p q + G p q)
      = ∑ p, ∑ q, μ p * μ q * F p q + ∑ p, ∑ q, μ p * μ q * G p q := by
  simp only [mul_add, sum_add_distrib]
theorem dbl_smul (a : ℝ) (F : Fin 6 → Fin 6 → ℝ) :
    ∑ p, ∑ q, μ p * μ q * (a * F p q) = a * ∑ p, ∑ q, μ p * μ q * F p q := by
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
theorem dbl_mono (h0 : ∀ p, 0 ≤ μ p) {F G : Fin 6 → Fin 6 → ℝ} (h : ∀ p q, F p q ≤ G p q) :
    ∑ p, ∑ q, μ p * μ q * F p q ≤ ∑ p, ∑ q, μ p * μ q * G p q :=
  sum_le_sum fun p _ => sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (h p q) (mul_nonneg (h0 p) (h0 q))

/-- mean of the pair values -/
noncomputable def E2 (F : Fin 6 → Fin 6 → ℝ) : ℝ := ∑ p, ∑ q, μ p * μ q * F p q
noncomputable def E1 (F : Fin 6 → ℝ) : ℝ := ∑ p, μ p * F p

theorem E2_lin (h1 : ∑ p, μ p = 1) (F : Fin 6 → ℝ) :
    E2 μ (fun p q => F p + F q) = 2 * E1 μ F := by
  have a := dbl μ F (fun _ => 1)
  have b := dbl μ (fun _ => 1) F
  simp only [mul_one, one_mul, h1] at a b
  unfold E2 E1
  rw [dbl_add, a, b]; ring

theorem meanA (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1) (i : Fin 3) (x : Fin 3 → ℝ)
    (hx : ∀ i, x i = 0.13 * E1 μ (fun p => (xi p i : ℝ))) :
    E2 μ (fun p q => (Ap p q i : ℝ)) ≤ 600000 * LQ (x i) (x (nx i)) (x (nx (nx i))) := by
  set X : Fin 6 → ℝ := fun p => (xi p i : ℝ) with hX
  set Y : Fin 6 → ℝ := fun p => (xi p (nx i) : ℝ) with hY
  set Z : Fin 6 → ℝ := fun p => (xi p (nx (nx i)) : ℝ) with hZ
  have hF : ∀ p q, (Ap p q i : ℝ) ≤ ((-39000 * X p + 13000 * (Y p + Z p))
      + (-39000 * X q + 13000 * (Y q + Z q)))
      + (1690 * 6 / 9000) * (((-3870) * (X p * X q) + (-2250) * (X p * (Y q + Z q) + (Y p + Z p) * X q))
        + (3250 * ((Y p + Z p) * (Y q + Z q)) + (-4787) * ((Y p - Z p) * (Y q - Z q)))) := by
    intro p q
    have h := Int.ediv_mul_le (Hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i))) (xi q i)
      (xi q (nx i)) (xi q (nx (nx i)))) (b := 9000) (by norm_num)
    have h' : (Hp p q i : ℝ) * 9000 ≤ (Hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i))) (xi q i)
      (xi q (nx i)) (xi q (nx (nx i))) : ℤ) := by exact_mod_cast h
    simp only [Hnum] at h'
    push_cast at h'
    simp only [Ap, lp, lfun, hX, hY, hZ]
    push_cast
    linarith
  refine (dbl_mono μ h0 hF).trans (le_of_eq ?_)
  have e1 := E2_lin μ h1 (fun p => -39000 * X p + 13000 * (Y p + Z p))
  unfold E2 at e1
  rw [dbl_add, e1, dbl_smul, dbl_add, dbl_add, dbl_smul, dbl_smul, dbl_add, dbl_add, dbl_smul, dbl_smul,
    dbl, dbl μ X (fun q => Y q + Z q), dbl μ (fun q => Y q + Z q) X,
    dbl μ (fun q => Y q + Z q) (fun q => Y q + Z q), dbl μ (fun q => Y q - Z q) (fun q => Y q - Z q)]
  have a1 : E1 μ (fun p => -39000 * X p + 13000 * (Y p + Z p))
      = -39000 * E1 μ X + 13000 * (E1 μ Y + E1 μ Z) := by
    simp only [E1, Fin.sum_univ_six]; ring
  have a2 : ∑ p, μ p * (Y p + Z p) = E1 μ Y + E1 μ Z := by
    simp only [E1, Fin.sum_univ_six]; ring
  have a3 : ∑ p, μ p * (Y p - Z p) = E1 μ Y - E1 μ Z := by
    simp only [E1, Fin.sum_univ_six]; ring
  have a4 : ∑ p, μ p * X p = E1 μ X := rfl
  rw [a1, a2, a3, a4, hx i, hx (nx i), hx (nx (nx i))]
  unfold LQ
  ring

theorem meanB (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1) (i : Fin 3) (x : Fin 3 → ℝ)
    (hx : ∀ i, x i = 0.13 * E1 μ (fun p => (xi p i : ℝ)))
    (hr : ∀ i, 0 ≤ x i ∧ x i ≤ 0.13) :
    E2 μ (fun p q => (Bp p q i : ℝ)) ≤
      600000 * (E1 μ (fun p => (ep p i : ℝ)) * LQ (x i) (x (nx i)) (x (nx (nx i)))) := by
  set X : Fin 6 → ℝ := fun p => (xi p i : ℝ) with hX
  set Y : Fin 6 → ℝ := fun p => (xi p (nx i) : ℝ) with hY
  set Z : Fin 6 → ℝ := fun p => (xi p (nx (nx i)) : ℝ) with hZ
  set F : Fin 6 → ℝ := fun p => ((lp p i + 3 * hp p i : ℤ) : ℝ) with hFd
  have e : E2 μ (fun p q => (Bp p q i : ℝ)) = 2 * (E1 μ (fun p => (ep p i : ℝ)) * E1 μ F) := by
    have a := dbl μ (fun p => (ep p i : ℝ)) F
    have b := dbl μ F (fun p => (ep p i : ℝ))
    have : (fun p q => (Bp p q i : ℝ)) = fun p q => (ep p i : ℝ) * F q + F p * ep q i := by
      funext p q; simp only [Bp, hFd]; push_cast; ring
    rw [this]; unfold E2 E1; rw [dbl_add, a, b]; ring
  have he : 0 ≤ E1 μ (fun p => (ep p i : ℝ)) := by
    refine sum_nonneg fun p _ => mul_nonneg (h0 p) ?_
    have : ∀ p i, 0 ≤ ep p i := by decide
    exact Int.cast_nonneg (this p i)
  have hF : ∀ p, F p ≤ -39000 * X p + 13000 * (Y p + Z p)
      - 5070 * (0.93 * X p + 1537 / 9000 * |Y p - Z p|) := by
    intro p
    have h := Int.ediv_mul_le (hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i)))) (b := 9000)
      (by norm_num)
    have h' : (hp p i : ℝ) * 9000 ≤ (hnum (xi p i) (xi p (nx i)) (xi p (nx (nx i))) : ℤ) := by
      exact_mod_cast h
    simp only [hnum] at h'
    push_cast at h'
    simp only [hFd, lp, lfun, hX, hY, hZ]
    push_cast
    linarith
  have hs : E1 μ F ≤ -39000 * E1 μ X + 13000 * (E1 μ Y + E1 μ Z)
      - 5070 * (0.93 * E1 μ X + 1537 / 9000 * E1 μ (fun p => |Y p - Z p|)) := by
    refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hF p) (h0 p)).trans (le_of_eq ?_)
    simp only [E1, Fin.sum_univ_six]; ring
  have ha : |E1 μ Y - E1 μ Z| ≤ E1 μ (fun p => |Y p - Z p|) := by
    have : E1 μ Y - E1 μ Z = ∑ p, μ p * (Y p - Z p) := by
      simp only [E1, Fin.sum_univ_six]; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun p _ => ?_))
    rw [abs_mul, abs_of_nonneg (h0 p)]
  have hq := LQ_ge (hr i).1 (hr i).2 (hr (nx i)).1 (hr (nx i)).2 (hr (nx (nx i))).1
    (hr (nx (nx i))).2
  have hab : |x (nx i) - x (nx (nx i))| = 0.13 * |E1 μ Y - E1 μ Z| := by
    rw [hx (nx i), hx (nx (nx i)), ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.13)]
  rw [hab] at hq
  have hf : E1 μ F ≤ 300000 * LQ (x i) (x (nx i)) (x (nx (nx i))) := by
    have e1 : x i = 0.13 * E1 μ X := hx i
    have e2 : x (nx i) = 0.13 * E1 μ Y := hx _
    have e3 : x (nx (nx i)) = 0.13 * E1 μ Z := hx _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
    rw [e1, e2, e3]
    linarith
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hf he]

theorem E2_min_le (h0 : ∀ p, 0 ≤ μ p) (F G : Fin 6 → Fin 6 → ℝ) :
    E2 μ (fun p q => min (F p q) (G p q)) ≤ min (E2 μ F) (E2 μ G) :=
  le_min (dbl_mono μ h0 fun _ _ => min_le_left _ _) (dbl_mono μ h0 fun _ _ => min_le_right _ _)

theorem corner (h0 : ∀ p, 0 ≤ μ p) (A B : Fin 6 → Fin 6 → ℤ) (w s g m : ℤ)
    (hg : 0 ≤ g) (hgw : g ≤ w) (hs : 0 ≤ s) (hm : 0 ≤ m) (hmg : 26 * m ≤ 100 * g)
    {k δ v : ℝ} (hk : 0 ≤ k) (hv1 : v ≤ 1)
    (hA : k * E2 μ (fun p q => (A p q : ℝ)) ≤ δ) (hB : k * E2 μ (fun p q => (B p q : ℝ)) ≤ v * δ) :
    k / 100 * E2 μ (fun p q => ((100 * (w - g) * A p q + (100 * g - 26 * m) * min (A p q) 0
      + 26 * s * B p q + 26 * m * min (A p q) (B p q) : ℤ) : ℝ)) ≤
    (w + s * (0.26 * v)) * δ - (g - m * (0.26 * v)) * max δ 0 := by
  set a := E2 μ (fun p q => (A p q : ℝ))
  set b := E2 μ (fun p q => (B p q : ℝ))
  set n := E2 μ (fun p q => min (A p q : ℝ) 0)
  set l := E2 μ (fun p q => min (A p q : ℝ) (B p q))
  have hn : n ≤ min a 0 := by
    refine (E2_min_le μ h0 _ (fun _ _ => 0)).trans (le_of_eq ?_)
    simp [E2, a]
  have hl : l ≤ min a b := E2_min_le μ h0 _ _
  have e : E2 μ (fun p q => ((100 * (w - g) * A p q + (100 * g - 26 * m) * min (A p q) 0
      + 26 * s * B p q + 26 * m * min (A p q) (B p q) : ℤ) : ℝ))
      = 100 * (w - g) * a + (100 * g - 26 * m) * n + 26 * s * b + 26 * m * l := by
    push_cast
    simp only [E2, a, b, n, l]
    rw [dbl_add, dbl_add, dbl_add, dbl_smul, dbl_smul, dbl_smul, dbl_smul]
  rw [e]
  have hg' : (0:ℝ) ≤ g := by exact_mod_cast hg
  have hgw' : (0:ℝ) ≤ w - g := by have : (g:ℝ) ≤ w := by exact_mod_cast hgw
                                  linarith
  have hs' : (0:ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
  have hmg' : (0:ℝ) ≤ 100 * g - 26 * m := by
    have : (26 * m : ℝ) ≤ 100 * g := by exact_mod_cast hmg
    linarith
  have c1 : k * n ≤ min δ 0 := le_min
    ((mul_le_mul_of_nonneg_left (hn.trans (min_le_left _ _)) hk).trans hA)
    (by have := mul_le_mul_of_nonneg_left (hn.trans (min_le_right _ _)) hk; simpa using this)
  have c2 : k * l ≤ min δ (v * δ) := le_min
    ((mul_le_mul_of_nonneg_left (hl.trans (min_le_left _ _)) hk).trans hA)
    ((mul_le_mul_of_nonneg_left (hl.trans (min_le_right _ _)) hk).trans hB)
  have key : (w + s * (0.26 * v)) * δ - (g - m * (0.26 * v)) * max δ 0
      = (w - g) * δ + (100 * g - 26 * m) / 100 * min δ 0 + 26 / 100 * s * (v * δ)
        + 26 / 100 * m * min δ (v * δ) := by
    rcases le_total 0 δ with h | h
    · rw [max_eq_left h, min_eq_right h, min_eq_right (by nlinarith)]; ring
    · rw [max_eq_right h, min_eq_left h, min_eq_left (by nlinarith)]; ring
  rw [key]
  have d1 := mul_le_mul_of_nonneg_left hA hgw'
  have d2 := mul_le_mul_of_nonneg_left c1 hmg'
  have d3 := mul_le_mul_of_nonneg_left hB hs'
  have d4 := mul_le_mul_of_nonneg_left c2 hm'
  linarith

theorem sqrt2_lo : (1.41421356237309 : ℝ) ≤ √2 := by
  apply Real.le_sqrt_of_sq_le; norm_num
theorem sqrt2_hi : √2 ≤ (1.41421356237310 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem mean_J (d : Dat) (h1 : ∑ p, μ p = 1) (x u : Fin 3 → ℝ)
    (hx : ∀ i, x i = 0.13 * E1 μ (fun p => (xi p i : ℝ)))
    (hu : ∀ i, u i = 0.26 * E1 μ (fun p => (ep p i : ℝ))) :
    E2 μ (fun p q => (d.J p q : ℝ)) =
      10000 * (d.c + ∑ i, (d.P i * u i - d.D i * x i) - ∑ i, ∑ j, d.N i j * (u j * x i)) := by
  have a : ∀ f : Fin 6 → ℝ, E2 μ (fun p q => f p + f q) = 2 * E1 μ f := E2_lin μ h1
  have b : ∀ i j, E2 μ (fun p q => (ep p j : ℝ) * xi q i + ep q j * xi p i)
      = 2 * (E1 μ (fun p => (ep p j : ℝ)) * E1 μ (fun p => (xi p i : ℝ))) := by
    intro i j
    have h := dbl μ (fun p => (ep p j : ℝ)) (fun p => (xi p i : ℝ))
    have h' := dbl μ (fun p => (xi p i : ℝ)) (fun p => (ep p j : ℝ))
    have : (fun p q : Fin 6 => (ep p j : ℝ) * xi q i + ep q j * xi p i)
        = fun p q => (ep p j : ℝ) * xi q i + xi p i * ep q j := by funext p q; ring
    rw [this]; unfold E2 E1; rw [dbl_add, h, h']; ring
  have c : E2 μ (fun _ _ => (1:ℝ)) = 1 := by
    have := dbl μ (fun _ => 1) (fun _ => 1)
    simp only [mul_one, h1] at this
    simpa [E2] using this
  have e : (fun p q => (d.J p q : ℝ)) = fun p q => (10000 * d.c) * (1:ℝ)
      + (((1300 * d.P 0) * ((ep p 0 : ℝ) + ep q 0) + (-650 * d.D 0) * ((xi p 0 : ℝ) + xi q 0))
      + (((1300 * d.P 1) * ((ep p 1 : ℝ) + ep q 1) + (-650 * d.D 1) * ((xi p 1 : ℝ) + xi q 1))
      + (((1300 * d.P 2) * ((ep p 2 : ℝ) + ep q 2) + (-650 * d.D 2) * ((xi p 2 : ℝ) + xi q 2))
      + (-169) * ((((d.N 0 0) * ((ep p 0 : ℝ) * xi q 0 + ep q 0 * xi p 0)
        + (d.N 0 1) * ((ep p 1 : ℝ) * xi q 0 + ep q 1 * xi p 0))
        + (d.N 0 2) * ((ep p 2 : ℝ) * xi q 0 + ep q 2 * xi p 0))
        + ((((d.N 1 0) * ((ep p 0 : ℝ) * xi q 1 + ep q 0 * xi p 1)
        + (d.N 1 1) * ((ep p 1 : ℝ) * xi q 1 + ep q 1 * xi p 1))
        + (d.N 1 2) * ((ep p 2 : ℝ) * xi q 1 + ep q 2 * xi p 1))
        + (((d.N 2 0) * ((ep p 0 : ℝ) * xi q 2 + ep q 0 * xi p 2)
        + (d.N 2 1) * ((ep p 1 : ℝ) * xi q 2 + ep q 1 * xi p 2))
        + (d.N 2 2) * ((ep p 2 : ℝ) * xi q 2 + ep q 2 * xi p 2))))))) := by
    funext p q
    simp only [Dat.J, Fin.sum_univ_three]; push_cast; ring
  have ladd : ∀ F G : Fin 6 → Fin 6 → ℝ, E2 μ (fun p q => F p q + G p q) = E2 μ F + E2 μ G :=
    dbl_add μ
  have lsm : ∀ (t : ℝ) (F : Fin 6 → Fin 6 → ℝ), E2 μ (fun p q => t * F p q) = t * E2 μ F :=
    dbl_smul μ
  rw [e]
  have a1 := fun i => a (fun p => (ep p i : ℝ))
  have a2 := fun i => a (fun p => (xi p i : ℝ))
  simp only [ladd] at a1 a2 b
  simp only [ladd, lsm, c]
  simp only [Fin.sum_univ_three, hx, hu]
  linear_combination 1300 * d.P 0 * a1 0 + 1300 * d.P 1 * a1 1 + 1300 * d.P 2 * a1 2
    - 650 * d.D 0 * a2 0 - 650 * d.D 1 * a2 1 - 650 * d.D 2 * a2 2
    - 169 * (d.N 0 0 * b 0 0 + d.N 0 1 * b 0 1 + d.N 0 2 * b 0 2
      + d.N 1 0 * b 1 0 + d.N 1 1 * b 1 1 + d.N 1 2 * b 1 2
      + d.N 2 0 * b 2 0 + d.N 2 1 * b 2 1 + d.N 2 2 * b 2 2)

theorem score_ge_of_mass (d : Dat) (hd : d.Good) (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1)
    (x u δ : Fin 3 → ℝ)
    (hx : ∀ i, x i = 0.13 * E1 μ (fun p => (xi p i : ℝ)))
    (hu : ∀ i, u i = 0.26 * E1 μ (fun p => (ep p i : ℝ)))
    (hδ : ∀ i, √2 * LQ (x i) (x (nx i)) (x (nx (nx i))) ≤ δ i) : 0 ≤ d.score x u δ := by
  obtain ⟨hs, hp⟩ := hd
  have hs := of_decide_eq_true hs
  have mle : ∀ (f : Fin 6 → ℤ), (∀ p, 0 ≤ f p ∧ f p ≤ 1) →
      0 ≤ E1 μ (fun p => (f p : ℝ)) ∧ E1 μ (fun p => (f p : ℝ)) ≤ 1 := by
    intro f hf
    constructor
    · exact sum_nonneg fun p _ => mul_nonneg (h0 p) (Int.cast_nonneg (hf p).1)
    · rw [← h1]
      refine sum_le_sum fun p _ => ?_
      have : (f p : ℝ) ≤ 1 := by exact_mod_cast (hf p).2
      nlinarith [h0 p]
  have hr : ∀ i, 0 ≤ x i ∧ x i ≤ 0.13 := by
    intro i
    have := mle (fun p => xi p i) (by revert i; decide)
    rw [hx i]; constructor <;> linarith [this.1, this.2]
  have hv := fun i => mle (fun p => ep p i) (by revert i; decide)
  have hk : 0 ≤ √2 / 600000 := by positivity
  have cor : ∀ i, √2 / 600000 / 100 * E2 μ (fun p q => (d.V i (Ap p q i) (Bp p q i) : ℝ)) ≤
      (d.w i + d.s i * u i) * δ i - (d.g i - d.m i * u i) * max (δ i) 0 := by
    intro i
    obtain ⟨a1, a2, a3, a4, a5⟩ := hs i
    rw [hu i]
    refine corner μ h0 (fun p q => Ap p q i) (fun p q => Bp p q i) _ _ _ _ a1 a2 a3 a4 a5 hk
      (hv i).2 ?_ ?_
    · have := mul_le_mul_of_nonneg_left (meanA μ h0 h1 i x hx) hk
      refine this.trans (le_trans (le_of_eq ?_) (hδ i)); ring
    · have := mul_le_mul_of_nonneg_left (meanB μ h0 h1 i x hx hr) hk
      refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hδ i) (hv i).1)); ring
  have tot : 0 ≤ E2 μ (fun p q => 6000 * (d.J p q : ℝ)
      + √2 * ((d.V 0 (Ap p q 0) (Bp p q 0) : ℝ) + ((d.V 1 (Ap p q 1) (Bp p q 1) : ℝ)
        + (d.V 2 (Ap p q 2) (Bp p q 2) : ℝ)))) := by
    refine sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (mul_nonneg (h0 p) (h0 q)) ?_
    have h := hp p q
    unfold Dat.PairOK Dat.sV at h
    rw [Fin.sum_univ_three] at h
    push_cast at h
    have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h' := mul_nonneg h (Real.sqrt_nonneg 2)
    refine h'.trans (le_of_eq ?_)
    linear_combination (3000 * d.J p q : ℝ) * s2
  have tot' : 0 ≤ 6000 * E2 μ (fun p q => (d.J p q : ℝ))
      + √2 * (E2 μ (fun p q => (d.V 0 (Ap p q 0) (Bp p q 0) : ℝ))
        + (E2 μ (fun p q => (d.V 1 (Ap p q 1) (Bp p q 1) : ℝ))
        + E2 μ (fun p q => (d.V 2 (Ap p q 2) (Bp p q 2) : ℝ)))) := by
    refine tot.trans (le_of_eq ?_)
    unfold E2
    rw [dbl_add, dbl_smul, dbl_smul, dbl_add, dbl_add]
  rw [mean_J μ d h1 x u hx hu] at tot'
  have c0 := cor 0
  have c1 := cor 1
  have c2 := cor 2
  simp only [Dat.score, Dat.base, Dat.price, Fin.sum_univ_three] at tot' ⊢
  nlinarith
end draws

end KeplerHand.Short
