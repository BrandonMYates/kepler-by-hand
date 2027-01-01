module

public import KeplerHand.Contracts.Ch13
public import KeplerHand.Contracts.MixedSquare
public import KeplerHand.Contracts.Numerics

/-! Chapter 15 (the outer square): the part of the proof that is independent of the seven faces.
Vertices are numbered so that the lifts are `(u,0,0)`; the dots are `K-s`, `K-r`, `(1+u)/2`. -/

@[expose] public section

namespace KeplerHand
namespace OuterSq

/-- The numbers of one ordered face which enter the outer square. `N` is `N₃₁`. -/
structure SqP (F : Type*) where
  c : F
  P : F
  w1 : F
  w2 : F
  w3 : F
  s1 : F
  g1 : F
  g2 : F
  m1 : F
  A1 : F
  A2 : F
  D1 : F
  D2 : F
  D3 : F
  E1 : F
  E2 : F
  H1 : F
  H2 : F
  L2 : F
  N : F
  s2 : F

/-- `R_*`: the score (3) with the first two credits replaced by `G` and the third by zero. -/
noncomputable def Rstar (p : SqP ℝ) (u s r : ℝ) : ℝ :=
  p.c + p.P*u - Astar*(p.w1+p.s1*u+p.w2+p.w3) - Ggap*(p.g1+p.g2-p.m1*u)
    + MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 u s r
    + p.D1*(s+5/54) + p.E1*s + p.H1*s^2 + (p.D2+p.L2*u)*(r+5/54) + p.E2*r + p.H2*r^2
    - p.D3*u/2 - p.N*u^2/2

section Numbers
variable {F : Type*} [Field F] [LinearOrder F]
def pos (x : F) : F := max x 0
/-- `m = K + .207` -/
def mm : F := 11/27 + 207/1000
def hh : F := 26/100
def Gp : F := 128388220476/1000000000000

/-- `Q_u` from the bounds `b₁, b₃` on the starting angles. -/
def Q (p : SqP F) (b1 b3 u : F) : F :=
  p.c + p.P*u + (p.w1+p.s1*u+p.w2)*b1 + p.w3*b3 - Gp*(p.g1+p.g2-p.m1*u)
    + 5/54*(p.D1+p.D2+p.L2*u) - u*p.D3/2 - p.N/2*u^2

/-- an axis: `X_{i1}, X_{i2}` from `S,H` and the weighted rows -/
def Xone (S L U V : F) : F := mm/2*(S + L - 36/100*(8/10*pos U + 2/10*max V (pos U/6)))
def Xtwo (S H E U V : F) : F := mm*(S + mm*H + E - 16/100*pos (12/10*V - 2/10*U))
def pick (x y : F) : ℕ → F
  | 0 => 0
  | 1 => x
  | _ => y

/-- the affine function `B(s,r,u)` at an endpoint; `W₁=w₁+s₁u`, `T=(1+u)/2` -/
def LL (p : SqP F) (u : F) : F :=
  (p.w2 - (1+u)/2*(p.w1+p.s1*u))/((1-u)/2) - 62/1000*pos (p.w2 + p.s2 - p.w1)
def NN (p : SqP F) (u : F) : F :=
  (p.w1+p.s1*u - (1+u)/2*p.w2)/((1-u)/2) - 62/1000*pos (p.w1 + p.s1 - p.w2)
def CC (p : SqP F) (u : F) : F := (1+(1+u)/2)*p.w3 - 11/27*(p.w1+p.s1*u+p.w2)
def Bsq (p : SqP F) (J I u s r : F) : F :=
  85/100*(CC p u + (LL p u*s + NN p u*r)/2)
    + 95/100*min 0 (CC p u - mm*(pos (-LL p u) + pos (-NN p u)))
    - p.A1*s*(J-I*r) - p.A2*r*(J-I*s)

/-! The parts of `Z_{pq}(u)`: `Q_u`, `X_{1p}`, `X_{2q}`, `M_{pq}`, at `u = 0` and `u = h`. -/
def Q0 (p : SqP F) : F :=
  Q p (7933/100000) (-7223/100000) 0
def X1_0 (p : SqP F) (i : ℕ) : F :=
  pick (Xone (p.D1+p.E1)
        ((1308*p.w1-525*p.w2-320*p.w3)/1000)
        ((145*p.w1-111*p.w2-51*p.w3+602*p.A1)/1000) ((163*p.w1-151*p.w2-115*p.w3+426*p.A1)/1000))
      (Xtwo (p.D1+p.E1) p.H1 ((1312*p.w1-630*p.w2-490*p.w3+83*p.A1)/1000)
        ((145*p.w1-111*p.w2-51*p.w3+602*p.A1)/1000) ((163*p.w1-151*p.w2-115*p.w3+426*p.A1)/1000)) i
def X2_0 (p : SqP F) (j : ℕ) : F :=
  pick (Xone (p.D2+p.E2)
        ((1308*p.w2-525*p.w1-320*p.w3)/1000)
        ((145*p.w2-111*p.w1-51*p.w3+602*p.A2)/1000) ((163*p.w2-151*p.w1-115*p.w3+426*p.A2)/1000))
      (Xtwo (p.D2+p.E2) p.H2 ((1312*p.w2-630*p.w1-490*p.w3+83*p.A2)/1000)
        ((145*p.w2-111*p.w1-51*p.w3+602*p.A2)/1000) ((163*p.w2-151*p.w1-115*p.w3+426*p.A2)/1000)) j
def M_0 (p : SqP F) (i j : ℕ) : F :=
  mm^2*(i*j)/4*Bsq p (130/100) (65/100) 0 (mm*(i-1)) (mm*(j-1))
def Qh (p : SqP F) : F :=
  Q p (12565/100000) (-25017/100000) hh
def X1_h (p : SqP F) (i : ℕ) : F :=
  pick (Xone (p.D1+p.E1)
        ((1442*(p.w1+p.s1*hh)-803*p.w2-261*p.w3)/1000)
        ((205*(p.w1+p.s1*hh)-204*p.w2-37*p.w3+653*p.A1)/1000) ((290*(p.w1+p.s1*hh)-284*p.w2-172*p.w3+467*p.A1)/1000))
      (Xtwo (p.D1+p.E1) p.H1 ((1508*(p.w1+p.s1*hh)-932*p.w2-548*p.w3+206*p.A1)/1000)
        ((205*(p.w1+p.s1*hh)-204*p.w2-37*p.w3+653*p.A1)/1000) ((290*(p.w1+p.s1*hh)-284*p.w2-172*p.w3+467*p.A1)/1000)) i
def X2_h (p : SqP F) (j : ℕ) : F :=
  pick (Xone (p.D2+p.E2+p.L2*hh)
        ((1442*p.w2-803*(p.w1+p.s1*hh)-261*p.w3)/1000)
        ((205*p.w2-204*(p.w1+p.s1*hh)-37*p.w3+653*p.A2)/1000) ((290*p.w2-284*(p.w1+p.s1*hh)-172*p.w3+467*p.A2)/1000))
      (Xtwo (p.D2+p.E2+p.L2*hh) p.H2 ((1508*p.w2-932*(p.w1+p.s1*hh)-548*p.w3+206*p.A2)/1000)
        ((205*p.w2-204*(p.w1+p.s1*hh)-37*p.w3+653*p.A2)/1000) ((290*p.w2-284*(p.w1+p.s1*hh)-172*p.w3+467*p.A2)/1000)) j
def M_h (p : SqP F) (i j : ℕ) : F :=
  mm^2*(i*j)/4*Bsq p (166/100) (86/100) hh (mm*(i-1)) (mm*(j-1))
/-- `Z_{pq}` at `u=0`. -/
def Z0 (p : SqP F) (i j : ℕ) : F := Q0 p + X1_0 p i + X2_0 p j + M_0 p i j
/-- `Z_{pq}` at `u=h`. -/
def Zh (p : SqP F) (i j : ℕ) : F := Qh p + X1_h p i + X2_h p j + M_h p i j

def cost1 (p : SqP F) : F := (80*p.w1-20*p.w2+2*p.w3+24*p.A1+72*p.s1)/1000
def cost2 (p : SqP F) : F := (80*p.w2-20*p.w1+2*p.w3+24*p.A2-50*p.s1)/1000
/-- the cost `e_{pq}` of the lift -/
def ee (p : SqP F) (i j : ℕ) : F :=
  -hh^2*p.N/2 + 14/1000*p.s1 + 2/1000*(p.w1+p.w2) - 6/1000*p.w3
    + mm/2*(i*cost1 p + j*cost2 p)

/-- everything about the numbers that the proof uses -/
def Good (p : SqP F) : Prop :=
  (0 ≤ p.w1 ∧ 0 ≤ p.w2 ∧ 0 ≤ p.w3 ∧ 0 ≤ p.s1 ∧ 0 ≤ p.A1 ∧ 0 ≤ p.A2 ∧ 0 ≤ p.g1 + p.g2 - p.m1*hh
    ∧ 0 ≤ p.g1 + p.g2 ∧ 0 ≤ p.s2) ∧
  ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3, 0 ≤ Z0 p i j ∧ 0 ≤ Zh p i j ∧
    ee p i j ≤ Z0 p i j + Zh p i j + 2*min (Z0 p i j) (Zh p i j)
end Numbers

/-! ### Scalar lemmas -/

/-- the binomial bound for one axis -/
theorem axis_scalar (S H L E U V x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2*x*(1-x)*Xone S L U V + x^2*Xtwo S H E U V ≤
      mm*x*(S + mm*x*H + ((1-x)*L + x*E - x*(1-x)*((1-x)*U+x*V))) := by
  unfold Xone Xtwo
  set q : ℝ := pos U with hq
  set v : ℝ := max V (q/6) with hv
  have q0 : 0 ≤ q := le_max_right _ _
  have qU : U ≤ q := le_max_left _ _
  have vV : V ≤ v := le_max_left _ _
  have vq : q/6 ≤ v := le_max_right _ _
  set d : ℝ := pos (12/10*V - 2/10*U) with hd
  have d0 : 0 ≤ d := le_max_right _ _
  have dV : 12/10*V - 2/10*U ≤ d := le_max_left _ _
  have dv : 12/10*v - 2/10*q ≤ d := by
    rcases max_cases V (q/6) with h | h
    · rw [hv, h.1]; linarith
    · rw [hv, h.1]; linarith
  have key : x*(1-x)*((1-x)*U+x*V) ≤ (1-x)*(36/100*(8/10*q+2/10*v)) + x*(16/100*d) := by
    have e1 : x*(1-x)*((1-x)*U+x*V) ≤ x*(1-x)*((1-x)*q+x*v) := by
      have : 0 ≤ x*(1-x) := by nlinarith
      apply mul_le_mul_of_nonneg_left _ this; nlinarith
    have e2 : 0 ≤ (x-6/10)^2*((8/10*q+2/10*v)*(1-x)+(12/10*v-2/10*q)*x) := by
      have : 0 ≤ (8/10*q+2/10*v)*(1-x) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ (12/10*v-2/10*q)*x := mul_nonneg (by linarith) h0
      positivity
    have e3 : x*(12/10*v-2/10*q) ≤ x*d := mul_le_mul_of_nonneg_left dv h0
    nlinarith
  have hm : (0:ℝ) ≤ mm*x := mul_nonneg (by unfold mm; norm_num) h0
  nlinarith [mul_le_mul_of_nonneg_left key hm]

/-- "A two-draw inequality": the identity which completes the square. -/
theorem two_draw_identity (a b e l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1-l)*a + l*b - l*(1-l)*e =
      ((1-l)*Real.sqrt a - l*Real.sqrt b)^2 + l*(1-l)*(a + b + 2*Real.sqrt (a*b) - e) := by
  rw [Real.sqrt_mul ha]
  linear_combination (-(1-l)^2)*Real.sq_sqrt ha - l^2*Real.sq_sqrt hb

theorem min_le_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a*b) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

/-- The boxed test `J + 2 min(a,b) ≥ 0`, `J = a + b - e`. -/
theorem two_draw (a b e l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h : e ≤ a + b + 2*min a b) : 0 ≤ (1-l)*a + l*b - l*(1-l)*e := by
  rw [two_draw_identity a b e l ha hb]
  have := min_le_sqrt a b ha hb
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg l0 (by linarith)) (by linarith))

theorem mm_eq : (mm : ℝ) = MixedSquare.mm := by unfold mm MixedSquare.mm; norm_num
theorem mm_eq' : (mm : ℝ) = axm := by unfold mm axm; norm_num
theorem mm_nonneg : (0:ℝ) ≤ mm := by unfold mm; norm_num

/-- the value at the corner of the square -/
noncomputable def Base (p : SqP ℝ) (v : ℝ) : ℝ :=
  p.c + p.P*v + (p.w1+p.s1*v)*(axA1 v 0 - Astar) + p.w2*(axA2 v 0 - Astar)
    + p.w3*(axA3 v 0 - Astar) - Ggap*(p.g1+p.g2-p.m1*v)
    + 5/54*(p.D1+p.D2+p.L2*v) - p.D3*v/2 - p.N*v^2/2
/-- the increment on an axis, with weights `W, W', w` and coefficients `A, S, H` -/
noncomputable def Ax (W W' w A S H v s : ℝ) : ℝ :=
  W*(axA1 v s - axA1 v 0) + W'*(axA2 v s - axA2 v 0) + w*(axA3 v s - axA3 v 0)
    + A*axE v s + S*s + H*s^2

theorem mixR_axis (w₁ w₂ w₃ s₁ A₁ A₂ u s : ℝ) : MixedSquare.mixR w₁ w₂ w₃ s₁ A₁ A₂ u s 0 =
    (w₁+s₁*u)*axA1 u s + w₂*axA2 u s + w₃*axA3 u s + A₁*axE u s := by
  unfold MixedSquare.mixR MixedSquare.MM axA1 axA2 axA3 axE
  rw [show (1-u)*(16/27+s)*(16/27+0) = 2*((1-u)/2)*(16/27)*(16/27+s) by ring]
  simp only [sub_zero]; ring
theorem mixR_axis' (w₁ w₂ w₃ s₁ A₁ A₂ u r : ℝ) : MixedSquare.mixR w₁ w₂ w₃ s₁ A₁ A₂ u 0 r =
    (w₁+s₁*u)*axA2 u r + w₂*axA1 u r + w₃*axA3 u r + A₂*axE u r := by
  have h : ∀ x y z : ℝ, ang x y z = ang x z y := fun x y z => by
    unfold ang; rw [mul_comm y z, mul_comm (Real.sqrt (1 - y^2))]
  unfold MixedSquare.mixR MixedSquare.MM axA1 axA2 axA3 axE
  rw [show (1-u)*(16/27+0)*(16/27+r) = 2*((1-u)/2)*(16/27)*(16/27+r) by ring]
  simp only [sub_zero]
  rw [h (11/27) (11/27-r), h (11/27-r) ((1+u)/2), h ((1+u)/2) (11/27)]; ring

theorem Rstar_split (p : SqP ℝ) (u s r : ℝ) : Rstar p u s r =
    Base p u + Ax (p.w1+p.s1*u) p.w2 p.w3 p.A1 (p.D1+p.E1) p.H1 u s
      + Ax p.w2 (p.w1+p.s1*u) p.w3 p.A2 (p.D2+p.E2+p.L2*u) p.H2 u r
      + (MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 u s r
          - MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 u s 0
          - MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 u 0 r
          + MixedSquare.mixR p.w1 p.w2 p.w3 p.s1 p.A1 p.A2 u 0 0) := by
  have e0 : axE u 0 = 0 := by simp [axE]
  have e : axA2 u 0 = axA1 u 0 := by
    have h1 := mixR_axis 1 0 0 0 0 0 u 0
    have h2 := mixR_axis' 1 0 0 0 0 0 u 0
    simp at h1 h2; rw [← h1, ← h2]
  rw [mixR_axis, mixR_axis', mixR_axis]
  unfold Rstar Base Ax
  rw [e0, e]; ring

/-! ### Chords in the lift -/
theorem base_chord (h : LiftTable) (p : SqP ℝ) (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h1 : 0 ≤ p.w1) (h2 : 0 ≤ p.w2) (h3 : 0 ≤ p.w3) (hs : 0 ≤ p.s1) :
    (1-l)*Base p 0 + l*Base p 0.26 - l*(1-l)*(-hh^2*p.N/2 + 14/1000*p.s1 + 2/1000*(p.w1+p.w2)
      - 6/1000*p.w3) ≤ Base p (0.26*l) := by
  have k1 := mul_le_mul_of_nonneg_left (h.b1 l l0 l1) h1
  have k2 := mul_le_mul_of_nonneg_left (h.b2 l l0 l1) h2
  have k3 := mul_le_mul_of_nonneg_left (h.b3 l l0 l1) h3
  have k4 := mul_le_mul_of_nonneg_left (h.ub1 l l0 l1) hs
  unfold Base hh
  dsimp only at k1 k2 k3 k4
  linarith

theorem ax_chord1 (h : LiftTable) (w1 w2 w3 s1 A S H s l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hs : 0 ≤ s1) (hA : 0 ≤ A) (s0 : 0 ≤ s)
    (sm : s ≤ mm) :
    (1-l)*Ax (w1+s1*0) w2 w3 A S H 0 s + l*Ax (w1+s1*0.26) w2 w3 A S H 0.26 s
      - l*(1-l)*(s*((80*w1-20*w2+2*w3+24*A+72*s1)/1000)) ≤
      Ax (w1+s1*(0.26*l)) w2 w3 A S H (0.26*l) s := by
  rw [mm_eq'] at sm
  have k1 := mul_le_mul_of_nonneg_left (h.f1 s s0 sm l l0 l1) h1
  have k2 := mul_le_mul_of_nonneg_left (h.f2 s s0 sm l l0 l1) h2
  have k3 := mul_le_mul_of_nonneg_left (h.f3 s s0 sm l l0 l1) h3
  have k4 := mul_le_mul_of_nonneg_left (h.uf1 s s0 sm l l0 l1) hs
  have k5 := mul_le_mul_of_nonneg_left (h.f4 s s0 sm l l0 l1) hA
  unfold Ax
  dsimp only at k1 k2 k3 k4 k5
  linarith

theorem ax_chord2 (h : LiftTable) (w1 w2 w3 s1 A S L H s l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hs : 0 ≤ s1) (hA : 0 ≤ A) (s0 : 0 ≤ s)
    (sm : s ≤ mm) :
    (1-l)*Ax w2 (w1+s1*0) w3 A (S+L*0) H 0 s + l*Ax w2 (w1+s1*0.26) w3 A (S+L*0.26) H 0.26 s
      - l*(1-l)*(s*((80*w2-20*w1+2*w3+24*A-50*s1)/1000)) ≤
      Ax w2 (w1+s1*(0.26*l)) w3 A (S+L*(0.26*l)) H (0.26*l) s := by
  rw [mm_eq'] at sm
  have k1 := mul_le_mul_of_nonneg_left (h.f1 s s0 sm l l0 l1) h2
  have k2 := mul_le_mul_of_nonneg_left (h.f2 s s0 sm l l0 l1) h1
  have k3 := mul_le_mul_of_nonneg_left (h.f3 s s0 sm l l0 l1) h3
  have k4 := mul_le_mul_of_nonneg_left (h.uf2 s s0 sm l l0 l1) hs
  have k5 := mul_le_mul_of_nonneg_left (h.f4 s s0 sm l l0 l1) hA
  unfold Ax
  dsimp only at k1 k2 k3 k4 k5
  linarith

/-! ### Values at the two ends of the lift -/
theorem Gp_ge (h : GgapBounds) : Ggap ≤ Gp := by
  have := h.2; unfold Gp; norm_num at this ⊢; linarith

theorem base_0 (h : AxisStart) (hG : GgapBounds) (p : SqP ℝ)
    (h1 : 0 ≤ p.w1) (h2 : 0 ≤ p.w2) (h3 : 0 ≤ p.w3) (hg : 0 ≤ p.g1 + p.g2) :
    Q p (7933/100000) (-7223/100000) 0 ≤ Base p 0 := by
  have k1 := mul_le_mul_of_nonneg_left h.b1_0 h1
  have k2 := mul_le_mul_of_nonneg_left h.b2_0 h2
  have k3 := mul_le_mul_of_nonneg_left h.b3_0 h3
  have k4 := mul_le_mul_of_nonneg_right (Gp_ge hG) hg
  unfold Q Base
  linarith

theorem base_h (h : AxisStart) (hG : GgapBounds) (p : SqP ℝ)
    (h1 : 0 ≤ p.w1) (h2 : 0 ≤ p.w2) (h3 : 0 ≤ p.w3) (hs : 0 ≤ p.s1)
    (hg : 0 ≤ p.g1 + p.g2 - p.m1*hh) :
    Q p (12565/100000) (-25017/100000) hh ≤ Base p 0.26 := by
  have k1 := mul_le_mul_of_nonneg_left h.b1_h (show 0 ≤ p.w1+p.s1*0.26 by positivity)
  have k2 := mul_le_mul_of_nonneg_left h.b2_h h2
  have k3 := mul_le_mul_of_nonneg_left h.b3_h h3
  have k4 := mul_le_mul_of_nonneg_right (Gp_ge hG) hg
  unfold Q Base
  unfold hh at k4 ⊢
  linarith

theorem ax_0 (h : AxisTable) (w1 w2 w3 A S H x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hA : 0 ≤ A) :
    2*x*(1-x)*Xone S ((1308*w1-525*w2-320*w3)/1000)
        ((145*w1-111*w2-51*w3+602*A)/1000) ((163*w1-151*w2-115*w3+426*A)/1000)
      + x^2*Xtwo S H ((1312*w1-630*w2-490*w3+83*A)/1000)
        ((145*w1-111*w2-51*w3+602*A)/1000) ((163*w1-151*w2-115*w3+426*A)/1000)
      ≤ Ax w1 w2 w3 A S H 0 (mm*x) := by
  refine (axis_scalar _ _ _ _ _ _ x x0 x1).trans ?_
  have k1 := mul_le_mul_of_nonneg_left (h.f1_0 x x0 x1) h1
  have k2 := mul_le_mul_of_nonneg_left (h.f2_0 x x0 x1) h2
  have k3 := mul_le_mul_of_nonneg_left (h.f3_0 x x0 x1) h3
  have k4 := mul_le_mul_of_nonneg_left (h.f4_0 x x0 x1) hA
  rw [← mm_eq'] at k1 k2 k3 k4
  unfold Ax
  unfold axCubic at k1 k2 k3 k4
  linarith

theorem ax_h (h : AxisTable) (w1 w2 w3 A S H x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hA : 0 ≤ A) :
    2*x*(1-x)*Xone S ((1442*w1-803*w2-261*w3)/1000)
        ((205*w1-204*w2-37*w3+653*A)/1000) ((290*w1-284*w2-172*w3+467*A)/1000)
      + x^2*Xtwo S H ((1508*w1-932*w2-548*w3+206*A)/1000)
        ((205*w1-204*w2-37*w3+653*A)/1000) ((290*w1-284*w2-172*w3+467*A)/1000)
      ≤ Ax w1 w2 w3 A S H 0.26 (mm*x) := by
  refine (axis_scalar _ _ _ _ _ _ x x0 x1).trans ?_
  have k1 := mul_le_mul_of_nonneg_left (h.f1_h x x0 x1) h1
  have k2 := mul_le_mul_of_nonneg_left (h.f2_h x x0 x1) h2
  have k3 := mul_le_mul_of_nonneg_left (h.f3_h x x0 x1) h3
  have k4 := mul_le_mul_of_nonneg_left (h.f4_h x x0 x1) hA
  rw [← mm_eq'] at k1 k2 k3 k4
  unfold Ax
  unfold axCubic at k1 k2 k3 k4
  linarith

theorem Bsq_eq (p : SqP ℝ) (J I u s r : ℝ) :
    MixedSquare.mB p.w1 p.w2 p.w3 p.s1 p.s2 p.A1 p.A2 J I u s r = Bsq p J I u s r := by
  unfold MixedSquare.mB Bsq
  rw [← mm_eq]
  unfold MixedSquare.mC MixedSquare.mL MixedSquare.mN CC LL NN pos
  norm_num

/-! ### Averaging over the draws -/
def bin (x : ℝ) : ℕ → ℝ
  | 0 => (1-x)^2
  | 1 => 2*x*(1-x)
  | _ => x^2
theorem bin_nonneg (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (i : ℕ) : 0 ≤ bin x i := by
  have : 0 ≤ 1 - x := by linarith
  unfold bin; split <;> positivity

/-- `B` is separately affine. -/
theorem Bsq_affine (p : SqP ℝ) (J I u : ℝ) : ∃ a b c d : ℝ, ∀ s r,
    Bsq p J I u s r = a + b*s + c*r + d*(s*r) :=
  ⟨85/100*CC p u + 95/100*min 0 (CC p u - mm*(pos (-LL p u) + pos (-NN p u))),
    85/100*LL p u/2 - p.A1*J, 85/100*NN p u/2 - p.A2*J, p.A1*I+p.A2*I,
    fun s r => by unfold Bsq; ring⟩

theorem mean_Z (p : SqP ℝ) (J I u q x1 x2 y1 y2 x y : ℝ) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*
      (q + pick x1 x2 i + pick y1 y2 j
        + mm^2*((i:ℝ)*j)/4*Bsq p J I u (mm*((i:ℝ)-1)) (mm*((j:ℝ)-1))) =
    q + (2*x*(1-x)*x1 + x^2*x2) + (2*y*(1-y)*y1 + y^2*y2)
      + mm*x*(mm*y)*Bsq p J I u (mm*x) (mm*y) := by
  obtain ⟨a, b, c, d, h⟩ := Bsq_affine p J I u
  simp only [h, Finset.sum_range_succ, Finset.sum_range_zero, bin, pick]
  push_cast; ring

theorem mean_e (q c1 c2 x y : ℝ) :
    ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*
      (q + mm/2*((i:ℝ)*c1 + (j:ℝ)*c2)) = q + mm*x*c1 + mm*y*c2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bin]
  push_cast; ring

/-- Chapter 15 for one ordered face, given the numerical test. -/
theorem Rstar_nonneg (hT : AxisTable) (hS : AxisStart) (hL : LiftTable)
    (hM : MixedSquare.MixedSquareBound) (hG : GgapBounds) (p : SqP ℝ) (hp : Good p)
    (u s r : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 0.26) (s0 : 0 ≤ s) (s1 : s ≤ mm) (r0 : 0 ≤ r)
    (r1 : r ≤ mm) : 0 ≤ Rstar p u s r := by
  obtain ⟨⟨h1, h2, h3, hs, hA1, hA2, hg, hg', hs2⟩, hZ⟩ := hp
  have mpos : (0:ℝ) < mm := by unfold mm; norm_num
  obtain ⟨l, rfl⟩ : ∃ l, u = 0.26*l := ⟨u/0.26, by field_simp⟩
  obtain ⟨x, rfl⟩ : ∃ x, s = mm*x := ⟨s/mm, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, r = mm*y := ⟨r/mm, by field_simp⟩
  have l0 : 0 ≤ l := by norm_num at u0; linarith
  have l1 : l ≤ 1 := by norm_num at u1; linarith
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_right s0 mpos
  have y0 : 0 ≤ y := nonneg_of_mul_nonneg_right r0 mpos
  have x1 : x ≤ 1 := by by_contra h; push Not at h; nlinarith
  have y1 : y ≤ 1 := by by_contra h; push Not at h; nlinarith
  have hW : 0 ≤ p.w1 + p.s1*0.26 := by positivity
  have l1' : 0 ≤ 1 - l := by linarith
  have b := base_chord hL p l l0 l1 h1 h2 h3 hs
  have c1 := ax_chord1 hL p.w1 p.w2 p.w3 p.s1 p.A1 (p.D1+p.E1) p.H1 _ l l0 l1 h1 h2 h3 hs hA1 s0 s1
  have c2 := ax_chord2 hL p.w1 p.w2 p.w3 p.s1 p.A2 (p.D2+p.E2) p.L2 p.H2 _ l l0 l1 h1 h2 h3 hs
    hA2 r0 r1
  have m := hM p.w1 p.w2 p.w3 p.s1 p.s2 p.A1 p.A2 _ _ l hA1 hA2 (by linarith) s0 (mm_eq ▸ s1) r0
    (mm_eq ▸ r1) l0 l1
  rw [Bsq_eq, Bsq_eq] at m
  -- the two ends
  have e0 : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*Z0 p i j ≤
      Base p 0 + Ax (p.w1+p.s1*0) p.w2 p.w3 p.A1 (p.D1+p.E1) p.H1 0 (mm*x)
        + Ax p.w2 (p.w1+p.s1*0) p.w3 p.A2 (p.D2+p.E2+p.L2*0) p.H2 0 (mm*y)
        + mm*x*(mm*y)*Bsq p 1.30 0.65 0 (mm*x) (mm*y) := by
    unfold Z0 Q0 X1_0 X2_0 M_0
    rw [mean_Z]
    have t0 := base_0 hS hG p h1 h2 h3 hg'
    have t1 := ax_0 hT p.w1 p.w2 p.w3 p.A1 (p.D1+p.E1) p.H1 x x0 x1 h1 h2 h3 hA1
    have t2 := ax_0 hT p.w2 p.w1 p.w3 p.A2 (p.D2+p.E2) p.H2 y y0 y1 h2 h1 h3 hA2
    rw [show (1.30:ℝ) = 130/100 by norm_num, show (0.65:ℝ) = 65/100 by norm_num]
    simp only [mul_zero, add_zero]
    linarith
  have eh : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*Zh p i j ≤
      Base p 0.26 + Ax (p.w1+p.s1*0.26) p.w2 p.w3 p.A1 (p.D1+p.E1) p.H1 0.26 (mm*x)
        + Ax p.w2 (p.w1+p.s1*0.26) p.w3 p.A2 (p.D2+p.E2+p.L2*0.26) p.H2 0.26 (mm*y)
        + mm*x*(mm*y)*Bsq p 1.66 0.86 0.26 (mm*x) (mm*y) := by
    unfold Zh Qh X1_h X2_h M_h
    rw [mean_Z]
    have t0 := base_h hS hG p h1 h2 h3 hs hg
    have t1 := ax_h hT _ p.w2 p.w3 p.A1 (p.D1+p.E1) p.H1 x x0 x1 hW h2 h3 hA1
    have t2 := ax_h hT p.w2 _ p.w3 p.A2 (p.D2+p.E2+p.L2*0.26) p.H2 y y0 y1 h2 hW h3 hA2
    have eh : (hh:ℝ) = 0.26 := by unfold hh; norm_num
    rw [eh] at t0 ⊢
    rw [show (1.66:ℝ) = 166/100 by norm_num, show (0.86:ℝ) = 86/100 by norm_num]
    linarith
  have ec : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*ee p i j =
      -hh^2*p.N/2 + 14/1000*p.s1 + 2/1000*(p.w1+p.w2) - 6/1000*p.w3
        + mm*x*cost1 p + mm*y*cost2 p := by
    unfold ee
    exact mean_e _ _ _ _ _
  have tot : 0 ≤ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*
      ((1-l)*Z0 p i j + l*Zh p i j - l*(1-l)*ee p i j) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    obtain ⟨ha, hb, hc⟩ := hZ i hi j hj
    exact mul_nonneg (mul_nonneg (bin_nonneg x x0 x1 i) (bin_nonneg y y0 y1 j))
      (two_draw _ _ _ l ha hb l0 l1 hc)
  have sp : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*
      ((1-l)*Z0 p i j + l*Zh p i j - l*(1-l)*ee p i j) =
      (1-l)*(∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*Z0 p i j)
      + l*(∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*Zh p i j)
      - l*(1-l)*(∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, bin x i*bin y j*ee p i j) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [sp, ec] at tot
  have e0' := mul_le_mul_of_nonneg_left e0 l1'
  have eh' := mul_le_mul_of_nonneg_left eh l0
  rw [Rstar_split]
  unfold cost1 cost2 at tot
  linarith

end OuterSq
end KeplerHand
