module

public import Mathlib

/-! Reflective Bernstein positivity for polynomials in three variables on a rational box.
`bern_nonneg e x₀ x₁ y₀ y₁ z₀ z₁ (by decide +kernel)` proves `0 ≤ e.val x y z` on the box.
General tool, written for the strip (Chapter 16). -/

@[expose] public section

namespace KeplerHand.StripBern

section lists
variable {R : Type} [Zero R] [Add R] [Mul R]

def ladd : List R → List R → List R
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: ladd a b
def lsmul (x : R) : List R → List R
  | [] => []
  | y :: b => (x * y) :: lsmul x b
def lmul : List R → List R → List R
  | [], _ => []
  | x :: a, b => ladd (lsmul x b) (0 :: lmul a b)
/-- coefficients of `c (w+a)^n` -/
def row (c : R) : ℕ → List R
  | 0 => [c]
  | n + 1 => ladd (row c n ++ [0]) (0 :: row c n)
/-- Bernstein coefficients (with the binomials left in) -/
def homog : List R → List R
  | [] => []
  | c :: r => ladd (row c r.length) (0 :: homog r)

structure IsHom (φ : R → ℝ) : Prop where
  zero : φ 0 = 0
  add : ∀ a b, φ (a + b) = φ a + φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b

def ev (φ : R → ℝ) (w : ℝ) : List R → ℝ
  | [] => 0
  | c :: r => φ c + w * ev φ w r
def hev (φ : R → ℝ) (w a : ℝ) : List R → ℝ
  | [] => 0
  | c :: r => φ c * a ^ r.length + w * hev φ w a r

variable {φ : R → ℝ} (h : IsHom φ) (w a : ℝ)
include h

theorem ev_ladd : ∀ p q : List R, ev φ w (ladd p q) = ev φ w p + ev φ w q
  | [], b => by simp [ladd, ev]
  | x :: a, [] => by simp [ladd, ev]
  | x :: a, y :: b => by simp only [ladd, ev, h.add, ev_ladd a b]; ring
theorem ev_lsmul (x : R) : ∀ q : List R, ev φ w (lsmul x q) = φ x * ev φ w q
  | [] => by simp [lsmul, ev]
  | y :: b => by simp only [lsmul, ev, h.mul, ev_lsmul x b]; ring
theorem ev_lmul : ∀ p q : List R, ev φ w (lmul p q) = ev φ w p * ev φ w q
  | [], b => by simp [lmul, ev]
  | x :: a, b => by
      simp only [lmul, ev, ev_ladd h, ev_lsmul h, ev_lmul a b, h.zero]; ring

omit h in
theorem length_ladd : ∀ p q : List R, p.length = q.length → (ladd p q).length = p.length
  | [], [], _ => rfl
  | x :: a, y :: b, e => by simp only [ladd, List.length_cons] at *; rw [length_ladd a b (by omega)]
omit h in
theorem length_row (c : R) : ∀ n, (row c n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [row, length_ladd, length_row c n]
omit h in
theorem length_homog : ∀ L : List R, (homog L).length = L.length
  | [] => rfl
  | c :: r => by simp [homog, length_ladd, length_row, length_homog r]

theorem hev_ladd : ∀ p q : List R, p.length = q.length →
    hev φ w a (ladd p q) = hev φ w a p + hev φ w a q
  | [], [], _ => by simp [ladd, hev]
  | x :: p, y :: q, e => by
      have e' : p.length = q.length := by simpa using e
      simp only [ladd, hev, h.add, hev_ladd p q e', length_ladd p q e', ← e']; ring
theorem hev_app : ∀ p : List R, hev φ w a (p ++ [0]) = a * hev φ w a p
  | [] => by simp [hev, h.zero]
  | x :: p => by simp only [List.cons_append, hev, hev_app p, List.length_append,
      List.length_singleton, pow_succ]; ring
theorem hev_row (c : R) : ∀ n, hev φ w a (row c n) = φ c * (w + a) ^ n
  | 0 => by simp [row, hev]
  | n + 1 => by
      rw [row, hev_ladd h _ _ _ _ (by simp), hev_app h, hev, hev_row c n, h.zero]; ring
theorem hev_homog (hw : w + a = 1) : ∀ L : List R, hev φ w a (homog L) = ev φ w L
  | [] => rfl
  | c :: r => by
      rw [homog, hev_ladd h _ _ _ _ (by simp [length_row, length_homog]), hev_row h, hev,
        hev_homog hw r, h.zero, hw, ev]; ring
omit h in
theorem hev_nonneg (hw : 0 ≤ w) (ha : 0 ≤ a) : ∀ L : List R, (∀ c ∈ L, 0 ≤ φ c) → 0 ≤ hev φ w a L
  | [], _ => le_rfl
  | c :: r, H => add_nonneg (mul_nonneg (H c (by simp)) (pow_nonneg ha _))
      (mul_nonneg hw (hev_nonneg hw ha r fun c hc => H c (by simp [hc])))
theorem ev_nonneg (hw : 0 ≤ w) (hw1 : w ≤ 1) (L : List R) (H : ∀ c ∈ homog L, 0 ≤ φ c) :
    0 ≤ ev φ w L := by
  rw [← hev_homog h w (1 - w) (by ring)]; exact hev_nonneg w _ hw (by linarith) _ H
end lists

/-! three nested levels -/
instance l1 : Zero (List ℚ) := ⟨[]⟩
instance l2 : Add (List ℚ) := ⟨ladd⟩
instance l3 : Mul (List ℚ) := ⟨lmul⟩
instance l4 : Zero (List (List ℚ)) := ⟨[]⟩
instance l5 : Add (List (List ℚ)) := ⟨ladd⟩
instance l6 : Mul (List (List ℚ)) := ⟨lmul⟩

abbrev P3 := List (List (List ℚ))
noncomputable def e1 (z : ℝ) : List ℚ → ℝ := ev (fun q : ℚ => (q : ℝ)) z
noncomputable def e2 (y z : ℝ) : List (List ℚ) → ℝ := ev (e1 z) y
noncomputable def e3 (x y z : ℝ) : P3 → ℝ := ev (e2 y z) x
theorem hom0 : IsHom (fun q : ℚ => (q : ℝ)) := ⟨by simp, by intros; push_cast; rfl, by intros; push_cast; rfl⟩
theorem hom1 (z : ℝ) : IsHom (e1 z) := ⟨rfl, ev_ladd hom0 z, ev_lmul hom0 z⟩
theorem hom2 (y z : ℝ) : IsHom (e2 y z) := ⟨rfl, ev_ladd (hom1 z) y, ev_lmul (hom1 z) y⟩

def chk (p : P3) : Bool :=
  (homog p).all fun q => (homog q).all fun r => (homog r).all fun c => decide (0 ≤ c)

theorem e3_nonneg (p : P3) (hp : chk p = true) (x y z : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ e3 x y z p := by
  simp only [chk, List.all_eq_true, decide_eq_true_eq] at hp
  refine ev_nonneg (hom2 y z) x hx hx1 p fun q hq => ?_
  refine ev_nonneg (hom1 z) y hy hy1 q fun r hr => ?_
  refine ev_nonneg hom0 z hz hz1 r fun c hc => ?_
  exact_mod_cast hp q hq r hr c hc

/-- polynomial expressions -/
inductive E
  | c (q : ℚ) | x | y | z
  | add (a b : E) | sub (a b : E) | mul (a b : E) | sq (a : E)

namespace E
instance : Add E := ⟨add⟩
instance : Sub E := ⟨sub⟩
instance : Mul E := ⟨mul⟩
instance : Coe ℚ E := ⟨c⟩
noncomputable def val (X Y Z : ℝ) : E → ℝ
  | c q => q
  | x => X
  | y => Y
  | z => Z
  | add a b => a.val X Y Z + b.val X Y Z
  | sub a b => a.val X Y Z - b.val X Y Z
  | mul a b => a.val X Y Z * b.val X Y Z
  | sq a => a.val X Y Z ^ 2
variable (X Y Z : ℝ)
@[simp] theorem val_c (q : ℚ) : (c q).val X Y Z = q := rfl
@[simp] theorem val_x : x.val X Y Z = X := rfl
@[simp] theorem val_y : y.val X Y Z = Y := rfl
@[simp] theorem val_z : z.val X Y Z = Z := rfl
@[simp] theorem val_add (a b : E) : (a + b).val X Y Z = a.val X Y Z + b.val X Y Z := rfl
@[simp] theorem val_sub (a b : E) : (a - b).val X Y Z = a.val X Y Z - b.val X Y Z := rfl
@[simp] theorem val_mul (a b : E) : (a * b).val X Y Z = a.val X Y Z * b.val X Y Z := rfl
@[simp] theorem val_sq (a : E) : (sq a).val X Y Z = a.val X Y Z ^ 2 := rfl

/-- coefficients after `X = x₀ + (x₁-x₀) X'` and so on -/
def poly (x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : E → P3
  | c q => [[[q]]]
  | x => [[[x₀]], [[x₁ - x₀]]]
  | y => [[[y₀], [y₁ - y₀]]]
  | z => [[[z₀, z₁ - z₀]]]
  | add a b => ladd (a.poly x₀ x₁ y₀ y₁ z₀ z₁) (b.poly x₀ x₁ y₀ y₁ z₀ z₁)
  | sub a b => ladd (a.poly x₀ x₁ y₀ y₁ z₀ z₁) (lmul [[[-1]]] (b.poly x₀ x₁ y₀ y₁ z₀ z₁))
  | mul a b => lmul (a.poly x₀ x₁ y₀ y₁ z₀ z₁) (b.poly x₀ x₁ y₀ y₁ z₀ z₁)
  | sq a => let p := a.poly x₀ x₁ y₀ y₁ z₀ z₁; lmul p p

theorem ev_poly (x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) (X Y Z : ℝ) : ∀ e : E,
    e3 X Y Z (e.poly x₀ x₁ y₀ y₁ z₀ z₁) =
      e.val (x₀ + (x₁ - x₀) * X) (y₀ + (y₁ - y₀) * Y) (z₀ + (z₁ - z₀) * Z)
  | c q => by simp [poly, e3, e2, e1, ev, val]
  | x => by simp [poly, e3, e2, e1, ev, val]; ring
  | y => by simp [poly, e3, e2, e1, ev, val]; ring
  | z => by simp [poly, e3, e2, e1, ev, val]; ring
  | add a b => by
      rw [poly, e3, ev_ladd (hom2 Y Z)]; exact congrArg₂ (· + ·) (ev_poly _ _ _ _ _ _ X Y Z a) (ev_poly _ _ _ _ _ _ X Y Z b)
  | sub a b => by
      have ha := ev_poly x₀ x₁ y₀ y₁ z₀ z₁ X Y Z a
      have hb := ev_poly x₀ x₁ y₀ y₁ z₀ z₁ X Y Z b
      rw [e3] at ha hb
      rw [poly, e3, ev_ladd (hom2 Y Z), ev_lmul (hom2 Y Z), ha, hb]
      simp [e2, e1, ev, val]; ring
  | mul a b => by
      rw [poly, e3, ev_lmul (hom2 Y Z)]; exact congrArg₂ (· * ·) (ev_poly _ _ _ _ _ _ X Y Z a) (ev_poly _ _ _ _ _ _ X Y Z b)
  | sq a => by
      have ha := ev_poly x₀ x₁ y₀ y₁ z₀ z₁ X Y Z a
      rw [e3] at ha
      simp only [poly, e3]
      rw [ev_lmul (hom2 Y Z), ha, val, pow_two]
end E

/-- the check: nondegenerate box and nonnegative Bernstein coefficients -/
def check (e : E) (x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : Bool :=
  decide (x₀ < x₁) && decide (y₀ < y₁) && decide (z₀ < z₁) && chk (e.poly x₀ x₁ y₀ y₁ z₀ z₁)

theorem bern_nonneg (e : E) (x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) (h : check e x₀ x₁ y₀ y₁ z₀ z₁ = true)
    (X Y Z : ℝ) (hx : (x₀ : ℝ) ≤ X) (hx1 : X ≤ x₁) (hy : (y₀ : ℝ) ≤ Y) (hy1 : Y ≤ y₁)
    (hz : (z₀ : ℝ) ≤ Z) (hz1 : Z ≤ z₁) : 0 ≤ e.val X Y Z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  have a' : (0 : ℝ) < x₁ - x₀ := by have : (x₀ : ℝ) < x₁ := by exact_mod_cast a
                                    linarith
  have b' : (0 : ℝ) < y₁ - y₀ := by have : (y₀ : ℝ) < y₁ := by exact_mod_cast b
                                    linarith
  have c' : (0 : ℝ) < z₁ - z₀ := by have : (z₀ : ℝ) < z₁ := by exact_mod_cast c
                                    linarith
  have := e3_nonneg _ d ((X - x₀) / (x₁ - x₀)) ((Y - y₀) / (y₁ - y₀)) ((Z - z₀) / (z₁ - z₀))
    (by apply div_nonneg <;> linarith) (by rw [div_le_one a']; linarith)
    (by apply div_nonneg <;> linarith) (by rw [div_le_one b']; linarith)
    (by apply div_nonneg <;> linarith) (by rw [div_le_one c']; linarith)
  rw [E.ev_poly, mul_div_cancel₀ _ a'.ne', mul_div_cancel₀ _ b'.ne', mul_div_cancel₀ _ c'.ne'] at this
  simpa using this

end KeplerHand.StripBern
