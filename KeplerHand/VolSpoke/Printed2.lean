module

public import KeplerHand.VolSpoke
public import KeplerHand.VolSpoke.Printed
public import KeplerHand.VolSector.Printed2
public import Mathlib.Analysis.Convex.Deriv

/-! Section 23.6, "The work of stretching a spoke": the printed formulas, numbers and steps that are not already
statements of the other files of VolSpoke, each as printed. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
namespace Printed
open Vol Ends Real ChordAux

/-! ### The ranges -/

/-- `ℓ_△`: "(trianglelong) with two long edges gives `d(p) ≤ 1 - 2d(ℓ₋)²`, that is `p < ℓ_△`" -/
theorem p_triangle {x p q : ℝ} (hx : 2.463 ≤ x) (hq : 2.463 ≤ q) (hp : 2 ≤ p)
    (h : dd x ^ 2 + dd p ^ 2 + dd q ^ 2 + 2 * dd x * dd p * dd q ≤ 1) :
    dd p ≤ 1 - 2 * dd 2.463 ^ 2 ∧ p < 2.422 := by
  have e0 : (0:ℝ) ≤ dd 2.463 := by unfold dd; norm_num
  have e1 : dd 2.463 ≤ dd x := by unfold dd; nlinarith
  have e2 : dd 2.463 ≤ dd q := by unfold dd; nlinarith
  have e3 := dd_nonneg hp
  have s1 : dd 2.463 ^ 2 ≤ dd x ^ 2 := by gcongr
  have s2 : dd 2.463 ^ 2 ≤ dd q ^ 2 := by gcongr
  have s3 : dd 2.463 ^ 2 ≤ dd x * dd q := by rw [sq]; exact mul_le_mul e1 e2 e0 (e0.trans e1)
  have s4 := mul_le_mul_of_nonneg_left s3 e3
  have k : dd p ≤ 1 - 2 * dd 2.463 ^ 2 := by
    by_contra hh
    have hh := not_le.1 hh
    have : 0 < (dd p - (1 - 2 * dd 2.463 ^ 2)) * (dd p + 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨k, ?_⟩
  unfold dd at k
  norm_num at k
  nlinarith

/-- the largest marks in the three ranges: `δ_x ≤ 0.0664` with a mark `0.05` and `x ≤ u₊`, `δ ≤ 0.0385` up to `√8`,
`δ ≤ 0.026` up to `ℓ_max` -/
theorem marks : mm * (2.651 - 2.52) + 0.05 < 0.0664 ∧ mm * (√8 - 2.52) < 0.0385 ∧ mm * (2.726 - 2.52) < 0.026 := by
  have h := constants.2
  have s : √8 < 2.828428 := sqrt8.2.2
  have s0 : 2.828427 < √8 := sqrt8.2.1
  refine ⟨by linarith, ?_, by linarith⟩
  have := mul_le_mul h.2.le (by linarith : √8 - 2.52 ≤ 0.308428) (by linarith) (by norm_num)
  linarith

/-- "if the `l_{ij}²` are in `[4,8)` and the numbers `c_i` have sum zero and positive part `∑ max(c_i,0) = c`, then
`-∑_{i<j} c_i c_j l_{ij}² ≥ (4 - ½ max l_{ij}²) c²`" -/
theorem form_bound {M l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ c₁ c₂ c₃ c₄ c : ℝ} (hM : 0 ≤ M) (h₁₂ : 4 ≤ l₁₂ ∧ l₁₂ ≤ M)
    (h₁₃ : 4 ≤ l₁₃ ∧ l₁₃ ≤ M) (h₁₄ : 4 ≤ l₁₄ ∧ l₁₄ ≤ M) (h₂₃ : 4 ≤ l₂₃ ∧ l₂₃ ≤ M) (h₂₄ : 4 ≤ l₂₄ ∧ l₂₄ ≤ M)
    (h₃₄ : 4 ≤ l₃₄ ∧ l₃₄ ≤ M) (h0 : c₁ + c₂ + c₃ + c₄ = 0)
    (hc : max c₁ 0 + max c₂ 0 + max c₃ 0 + max c₄ 0 = c) :
    (4 - M / 2) * c ^ 2 ≤ -(c₁ * c₂ * l₁₂ + c₁ * c₃ * l₁₃ + c₁ * c₄ * l₁₄ + c₂ * c₃ * l₂₃ + c₂ * c₄ * l₂₄
      + c₃ * c₄ * l₃₄) := by
  have pos : ∀ t : ℝ, ∃ v, 0 ≤ v ∧ 0 ≤ max t 0 ∧ t = max t 0 - v ∧ max t 0 * v = 0 := by
    intro t
    rcases le_total t 0 with h | h
    · exact ⟨-t, by linarith, le_max_right _ _, by rw [max_eq_right h]; ring, by rw [max_eq_right h]; ring⟩
    · exact ⟨0, le_rfl, le_max_right _ _, by rw [max_eq_left h]; ring, by ring⟩
  obtain ⟨v₁, a1, b1, e1, f1⟩ := pos c₁
  obtain ⟨v₂, a2, b2, e2, f2⟩ := pos c₂
  obtain ⟨v₃, a3, b3, e3, f3⟩ := pos c₃
  obtain ⟨v₄, a4, b4, e4, f4⟩ := pos c₄
  generalize max c₁ 0 = u₁ at *
  generalize max c₂ 0 = u₂ at *
  generalize max c₃ 0 = u₃ at *
  generalize max c₄ 0 = u₄ at *
  have pair : ∀ {u v u' v' l : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ u' → 0 ≤ v' → 4 ≤ l ∧ l ≤ M →
      4 * (u * v' + v * u') - M * (u * u' + v * v') ≤ -((u - v) * (u' - v') * l) := by
    intro u v u' v' l h1 h2 h3 h4 ⟨h5, h6⟩
    have t1 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ u * v' + v * u')
    have t2 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ u * u' + v * v')
    linarith
  subst e1 e2 e3 e4
  have p1 := pair b1 a1 b2 a2 h₁₂
  have p2 := pair b1 a1 b3 a3 h₁₃
  have p3 := pair b1 a1 b4 a4 h₁₄
  have p4 := pair b2 a2 b3 a3 h₂₃
  have p5 := pair b2 a2 b4 a4 h₂₄
  have p6 := pair b3 a3 b4 a4 h₃₄
  have hv : v₁ + v₂ + v₃ + v₄ = c := by linarith
  have cs : c ^ 2 ≤ (u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2) + (u₃ ^ 2 + v₃ ^ 2) + (u₄ ^ 2 + v₄ ^ 2) := by
    have h2 : 2 * c = (u₁ + v₁) + (u₂ + v₂) + (u₃ + v₃) + (u₄ + v₄) := by linarith
    have : (2 * c) ^ 2 ≤ 4 * ((u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2 + (u₃ + v₃) ^ 2 + (u₄ + v₄) ^ 2) := by
      rw [h2]
      nlinarith [sq_nonneg ((u₁ + v₁) - (u₂ + v₂)), sq_nonneg ((u₁ + v₁) - (u₃ + v₃)),
        sq_nonneg ((u₁ + v₁) - (u₄ + v₄)), sq_nonneg ((u₂ + v₂) - (u₃ + v₃)),
        sq_nonneg ((u₂ + v₂) - (u₄ + v₄)), sq_nonneg ((u₃ + v₃) - (u₄ + v₄))]
    nlinarith
  have q1 : (u₁ + u₂ + u₃ + u₄) * (v₁ + v₂ + v₃ + v₄) = c ^ 2 := by rw [hc, hv, sq]
  have q2 : (u₁ + u₂ + u₃ + u₄) ^ 2 = c ^ 2 := by rw [hc]
  have q3 : (v₁ + v₂ + v₃ + v₄) ^ 2 = c ^ 2 := by rw [hv]
  have q4 : u₁ * u₂ + v₁ * v₂ + (u₁ * u₃ + v₁ * v₃) + (u₁ * u₄ + v₁ * v₄) + (u₂ * u₃ + v₂ * v₃)
      + (u₂ * u₄ + v₂ * v₄) + (u₃ * u₄ + v₃ * v₄) ≤ c ^ 2 / 2 := by nlinarith
  have q5 := mul_le_mul_of_nonneg_left q4 hM
  nlinarith

/-! ### Two halves of the motion -/

/-- `J₀` -/
noncomputable def J₀ (x q a b z : ℝ) : ℝ :=
  (x ^ 2 + q ^ 2) / 2 - (b ^ 2 + x ^ 2 - a ^ 2) * (b ^ 2 + q ^ 2 - z ^ 2) / (4 * b ^ 2)

/-- "The scalar product of their positions in the plane perpendicular to this line is `J₀ - p²/2`", and
`E = b²(J₀ - p²/2)` -/
theorem J₀_eq {b : ℝ} (hb : b ≠ 0) (x p q a z : ℝ) : perp b q z x a p = J₀ x q a b z - p ^ 2 / 2 ∧
    EE x p q a b z = b ^ 2 * (J₀ x q a b z - p ^ 2 / 2) := by
  unfold perp axial J₀ EE
  constructor <;> field_simp <;> ring

/-- "It increases with `x`, `q`, `a` and `z`, because all faces are acute or right-angled" -/
theorem J₀_mono {b x q a z : ℝ} (h : Ok x q a b z) :
    (∀ x', x ≤ x' → J₀ x q a b z ≤ J₀ x' q a b z) ∧ (∀ q', q ≤ q' → J₀ x q a b z ≤ J₀ x q' a b z) ∧
    (∀ a', a ≤ a' → J₀ x q a b z ≤ J₀ x q a' b z) ∧ (∀ z', z ≤ z' → J₀ x q a b z ≤ J₀ x q a b z') := by
  obtain ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨a2, a8⟩, ⟨b2, b8⟩, ⟨z2, z8⟩⟩ := h
  have B : 0 < b ^ 2 := by positivity
  have e : ∀ x q a z, J₀ x q a b z = (2 * b ^ 2 * (x ^ 2 + q ^ 2)
      - (b ^ 2 + x ^ 2 - a ^ 2) * (b ^ 2 + q ^ 2 - z ^ 2)) / (4 * b ^ 2) := by
    intro x q a z; unfold J₀; field_simp; ring
  have x4 : 4 ≤ x ^ 2 := by nlinarith
  have q4 : 4 ≤ q ^ 2 := by nlinarith
  have a4 : 4 ≤ a ^ 2 := by nlinarith
  have b4 : 4 ≤ b ^ 2 := by nlinarith
  have z4 : 4 ≤ z ^ 2 := by nlinarith
  refine ⟨fun x' h => ?_, fun q' h => ?_, fun a' h => ?_, fun z' h => ?_⟩ <;> rw [e, e] <;>
    apply div_le_div_of_nonneg_right _ (by positivity)
  · have : x ^ 2 ≤ x' ^ 2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ b ^ 2 + z ^ 2 - q ^ 2)]
  · have : q ^ 2 ≤ q' ^ 2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ b ^ 2 + a ^ 2 - x ^ 2)]
  · have : a ^ 2 ≤ a' ^ 2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ b ^ 2 + q ^ 2 - z ^ 2)]
  · have : z ^ 2 ≤ z' ^ 2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ b ^ 2 + x ^ 2 - a ^ 2)]

/-- "so `4J₀ ≥ x² + 12 - b² ≥ 4 + p̄²`": the first inequality, and the second in the three ranges (`p̄ = x`, `ℓ₊`,
`ℓ_△`) -/
theorem J₀_lower {b x q a z : ℝ} (h : Ok x q a b z) : x ^ 2 + 12 - b ^ 2 ≤ 4 * J₀ x q a b z ∧
    (b ≤ 2.464 → 4 + x ^ 2 ≤ x ^ 2 + 12 - b ^ 2) ∧
    (2.463 ≤ x → b ≤ 2.726 → 4 + 2.464 ^ 2 ≤ x ^ 2 + 12 - b ^ 2) ∧
    (2.463 ≤ x → b = 2 → 4 + 2.422 ^ 2 ≤ x ^ 2 + 12 - b ^ 2) := by
  have h' := h
  obtain ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨a2, a8⟩, ⟨b2, b8⟩, ⟨z2, z8⟩⟩ := h
  have B : 0 < b ^ 2 := by positivity
  have n2 : (2:ℝ) ^ 2 < 8 := by norm_num
  have m2 := (J₀_mono (b := b) (x := x) (q := 2) (a := 2) (z := 2) ⟨⟨x2, x8⟩, ⟨le_rfl, n2⟩, ⟨le_rfl, n2⟩, ⟨b2, b8⟩,
    ⟨le_rfl, n2⟩⟩).2.1 q q2
  have m3 := (J₀_mono (b := b) (x := x) (q := q) (a := 2) (z := 2) ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨le_rfl, n2⟩, ⟨b2, b8⟩,
    ⟨le_rfl, n2⟩⟩).2.2.1 a a2
  have m4 := (J₀_mono (b := b) (x := x) (q := q) (a := a) (z := 2) ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨a2, a8⟩, ⟨b2, b8⟩,
    ⟨le_rfl, n2⟩⟩).2.2.2 z z2
  have e : 4 * J₀ x 2 2 b 2 = x ^ 2 + 12 - b ^ 2 := by unfold J₀; field_simp; ring
  refine ⟨by linarith, fun h1 => by nlinarith, fun h1 h2 => by nlinarith, fun h1 h2 => by subst h2; nlinarith⟩

/-- "Hence the scalar products at `c+s` and `c-s` have a nonnegative sum for `0 ≤ s ≤ c-2`", `c = 1 + p̄/2` -/
theorem pair_products {J c s P : ℝ} (hJ : 4 + P ^ 2 ≤ 4 * J) (hc : c = 1 + P / 2) (hs : 0 ≤ s) (hs' : s ≤ c - 2) :
    0 ≤ (J - (c + s) ^ 2 / 2) + (J - (c - s) ^ 2 / 2) := by
  have : s ^ 2 ≤ (c - 2) ^ 2 := by gcongr
  subst hc
  nlinarith

/-! ### The force -/

/-- "The hinge gives `W dV/dp = pE/6`" (the other formula, `W dθ_b/dp = pb`, is `hd_opp`) -/
theorem volume_derivative {x p q a b z : ℝ} (hok : Ok x q a b z) (p2 : 2 ≤ p) (p8 : p ^ 2 < 8) :
    ∃ V', HasDerivAt (fun p => tetW x p q a b z / 6) V' p ∧ tetW x p q a b z * V' = p * EE x p q a b z / 6 := by
  have hw := wPos x p q a b z hok p2 p8
  have x0 : 0 < x := by linarith [hok.1.1]
  have h := ((hd_wSq x p q a b z).sqrt hw.ne').div_const 6
  have e : (fun p => tetW x p q a b z / 6) = fun p => √(wSq x p q a b z) / 6 := by
    funext s; rw [tetWEq _ _ _ _ _ _ x0]
  refine ⟨_, e ▸ h, ?_⟩
  rw [tetWEq _ _ _ _ _ _ x0]
  have := (sqrt_pos.2 hw).ne'
  field_simp

/-- `U`, `Ū`, `r`, `r̄`, `h` as printed. `U = Uu p x q`, `Ū = Uu p z a`, `r = rr p x q`, `r̄ = rr p z a`. -/
theorem feet {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) :
    Uu p x q = (p ^ 2 + x ^ 2 - q ^ 2) / (2 * p ^ 2) ∧ Uu p z a = (p ^ 2 + z ^ 2 - a ^ 2) / (2 * p ^ 2) ∧
    rr p x q = x ^ 2 - p ^ 2 * Uu p x q ^ 2 ∧ rr p z a = z ^ 2 - p ^ 2 * Uu p z a ^ 2 ∧
    hh x p q a b z = 1 / 2 * (q ^ 2 + a ^ 2 - b ^ 2 - p ^ 2) + p ^ 2 * Uu p x q * Uu p z a ∧
    p * Uu p x q = axial p x q ∧ p * Uu p z a = axial p z a ∧ hh x p q a b z = perp p x q a z b ∧
    rr p x q = rad2 p x q ∧ rr p z a = rad2 p a z := by
  refine ⟨rfl, rfl, rfl, rfl, by unfold hh; ring, ?_, ?_, (perp_p hp _ _ _ _ _).symm, (rad2_p hp _ _).symm,
    (rad2_p' hp _ _).symm⟩ <;> unfold Uu axial <;> field_simp

/-- the four `λ_i` as printed: `W dθ_i/dp = -p i λ_i` is `hd_side` with `lam` -/
theorem lambdas {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) :
    lam x p q a b z = Uu p z a - (1 - Uu p x q) * (hh x p q a b z / rr p x q) ∧
    lam q p x z b a = 1 - Uu p z a - Uu p x q * (hh x p q a b z / rr p x q) ∧
    lam z p a q b x = Uu p x q - (1 - Uu p z a) * (hh x p q a b z / rr p z a) ∧
    lam a p z x b q = 1 - Uu p x q - Uu p z a * (hh x p q a b z / rr p z a) :=
  ⟨rfl, lam_q hp x q a b z, lam_z p x q a b z, lam_a hp x q a b z⟩

/-- "put `A` at the origin … Only `|B|² = p²`, `B·C = p²U` and `B·D = p²(1-Ū)` vary among the six Gram entries." -/
theorem gram_entries {B C D : V3} (hB : B ≠ 0) :
    inner ℝ B B = dist B 0 ^ 2 ∧
    inner ℝ B C = dist B 0 ^ 2 * Uu (dist B 0) (dist C 0) (dist B C) ∧
    inner ℝ B D = dist B 0 ^ 2 * (1 - Uu (dist B 0) (dist B D) (dist D 0)) := by
  have h : dist B 0 ≠ 0 := dist_ne_zero.2 hB
  have e1 := norm_sub_sq_real B C
  have e2 := norm_sub_sq_real B D
  rw [← dist_eq_norm] at e1 e2
  rw [← dist_zero_right B, ← dist_zero_right C] at e1
  rw [← dist_zero_right B, ← dist_zero_right D] at e2
  refine ⟨by rw [real_inner_self_eq_norm_sq, dist_zero_right], ?_, ?_⟩ <;> unfold Uu <;> field_simp <;> linarith

/-- The first two displays of "The force" together: with `W = 6V` and `δ_i = m max(i-P,0) + η_i`,
`(W/p) dF/dp = E/6 - αb(1 - b/p) + δ_b b + ∑_{i=x,q,z,a} (α(1 - i/p) - δ_i) i λ_i - m (W/p) θ_p`. -/
theorem force_display {ηx ηb x p q a b z : ℝ} (hok : Ok x q a b z) (p2 : 2 ≤ p) (p252 : p < 2.52) :
    ∃ F' : ℝ, HasDerivAt (fun p => FF ηx ηb x p q a b z) F' p ∧
    tetW x p q a b z / p * F' = EE x p q a b z / 6 - al * b * (1 - b / p)
      + (mm * max (b - 2.52) 0 + ηb) * b
      + (al * (1 - x / p) - (mm * max (x - 2.52) 0 + ηx)) * x * lam x p q a b z
      + (al * (1 - q / p) - mm * max (q - 2.52) 0) * q * lam q p x z b a
      + (al * (1 - z / p) - mm * max (z - 2.52) 0) * z * lam z p a q b x
      + (al * (1 - a / p) - mm * max (a - 2.52) 0) * a * lam a p z x b q
      - mm * (tetW x p q a b z / p) * dih p x q a z b := by
  have hw := wPos x p q a b z hok p2 (by nlinarith)
  obtain ⟨⟨x2, x8⟩, ⟨q2, q8⟩, ⟨a2, a8⟩, ⟨b2, b8⟩, ⟨z2, z8⟩⟩ := hok
  have p8 : p ^ 2 < 8 := by nlinarith
  have hp : 0 < p := by linarith
  obtain ⟨W, hWd⟩ : ∃ W, W = Real.sqrt (wSq x p q a b z) := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWd]; exact Real.sqrt_pos.2 hw
  have wx : tetW x p q a b z = W := by rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]
  have wz : tetW z p a q b x = W := by
    rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wa : tetW a p z x b q = W := by
    rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wq : tetW q p x z b a = W := by
    rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wb : tetW b q z x a p = W := by
    rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have wp : tetW p x q a z b = W := by
    rw [tetWEq _ _ _ _ _ _ (by linarith), hWd]; congr 1; unfold wSq; ring
  have dx := hd_side (by linarith) hp hW wx (rad2_pos x2 p2 q2 x8 p8 q8)
  have dz := hd_side (by linarith) hp hW wz (rad2_pos z2 p2 a2 z8 p8 a8)
  have da := hd_side (by linarith) hp hW wa (rad2_pos a2 p2 z2 a8 p8 z8)
  have dq' := hd_side (by linarith) hp hW wq (rad2_pos q2 p2 x2 q8 p8 x8)
  have dq : HasDerivAt (fun s => dih q x s b z a) _ p :=
    dq'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      dih_flip q x s b z a (by linarith))
  have db := hd_opp (by linarith) hW wb (rad2_pos b2 q2 z2 b8 q8 z8)
  have dp := hd_p hp hW wp (rad2_pos p2 x2 q2 p8 x8 q8)
  have dW : HasDerivAt (fun s => tetW x s q a b z) (2 * p * EE x p q a b z / (2 * W)) p := by
    have h := (hd_wSq x p q a b z).sqrt hw.ne'
    rw [← hWd] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      tetWEq _ _ _ _ _ _ (by linarith))
  have dF := ((((dW.div_const 6).add_const (2 * Real.pi * k₁)).sub
    (((((dx.const_mul (cc x)).add (dz.const_mul (cc z))).add ((hd_cc p252).mul dp)).add
      (dq.const_mul (cc q))).add (da.const_mul (cc a)) |>.add (db.const_mul (cc b)))).add
    (dx.const_mul ηx)).add (db.const_mul ηb)
  refine ⟨_, dF, ?_⟩
  have hcp : cc p = al + mm * p := by
    rw [cc_eq, max_eq_right (by linarith)]; ring
  rw [wx, hcp, cc_eq x, cc_eq z, cc_eq q, cc_eq a, cc_eq b, show lsum x p q a b z = x ^ 2 * lam x p q a b z
    + q ^ 2 * lam q p x z b a + z ^ 2 * lam z p a q b x + a ^ 2 * lam a p z x b q by
      rw [lam_z p x q a b z, lam_a hp.ne' x q a b z, lam_q hp.ne' x q a b z]; rfl]
  generalize lam x p q a b z = l1
  generalize lam q p x z b a = l2
  generalize lam z p a q b x = l3
  generalize lam a p z x b q = l4
  field_simp
  ring

/-- "Here `W/p = √(r r̄) sin θ_p` and `h = √(r r̄) cos θ_p`." -/
theorem W_over_p {x p q a b z : ℝ} (hok : Ok x q a b z) (p2 : 2 ≤ p) (p8 : p ^ 2 < 8) :
    tetW x p q a b z / p = √(rr p x q * rr p z a) * sin (dih p x q a z b) ∧
    hh x p q a b z = √(rr p x q * rr p z a) * cos (dih p x q a z b) := by
  have hw := wPos x p q a b z hok p2 p8
  obtain ⟨⟨x2, x8⟩, ⟨q2, q8⟩, -, -, -⟩ := hok
  have hp : 0 < p := by linarith
  have hW : 0 < √(wSq x p q a b z) := sqrt_pos.2 hw
  have wx : tetW x p q a b z = √(wSq x p q a b z) := tetWEq _ _ _ _ _ _ (by linarith)
  have wp : tetW p x q a z b = √(wSq x p q a b z) := by
    rw [tetWEq _ _ _ _ _ _ (by linarith)]; congr 1; unfold wSq; ring
  obtain ⟨hD, hDW⟩ := tet_pos hp hW wp
  have hR := rad2_pos p2 x2 q2 p8 x8 q8
  have hT := T_pos hR hD
  rw [wx, ← hDW, ← rad2_p hp.ne', ← rad2_p' hp.ne', ← perp_p hp.ne']
  have hRT := mul_pos hR hT
  unfold dih
  generalize rad2 p x q * rad2 p a z = R at *
  generalize perp p x q a z b = H at *
  have hS : 0 < √R := sqrt_pos.2 hRT
  have hS2 : √R ^ 2 = R := sq_sqrt hRT.le
  have hy : (H / √R) ^ 2 ≤ 1 := by rw [div_pow, hS2, div_le_one hRT]; linarith
  have hy3 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hy)
  rw [sin_arccos, cos_arccos hy3.1 hy3.2, ← sqrt_mul hRT.le]
  constructor
  · congr 1; rw [div_pow, hS2]; field_simp
  · field_simp

/-- "The function `√(1-y²) arccos y` is concave" (it lies below its tangent at `y = 1/2`: `tangent_y`) -/
theorem arccos_concave : ConcaveOn ℝ (Set.Icc (-1) 1) (fun y : ℝ => √(1 - y ^ 2) * arccos y) := by
  have hd : ∀ y ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt (fun y : ℝ => √(1 - y ^ 2) * arccos y)
      (-(arccos y * cos (arccos y) / sin (arccos y)) - 1) y := by
    intro y hy
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    refine ((h2.sqrt h1.ne').mul (hasDerivAt_arccos (by linarith [hy.1]) (by linarith [hy.2]))).congr_deriv ?_
    rw [cos_arccos hy.1.le hy.2.le, sin_arccos]
    have := (sqrt_pos.2 h1).ne'
    field_simp
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (by fun_prop) ?_ ?_
  · intro y hy; rw [interior_Icc] at hy
    exact (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu v hv huv
    rw [(hd u hu).deriv, (hd v hv).deriv]
    have m : ∀ y ∈ Set.Ioo (-1:ℝ) 1, arccos y ∈ Set.Ioo 0 π := fun y hy =>
      ⟨arccos_pos.2 hy.2, lt_of_le_of_ne (arccos_le_pi y) (fun h => by
        have := arccos_eq_pi.1 h; linarith [hy.1])⟩
    have := cot_anti (m v hv) (m u hu) (arccos_le_arccos huv)
    simp only at this
    linarith

/-- the tangent at `y = 1/2` touches there -/
theorem tangent_half : √(1 - (1 / 2 : ℝ) ^ 2) * arccos (1 / 2)
    = (1 / 2 + 2 * π / (3 * √3)) - (1 + π / (3 * √3)) * (1 / 2) := by
  have h3 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, sqrt_div (by norm_num), sqrt_sq (by norm_num)]
  have ha : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]; exact arccos_cos (by positivity) (by linarith [pi_pos])
  have s := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have : √3 ≠ 0 := by positivity
  rw [h3, ha]; field_simp; linear_combination π * s

/-- "`√(r r̄) ≤ ½(γr + r̄/γ)` with `γ = 10/13`" -/
theorem mean_ineq {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : √(r * t) ≤ 1 / 2 * (10 / 13 * r + t / (10 / 13)) := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (10 / 13 * r - 13 / 10 * t)]

/-- `φ₁`, `φ₂` as printed -/
theorem phis : ph₁ = mm * (1 + π / (3 * √3)) ∧ ph₂ = mm * (1 / 2 + 2 * π / (3 * √3)) := ⟨rfl, rfl⟩

/-- formula (force) as printed: `Φ` with `γ = 10/13`, in the letters `λ_i` -/
theorem Phi_printed {p : ℝ} (hp : p ≠ 0) (α f₁ f₂ x q a b z dx dq da dz : ℝ) :
    Phi α f₁ f₂ (10/13) (13/10) x p q a b z dx dq da dz = EE x p q a b z / 6 - α * b * (1 - b / p)
      + ((α * (1 - x / p) - dx) * x * lam x p q a b z + (α * (1 - q / p) - dq) * q * lam q p x z b a
        + (α * (1 - z / p) - dz) * z * lam z p a q b x + (α * (1 - a / p) - da) * a * lam a p z x b q)
      + f₁ * hh x p q a b z - f₂ / 2 * (10 / 13 * rr p x q + rr p z a / (10 / 13)) := by
  obtain ⟨h1, h2, h3, h4⟩ := lambdas hp x q a b z
  rw [h1, h2, h3, h4]; unfold Phi; ring

/-! ### The chord -/

/-- formula (slacks): first line equals second line, `s = y+j`, `d = y-j`, `σ = δ_y+δ_j`, `ξ = δ_y-δ_j` -/
theorem slacks_printed (α dy dj p y j : ℝ) (hp : p ≠ 0) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0) :
    ((α - dy) * y * (1 - Uu p y j) + (α - dj) * j * Uu p y j - α * p * Uu p y j * (1 - Uu p y j))
      / (y ^ 2 - p ^ 2 * Uu p y j ^ 2)
    = 1 / 2 * ((α - (dy + dj)) / (y + j - p) + (3 * α - (dy + dj)) / (y + j + p)
      + (α + (dy - dj)) / (p - (y - j)) + (α - (dy - dj)) / (p + (y - j))) - α / p := by
  have hr : y ^ 2 - p ^ 2 * Uu p y j ^ 2
      = (y + j - p) * (y + j + p) * (p - (y - j)) * (p + (y - j)) / (4 * p ^ 2) := by
    unfold Uu; field_simp; ring
  rw [hr]; unfold Uu
  field_simp
  ring

/-- "Heron's formula `4p²(y² - p²u₀²) = (s²-p²)(p²-d²)`" -/
theorem heron_printed {p : ℝ} (hp : p ≠ 0) (y j : ℝ) :
    4 * p ^ 2 * (y ^ 2 - p ^ 2 * Uu p y j ^ 2) = ((y + j) ^ 2 - p ^ 2) * (p ^ 2 - (y - j) ^ 2) := by
  unfold Uu; field_simp; ring

/-- "`4h = x²+q²+z²+a²-2b²-p² + XY/p²` with `X = x²-q²`, `Y = z²-a²`" -/
theorem four_h {p : ℝ} (hp : p ≠ 0) (x q a b z : ℝ) : 4 * hh x p q a b z
    = x ^ 2 + q ^ 2 + z ^ 2 + a ^ 2 - 2 * b ^ 2 - p ^ 2 + (x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2) / p ^ 2 := by
  unfold hh Uu; field_simp; ring

/-- `C_{yj}`, first line of (slacks) -/
noncomputable def Cf (α dy dj p y j : ℝ) : ℝ :=
  ((α - dy) * y * (1 - Uu p y j) + (α - dj) * j * Uu p y j - α * p * Uu p y j * (1 - Uu p y j))
    / (y ^ 2 - p ^ 2 * Uu p y j ^ 2)

/-- "In (force) the quantity `h` is multiplied by `φ₁ - C_{xq} - C_{za} + 2α/p`": the rest is free of `h` and of poles
at `±s`, `±d`. -/
theorem h_factor (α f₁ f₂ g g' x p q a b z dx dq da dz : ℝ) (hp : p ≠ 0) (h1 : rr p x q ≠ 0) (h2 : rr p z a ≠ 0) :
    Phi α f₁ f₂ g g' x p q a b z dx dq da dz
      = hh x p q a b z * (f₁ - Cf α dx dq p x q - Cf α dz da p z a + 2 * α / p)
      + (EE x p q a b z / 6 - α * b * (1 - b / p)
        + (α * (1 - x / p) - dx) * x * Uu p z a + (α * (1 - q / p) - dq) * q * (1 - Uu p z a)
        + (α * (1 - z / p) - dz) * z * Uu p x q + (α * (1 - a / p) - da) * a * (1 - Uu p x q)
        - f₂ / 2 * (g * rr p x q + g' * rr p z a)) := by
  have key : ∀ y j dy dj, rr p y j ≠ 0 → Cf α dy dj p y j - α / p
      = ((α * (1 - y / p) - dy) * y * (1 - Uu p y j) + (α * (1 - j / p) - dj) * j * Uu p y j) / rr p y j := by
    intro y j dy dj h
    have f := face_id hp y j
    unfold Cf
    rw [show y ^ 2 - p ^ 2 * Uu p y j ^ 2 = rr p y j from rfl]
    generalize rr p y j = r at *
    generalize Uu p y j = U at *
    field_simp
    linear_combination α * f
  have k1 := key x q dx dq h1
  have k2 := key z a dz da h2
  have e : f₁ - Cf α dx dq p x q - Cf α dz da p z a + 2 * α / p
      = f₁ - (Cf α dx dq p x q - α / p) - (Cf α dz da p z a - α / p) := by ring
  rw [e, k1, k2]; unfold Phi
  simp only [div_eq_mul_inv]
  ring

/-- `Π(e) = 1/((e-2)(e-p)(e-p₁))` -/
noncomputable def Pi3 (p p₁ e : ℝ) : ℝ := 1 / ((e - 2) * (e - p) * (e - p₁))
/-- `𝒮`: `2𝒮 = yk² + jw² - s(b² + yj)` -/
noncomputable def cS (y j k w b : ℝ) : ℝ := (y * k ^ 2 + j * w ^ 2 - (y + j) * (b ^ 2 + y * j)) / 2
/-- `𝒰`: `2𝒰 = (α-σ)Π(s) + (3α-σ)Π(-s)` -/
noncomputable def cU (α y j dy dj p p₁ : ℝ) : ℝ :=
  ((α - (dy + dj)) * Pi3 p p₁ (y + j) + (3 * α - (dy + dj)) * Pi3 p p₁ (-(y + j))) / 2
/-- `𝒟`: `2𝒟 = j(k²-w²) + d(k²-b²+yj)` -/
noncomputable def cD (y j k w b : ℝ) : ℝ := (j * (k ^ 2 - w ^ 2) + (y - j) * (k ^ 2 - b ^ 2 + y * j)) / 2
/-- `𝒱`: `2𝒱 = (α-ξ)Π(-d) - (α+ξ)Π(d)` -/
noncomputable def cV (α y j dy dj p p₁ : ℝ) : ℝ :=
  ((α - (dy - dj)) * Pi3 p p₁ (-(y - j)) - (α + (dy - dj)) * Pi3 p p₁ (y - j)) / 2

theorem Pi3_neg (p p₁ e : ℝ) : Pi3 p p₁ (-e) = -(1 / ((2 + e) * (p + e) * (p₁ + e))) := by
  unfold Pi3
  rw [show (-e - 2) * (-e - p) * (-e - p₁) = -((2 + e) * (p + e) * (p₁ + e)) by ring, div_neg]
theorem Pi3_pos (p p₁ e : ℝ) : Pi3 p p₁ e = -(1 / ((2 - e) * (p - e) * (p₁ - e))) := by
  unfold Pi3
  rw [show (e - 2) * (e - p) * (e - p₁) = -((2 - e) * (p - e) * (p₁ - e)) by ring, div_neg]

/-- `𝒮𝒰 + 𝒟𝒱` is the term `FQ` of `quotient` -/
theorem FQ_eq (α y j k w b dy dj p₁ p : ℝ) :
    FQ α y j k w b dy dj p₁ p = cS y j k w b * cU α y j dy dj p p₁ + cD y j k w b * cV α y j dy dj p p₁ := by
  unfold cU cV
  rw [Pi3_neg, Pi3_neg, Pi3_pos p p₁ (y - j)]
  unfold FQ cS cD S2 D2 Pi3
  ring

/-- "At `p = s, d` the value of `ph` is `𝒮, 𝒟` respectively" (`k` is the edge opposite to `y`, `w` opposite to `j`) -/
theorem ph_values (x q a b z : ℝ) :
    (x + q ≠ 0 → (x + q) * hh x (x + q) q a b z = cS x q z a b) ∧
    (x - q ≠ 0 → (x - q) * hh x (x - q) q a b z = cD x q z a b) := by
  constructor <;> intro h <;> simp only [hh, Uu, cS, cD] <;> field_simp <;> ring

/-- "For a term `1/(e-p)` the difference from its chord, divided by `(p-2)(p₁-p)`, is `-Π(e)`." -/
theorem chord_of_pole {e p p₁ : ℝ} (h0 : e - 2 ≠ 0) (h : e - p ≠ 0) (h1 : e - p₁ ≠ 0) (hp : p₁ - 2 ≠ 0)
    (a : p - 2 ≠ 0) (b : p₁ - p ≠ 0) :
    (1 / (e - p) - ((p₁ - p) * (1 / (e - 2)) + (p - 2) * (1 / (e - p₁))) / (p₁ - 2)) / ((p - 2) * (p₁ - p))
      = -Pi3 p p₁ e := by
  unfold Pi3; field_simp; ring

/-- `L₀` -/
noncomputable def L₀ (f₁ f₂ b : ℝ) : ℝ := b ^ 2 / 12 + f₁ / 4 - f₂ / 8 * (10 / 13 + 1 / (10 / 13))
/-- `B₀` -/
noncomputable def B₀ (f₁ f₂ X Y : ℝ) : ℝ := f₁ / 4 * X * Y + f₂ / 8 * (10 / 13 * X ^ 2 + Y ^ 2 / (10 / 13))
/-- `K`: "the linear function that agrees with `pΦ` at `2` and `p₁`"; `A = Φ(2)`, `B = Φ(p₁)` -/
noncomputable def Kf (p₁ A B p : ℝ) : ℝ := ((p₁ - p) * (2 * A) + (p - 2) * (p₁ * B)) / (p₁ - 2)

theorem Kf_ends {p₁ : ℝ} (h : p₁ - 2 ≠ 0) (A B : ℝ) : Kf p₁ A B 2 = 2 * A ∧ Kf p₁ A B p₁ = p₁ * B := by
  unfold Kf; constructor <;> field_simp <;> ring

/-- formula (quotient) as printed -/
theorem quotient_printed (α f₁ f₂ p₁ x p q a b z dx dq da dz : ℝ) (hp : 2 < p) (hp1 : p < p₁)
    (h1 : p₁ < x + q) (h2 : x - q < 2) (h3 : -2 < x - q) (k1 : p₁ < z + a) (k2 : z - a < 2) (k3 : -2 < z - a) :
    (p * Phi α f₁ f₂ (10/13) (13/10) x p q a b z dx dq da dz
      - Kf p₁ (Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z dx dq da dz)
          (Phi α f₁ f₂ (10/13) (13/10) x p₁ q a b z dx dq da dz) p) / ((p - 2) * (p₁ - p))
    = (2 + p + p₁) * L₀ f₁ f₂ b - B₀ f₁ f₂ (x ^ 2 - q ^ 2) (z ^ 2 - a ^ 2) / (2 * p₁ * p)
      + ((cS x q z a b * cU α x q dx dq p p₁ + cD x q z a b * cV α x q dx dq p p₁)
        + (cS z a x q b * cU α z a dz da p p₁ + cD z a x q b * cV α z a dz da p p₁)) := by
  have Q := quotient α f₁ f₂ (10/13) (13/10) p₁ x p q a b z dx dq da dz hp.le hp1.le h1 h2 h3 k1 k2 k3
  rw [FQ_eq, FQ_eq] at Q
  have n1 : p - 2 ≠ 0 := by linarith
  have n2 : p₁ - p ≠ 0 := by linarith
  have n3 : p₁ - 2 ≠ 0 := by linarith
  rw [div_eq_iff (mul_ne_zero n1 n2)]
  refine mul_left_cancel₀ n3 ?_
  have e : (p₁ - 2) * (p * Phi α f₁ f₂ (10/13) (13/10) x p q a b z dx dq da dz
      - Kf p₁ (Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z dx dq da dz)
          (Phi α f₁ f₂ (10/13) (13/10) x p₁ q a b z dx dq da dz) p)
    = (p₁ - 2) * (p * Phi α f₁ f₂ (10/13) (13/10) x p q a b z dx dq da dz)
      - (p₁ - p) * (2 * Phi α f₁ f₂ (10/13) (13/10) x 2 q a b z dx dq da dz)
      - (p - 2) * (p₁ * Phi α f₁ f₂ (10/13) (13/10) x p₁ q a b z dx dq da dz) := by
    unfold Kf; field_simp; ring
  rw [e, Q]; unfold L₀ B₀; ring

/-- "It is enough that each face takes away at most `0.96(1 + b₀/4)`, which is less than half of" `1.93 + 0.53b₀` -/
theorem face_half {b₀ : ℝ} (h : 0 ≤ b₀) : 0.96 * (1 + b₀ / 4) < (1.93 + 0.53 * b₀) / 2 := by linarith

/-- "By symmetry let `0 ≤ d ≤ 5/6`", and `j ≤ √8 - d`, `s ≥ 4 + d` -/
theorem d_range {y j : ℝ} (hj : 2 ≤ j) (hd : j ≤ y) (hy : y ≤ √8) :
    0 ≤ y - j ∧ y - j ≤ 5 / 6 ∧ j ≤ √8 - (y - j) ∧ 4 + (y - j) ≤ y + j := by
  have := sqrt8.2.2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- "`-(s/2)(b₀ + s²/4) ≤ 𝒮 ≤ 0`" -/
theorem cS_bounds {y j k w b : ℝ} (hj : 2 ≤ j) (hy : 2 ≤ y) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b) (hk8 : k ^ 2 ≤ 8)
    (hw8 : w ^ 2 ≤ 8) : -((y + j) / 2 * ((b ^ 2 - 4) + (y + j) ^ 2 / 4)) ≤ cS y j k w b ∧ cS y j k w b ≤ 0 := by
  have hb2 : 4 ≤ b ^ 2 := by nlinarith
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hw2 : 4 ≤ w ^ 2 := by nlinarith
  have hyj : 4 ≤ y * j := by nlinarith
  have a1 := mul_le_mul_of_nonneg_left hk8 (by linarith : 0 ≤ y)
  have a2 := mul_le_mul_of_nonneg_left hw8 (by linarith : 0 ≤ j)
  have a3 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y)
  have a4 := mul_le_mul_of_nonneg_left hw2 (by linarith : 0 ≤ j)
  have a5 := mul_nonneg (by linarith : 0 ≤ y + j) (by linarith : 0 ≤ b ^ 2 + y * j - 8)
  have a6 := mul_nonneg (by linarith : 0 ≤ y + j) (sq_nonneg (y - j))
  unfold cS
  constructor <;> nlinarith

/-- "This gives `-𝒮𝒰 ≤ (1 + b₀/4)𝒜`" -/
theorem pole_s (α y j k w b dy dj p₁ p : ℝ) (ha : 0.97499 < α) (ha1 : α < 0.974991) (h1 : 0 ≤ dy) (h2 : 0 ≤ dj)
    (h3 : dy ≤ 0.0664) (h4 : dj ≤ 0.0664) (hp : 2 ≤ p) (hpp : p ≤ p₁) (hp1 : p₁ < 2.47)
    (hj : 2 ≤ j) (hd : j ≤ y) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b) (hk8 : k ^ 2 ≤ 8) (hw8 : w ^ 2 ≤ 8) :
    -(cS y j k w b * cU α y j dy dj p p₁) ≤ (1 + (b ^ 2 - 4) / 4) * AA (y - j) := by
  have F := face_s α y j k w b (dy + dj) p₁ p ha ha1 (by linarith) (by linarith) hp hpp hp1 hj hd hk hw hb hk8 hw8
  have e : cS y j k w b * cU α y j dy dj p p₁
      = ((α - (dy + dj)) * S2 y j k w b * (1 / ((y + j - 2) * (y + j - p) * (y + j - p₁)))
       - (3 * α - (dy + dj)) * S2 y j k w b * (1 / ((y + j + 2) * (y + j + p) * (y + j + p₁)))) / 4 := by
    unfold cU; rw [Pi3_neg]; unfold cS S2 Pi3
    rw [show (2 + (y + j)) * (p + (y + j)) * (p₁ + (y + j)) = (y + j + 2) * (y + j + p) * (y + j + p₁) by ring]
    ring
  rw [e]; linarith

/-- "Indeed `-Π(d) ≥ 1/(2pp₁) ≥ -Π(-d)`, so `𝒱 ≥ ξ/(2pp₁)`, with `|ξ| ≤ 0.0664` and `2pp₁ ≥ 9.6`" -/
theorem cV_lower {α y j dy dj p p₁ : ℝ} (hα : 0.97499 < α) (h1 : 0 ≤ dy) (h2 : 0 ≤ dj) (h3 : dy ≤ 0.0664)
    (h4 : dj ≤ 0.0664) (hd : 0 ≤ y - j) (hd1 : y - j ≤ 5 / 6) (hp : 2 ≤ p) (hp1 : 2.4 < p₁) :
    1 / (2 * p * p₁) ≤ -Pi3 p p₁ (y - j) ∧ -Pi3 p p₁ (-(y - j)) ≤ 1 / (2 * p * p₁) ∧
    (dy - dj) / (2 * p * p₁) ≤ cV α y j dy dj p p₁ ∧ |dy - dj| ≤ 0.0664 ∧ 9.6 ≤ 2 * p * p₁ ∧
    -(0.07 / 9.6) ≤ cV α y j dy dj p p₁ := by
  have A : 1 / (2 * p * p₁) ≤ -Pi3 p p₁ (y - j) := by
    rw [Pi3_pos, neg_neg]
    apply one_div_le_one_div_of_le
    · have : 0 < 2 - (y - j) := by linarith
      have : 0 < p - (y - j) := by linarith
      have : 0 < p₁ - (y - j) := by linarith
      positivity
    · have : 0 ≤ p - (y - j) := by linarith
      have : 0 ≤ p₁ - (y - j) := by linarith
      gcongr <;> linarith
  have B : -Pi3 p p₁ (-(y - j)) ≤ 1 / (2 * p * p₁) := by
    rw [Pi3_neg, neg_neg]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> linarith
  have x1 : |dy - dj| ≤ 0.0664 := by rw [abs_le]; constructor <;> linarith
  have x2 := abs_le.1 x1
  have n : 9.6 ≤ 2 * p * p₁ := by nlinarith
  have C : (dy - dj) / (2 * p * p₁) ≤ cV α y j dy dj p p₁ := by
    unfold cV
    have t1 := mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ α + (dy - dj))
    have t2 := mul_le_mul_of_nonneg_left B (by linarith : 0 ≤ α - (dy - dj))
    have : (dy - dj) / (2 * p * p₁) = ((α + (dy - dj)) * (1 / (2 * p * p₁)) - (α - (dy - dj)) * (1 / (2 * p * p₁))) / 2 := by
      ring
    linarith
  refine ⟨A, B, C, x1, n, le_trans ?_ C⟩
  rw [neg_le, ← neg_div]
  exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) n

/-- "If `𝒱 < 0`, then … `𝒟 < 9`, and the loss is below `0.07`"; "`𝒟 ≤ 2√8 + 4d` and `-𝒟 ≤ 2√8 - 4d - d² + db₀/2`";
"`-𝒟 ≤ (1 + b₀/4)(5.7 - 4d - d²)`" -/
theorem cD_bounds {y j k w b : ℝ} (hj : 2 ≤ j) (hd : j ≤ y) (hk : 2 ≤ k) (hw : 2 ≤ w) (hb : 2 ≤ b) (hy : y ≤ √8)
    (hk8 : k ^ 2 ≤ 8) (hw8 : w ^ 2 ≤ 8) :
    cD y j k w b ≤ 2 * √8 + 4 * (y - j) ∧ cD y j k w b < 9 ∧
    -cD y j k w b ≤ 2 * √8 - 4 * (y - j) - (y - j) ^ 2 + (y - j) * (b ^ 2 - 4) / 2 ∧
    -cD y j k w b ≤ (1 + (b ^ 2 - 4) / 4) * (5.7 - 4 * (y - j) - (y - j) ^ 2) := by
  obtain ⟨d0, d1, d2, d3⟩ := d_range hj hd hy
  have s1 := sqrt8.2.2
  have s0 := sqrt8.1
  have hb2 : 4 ≤ b ^ 2 := by nlinarith
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hw2 : 4 ≤ w ^ 2 := by nlinarith
  have hyj : y * j ≤ 8 := by nlinarith
  have hyj2 : 2 * (2 + (y - j)) ≤ y * j := by nlinarith
  have a1 := mul_nonneg (by linarith : 0 ≤ j) (by linarith : 0 ≤ 4 - (k ^ 2 - w ^ 2))
  have a2 := mul_nonneg d0 (by linarith : 0 ≤ 12 - (k ^ 2 - b ^ 2 + y * j))
  have a3 := mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ k ^ 2 - 4)
  have a4 := mul_nonneg (by linarith : 0 ≤ j) (by linarith : 0 ≤ 8 - w ^ 2)
  have a5 := mul_le_mul_of_nonneg_left hyj2 d0
  have U : cD y j k w b ≤ 2 * √8 + 4 * (y - j) := by unfold cD; nlinarith
  have L : -cD y j k w b ≤ 2 * √8 - 4 * (y - j) - (y - j) ^ 2 + (y - j) * (b ^ 2 - 4) / 2 := by
    unfold cD; nlinarith
  refine ⟨U, by linarith, L, L.trans ?_⟩
  have : 0 ≤ (b ^ 2 - 4) * (5.7 - 6 * (y - j) - (y - j) ^ 2) := by
    apply mul_nonneg (by linarith)
    nlinarith
  nlinarith

/-- "the loss is below `0.07`" -/
theorem loss_small {D V : ℝ} (hD : D < 9) (hV : V < 0) (hV' : -(0.07 / 9.6) ≤ V) : -(D * V) < 0.07 := by
  norm_num at hV'
  nlinarith

/-- "because `(p-d)/(2-d) ≥ (p+d)/(2+d) ≥ 1`, and similarly for `p₁` and `2.4`" (`e = 2` and `e = 2.4`) -/
theorem factor_compare {e p d : ℝ} (hd : 0 ≤ d) (hde : d < e) (hp : e ≤ p) :
    (p + d) / (e + d) ≤ (p - d) / (e - d) ∧ 1 ≤ (p + d) / (e + d) := by
  have : 0 < e - d := by linarith
  have : 0 < e + d := by linarith
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [le_div_iff₀ (by linarith)]; linarith

/-- "multiply the difference of the two sides by `(1.53+d)²(4-d²)²(2.4²-d²)`, put `d = t/(1+t)` and multiply by
`(1+t)⁸`. This is a polynomial in `t` of degree `8`, and its coefficients are positive, at least `17, 181, 735, 1531,
1804, 1288, 666, 308, 84`." -/
theorem polynomial_eight {t : ℝ} (h : 0 ≤ t) (d : ℝ) (hd : d = t / (1 + t)) :
    (0.96 - (AA d + (5.7 - 4 * d - d ^ 2) * BB d)) * ((1.53 + d) ^ 2 * (4 - d ^ 2) ^ 2 * (2.4 ^ 2 - d ^ 2))
      * (1 + t) ^ 8 = 543111651/31250000 * t ^ 0 + 22680673893/125000000 * t ^ 1 + 3676357019/5000000 * t ^ 2 + 765864440549/500000000 * t ^ 3 + 180494948429/100000000 * t ^ 4 + 161038103979/125000000 * t ^ 5 + 20823787327/31250000 * t ^ 6 + 6163251851/20000000 * t ^ 7 + 42390645619/500000000 * t ^ 8 := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 ≤ d := by rw [hd]; positivity
  have h3 : d < 1 := by rw [hd, div_lt_one h1]; linarith
  have a1 : 2 - d ≠ 0 := by linarith
  have a2 : 2 + d ≠ 0 := by linarith
  have a3 : 2.4 - d ≠ 0 := by linarith
  have a4 : 2.4 + d ≠ 0 := by linarith
  have a5 : 1.53 + d ≠ 0 := by linarith
  have e : (0.96 - (AA d + (5.7 - 4 * d - d ^ 2) * BB d)) * ((1.53 + d) ^ 2 * (4 - d ^ 2) ^ 2 * (2.4 ^ 2 - d ^ 2))
      = 0.96 * ((1.53 + d) ^ 2 * (4 - d ^ 2) ^ 2 * (2.4 ^ 2 - d ^ 2))
        - 0.98 / 16 * (4 + d) ^ 3 * (2 - d) * (4 - d ^ 2) * (2.4 ^ 2 - d ^ 2)
        - (5.7 - 4 * d - d ^ 2) / 2 * (1.53 + d) ^ 2
          * (1.05 * (2 + d) ^ 2 * (2.4 + d) - 0.908 * (2 - d) ^ 2 * (2.4 - d)) := by
    unfold AA BB
    rw [show 4 - d ^ 2 = (2 - d) * (2 + d) by ring, show 2.4 ^ 2 - d ^ 2 = (2.4 - d) * (2.4 + d) by ring]
    field_simp
    ring
  rw [e, hd]
  field_simp
  ring

theorem polynomial_coefficients : (17:ℝ) < 543111651/31250000 ∧ (181:ℝ) < 22680673893/125000000 ∧ (735:ℝ) < 3676357019/5000000 ∧ (1531:ℝ) < 765864440549/500000000 ∧ (1804:ℝ) < 180494948429/100000000 ∧ (1288:ℝ) < 161038103979/125000000 ∧ (666:ℝ) < 20823787327/31250000 ∧ (308:ℝ) < 6163251851/20000000 ∧ (84:ℝ) < 42390645619/500000000 := by
  norm_num

/-! ### The two ends, reduced to `b = 2` -/

/-- "As a function of `b²`, `Φ` is concave since its second derivative is `-1/12 + α/(4b³) < 0`." -/
theorem Phi_in_b (α f₁ f₂ g g' x p q a z dx dq da dz : ℝ) : ∃ A B : ℝ, ∀ β : ℝ, 0 ≤ β →
    Phi α f₁ f₂ g g' x p q a (√β) z dx dq da dz = A + B * β - β ^ 2 / 24 - α * √β := by
  refine ⟨Phi α f₁ f₂ g g' x p q a 0 z dx dq da dz, Phi α f₁ f₂ g g' x p q a 1 z dx dq da dz
    - Phi α f₁ f₂ g g' x p q a 0 z dx dq da dz + 1 / 24 + α, fun β hβ => ?_⟩
  have s := sq_sqrt hβ
  generalize √β = b at *
  subst s
  unfold Phi EE hh
  simp only [div_eq_mul_inv]
  ring

theorem second_in_b (A B α : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun β : ℝ => A + B * β - β ^ 2 / 24 - α * √β) (B - b ^ 2 / 12 - α / (2 * b)) (b ^ 2) ∧
    HasDerivAt (fun β : ℝ => B - β / 12 - α / (2 * √β)) (-1 / 12 + α / (4 * b ^ 3)) (b ^ 2) := by
  have h : HasDerivAt (fun β : ℝ => √β) (1 / (2 * b)) (b ^ 2) := by
    have := hasDerivAt_sqrt (x := b ^ 2) (by positivity)
    rwa [sqrt_sq hb.le] at this
  constructor
  · refine ((((hasDerivAt_id (b ^ 2)).const_mul B).const_add A).sub ((hasDerivAt_pow 2 (b ^ 2)).div_const 24)
      |>.sub (h.const_mul α)).congr_deriv ?_
    norm_num; ring
  · have h2 := ((h.const_mul 2).inv (by rw [sqrt_sq hb.le]; positivity)).const_mul α
    refine ((((hasDerivAt_id (b ^ 2)).div_const 12).const_sub B).sub h2).congr_deriv ?_
    rw [sqrt_sq hb.le]; field_simp; ring

theorem second_in_b_neg {α b : ℝ} (hα : α < 0.974991) (hb : 2 ≤ b) : -1 / 12 + α / (4 * b ^ 3) < 0 := by
  have : 2 ^ 3 ≤ b ^ 3 := by gcongr
  have : α / (4 * b ^ 3) < 1 / 12 := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- `B(y,j) = y² + j² + 12 C_{yj}` -/
noncomputable def Bf (α dy dj p y j : ℝ) : ℝ := y ^ 2 + j ^ 2 + 12 * Cf α dy dj p y j

/-- "Its chord from `b² = 4` to `b² = ℓ_max²` has the slope
`(1/24)(B(x,q) + B(z,a) - 2p² - 4 - ℓ_max²) - α/(2+ℓ_max) - φ₁/2`" (any upper end `t`; the text also uses `ℓ₊`) -/
theorem chord_slope_b (α f₁ f₂ g g' x p q a t z dx dq da dz : ℝ) (hp : p ≠ 0) (ht : 2 < t) (h1 : rr p x q ≠ 0)
    (h2 : rr p z a ≠ 0) :
    (Phi α f₁ f₂ g g' x p q a t z dx dq da dz - Phi α f₁ f₂ g g' x p q a 2 z dx dq da dz) / (t ^ 2 - 4)
      = 1 / 24 * (Bf α dx dq p x q + Bf α dz da p z a - 2 * p ^ 2 - 4 - t ^ 2) - α / (2 + t) - f₁ / 2 := by
  have n1 : t ^ 2 - 4 ≠ 0 := by nlinarith
  have n2 : 2 + t ≠ 0 := by linarith
  rw [h_factor _ _ _ _ _ _ _ _ _ t _ _ _ _ _ hp h1 h2, h_factor _ _ _ _ _ _ _ _ _ 2 _ _ _ _ _ hp h1 h2,
    div_eq_iff n1]
  have e1 : EE x p q a t z = EE x p q a 2 z
      + (t ^ 2 - 4) * (x ^ 2 + q ^ 2 + z ^ 2 + a ^ 2 - 2 * p ^ 2 - 4 - t ^ 2) / 4 := by unfold EE; ring
  have e2 : hh x p q a t z = hh x p q a 2 z - (t ^ 2 - 4) / 2 := by unfold hh; ring
  have e3 : (t ^ 2 - 4) * (α / (2 + t)) = α * (t - 2) := by field_simp; ring
  rw [e1, e2]; unfold Bf
  generalize Cf α dx dq p x q = C1
  generalize Cf α dz da p z a = C2
  have e4 : α * t * (1 - t / p) = α * t - α * t ^ 2 / p := by ring
  have e5 : α * 2 * (1 - 2 / p) = α * 2 - α * 4 / p := by ring
  rw [e4, e5]
  linear_combination e3

/-- the partial derivatives of `B`, with `C_{yj}` in the second form of (slacks) -/
noncomputable def Bs (α dy dj p y j : ℝ) : ℝ := y ^ 2 + j ^ 2 + 12 * (1 / 2 * ((α - (dy + dj)) / (y + j - p)
  + (3 * α - (dy + dj)) / (y + j + p) + (α + (dy - dj)) / (p - (y - j)) + (α - (dy - dj)) / (p + (y - j))) - α / p)
noncomputable def By (α dy dj p y j : ℝ) : ℝ := 2 * y + 6 * (-((α - (dy + dj)) / (y + j - p) ^ 2)
  - (3 * α - (dy + dj)) / (y + j + p) ^ 2 + (α + (dy - dj)) / (p - (y - j)) ^ 2 - (α - (dy - dj)) / (p + (y - j)) ^ 2)
noncomputable def Bj (α dy dj p y j : ℝ) : ℝ := 2 * j + 6 * (-((α - (dy + dj)) / (y + j - p) ^ 2)
  - (3 * α - (dy + dj)) / (y + j + p) ^ 2 - (α + (dy - dj)) / (p - (y - j)) ^ 2 + (α - (dy - dj)) / (p + (y - j)) ^ 2)

theorem Bf_eq (α dy dj p y j : ℝ) (hp : p ≠ 0) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0) : Bf α dy dj p y j = Bs α dy dj p y j := by
  unfold Bf Bs Cf; rw [slacks_printed α dy dj p y j hp h1 h2 h3 h4]

theorem pole_deriv {ℓ : ℝ → ℝ} {c e t : ℝ} (h : HasDerivAt ℓ e t) (h0 : ℓ t ≠ 0) :
    HasDerivAt (fun s => c / ℓ s) (-(c * e / ℓ t ^ 2)) t := by
  refine ((h.inv h0).const_mul c).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · field_simp
  · exact Filter.Eventually.of_forall fun s => by simp [div_eq_mul_inv]

theorem B_partials (α dy dj p y j : ℝ) (h1 : y + j - p ≠ 0) (h2 : y + j + p ≠ 0)
    (h3 : p - (y - j) ≠ 0) (h4 : p + (y - j) ≠ 0) :
    HasDerivAt (fun y => Bs α dy dj p y j) (By α dy dj p y j) y ∧
    HasDerivAt (fun j => Bs α dy dj p y j) (Bj α dy dj p y j) j := by
  constructor
  · have i := hasDerivAt_id y
    have a1 := pole_deriv (c := α - (dy + dj)) ((i.add_const j).sub_const p) h1
    have a2 := pole_deriv (c := 3 * α - (dy + dj)) ((i.add_const j).add_const p) h2
    have a3 := pole_deriv (c := α + (dy - dj)) ((i.sub_const j).const_sub p) h3
    have a4 := pole_deriv (c := α - (dy - dj)) ((i.sub_const j).const_add p) h4
    refine (((hasDerivAt_pow 2 y).add_const (j ^ 2)).add
      (((((a1.add a2).add a3).add a4).const_mul (1 / 2)).sub_const (α / p) |>.const_mul 12)).congr_deriv ?_
    unfold By; simp only [id]; norm_num; ring
  · have i := hasDerivAt_id j
    have a1 := pole_deriv (c := α - (dy + dj)) ((i.const_add y).sub_const p) h1
    have a2 := pole_deriv (c := 3 * α - (dy + dj)) ((i.const_add y).add_const p) h2
    have a3 := pole_deriv (c := α + (dy - dj)) ((i.const_sub y).const_sub p) h3
    have a4 := pole_deriv (c := α - (dy - dj)) ((i.const_sub y).const_add p) h4
    refine (((hasDerivAt_pow 2 j).const_add (y ^ 2)).add
      (((((a1.add a2).add a3).add a4).const_mul (1 / 2)).sub_const (α / p) |>.const_mul 12)).congr_deriv ?_
    unfold Bj; simp only [id]; norm_num; ring

/-- "its partial derivatives at `(ℓ₋,2)` and at `(2,2)` exceed `0.9`", for `p = 2` and `p = ℓ₊` -/
theorem partials_large {α dx dz da : ℝ} (h0 : 0.97499 < α) (h1 : α < 0.974991) (x0 : 0 ≤ dx) (x1 : dx ≤ 0.0664)
    (z0 : 0 ≤ dz) (z1 : dz ≤ 0.0385) (a0 : 0 ≤ da) (a1 : da ≤ 0.026) :
    (0.9 < By α dx 0 2 2.463 2 ∧ 0.9 < Bj α dx 0 2 2.463 2) ∧
    (0.9 < By α dx 0 2.464 2.463 2 ∧ 0.9 < Bj α dx 0 2.464 2.463 2) ∧
    (0.9 < By α dz da 2 2 2 ∧ 0.9 < Bj α dz da 2 2 2) ∧
    (0.9 < By α dz da 2.464 2 2 ∧ 0.9 < Bj α dz da 2.464 2 2) := by
  unfold By Bj
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith

theorem recip_convex {t₁ t₂ a b c : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hc : 0 ≤ c) : c / (a * t₁ + b * t₂) ≤ a * (c / t₁) + b * (c / t₂) := by
  obtain rfl : b = 1 - a := by linarith
  have h : 0 < a * t₁ + (1 - a) * t₂ := by
    rcases ha.eq_or_lt with h | h
    · subst h; linarith
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  have e : a * (c / t₁) + (1 - a) * (c / t₂) - c / (a * t₁ + (1 - a) * t₂)
      = c * (a * (1 - a) * (t₁ - t₂) ^ 2) / (t₁ * t₂ * (a * t₁ + (1 - a) * t₂)) := by
    field_simp; ring
  have : 0 ≤ c * (a * (1 - a) * (t₁ - t₂) ^ 2) / (t₁ * t₂ * (a * t₁ + (1 - a) * t₂)) := by positivity
  linarith

/-- "For each choice `B` is convex by (slacks)" -/
theorem B_convex {α dy dj p : ℝ} (n1 : 0 ≤ α - (dy + dj)) (n2 : 0 ≤ 3 * α - (dy + dj)) (n3 : 0 ≤ α + (dy - dj))
    (n4 : 0 ≤ α - (dy - dj)) (hp : 0 < p) :
    ConvexOn ℝ {v : ℝ × ℝ | 0 < v.1 + v.2 - p ∧ 0 < p - (v.1 - v.2) ∧ 0 < p + (v.1 - v.2)}
      (fun v => Bs α dy dj p v.1 v.2) := by
  have mix : ∀ {s t a b : ℝ}, 0 < s → 0 < t → 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < a * s + b * t := by
    intro s t a b hs ht ha hb hab
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos h hs; have := mul_nonneg hb ht.le; linarith
  constructor
  · rintro ⟨y, j⟩ ⟨u1, u2, u3⟩ ⟨y', j'⟩ ⟨v1, v2, v3⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    have w1 := mix u1 v1 ha hb hab
    have w2 := mix u2 v2 ha hb hab
    have w3 := mix u3 v3 ha hb hab
    have e : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨y, j⟩ ⟨u1, u2, u3⟩ ⟨y', j'⟩ ⟨v1, v2, v3⟩ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    have e : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
    have c1 := recip_convex u1 v1 ha hb hab n1
    have c2 := recip_convex (show 0 < y + j + p by linarith) (show 0 < y' + j' + p by linarith) ha hb hab n2
    have c3 := recip_convex u2 v2 ha hb hab n3
    have c4 := recip_convex u3 v3 ha hb hab n4
    rw [show a * (y + j - p) + b * (y' + j' - p) = a * y + b * y' + (a * j + b * j') - p by linear_combination -e] at c1
    rw [show a * (y + j + p) + b * (y' + j' + p) = a * y + b * y' + (a * j + b * j') + p by linear_combination e] at c2
    rw [show a * (p - (y - j)) + b * (p - (y' - j')) = p - (a * y + b * y' - (a * j + b * j')) by linear_combination e] at c3
    rw [show a * (p + (y - j)) + b * (p + (y' - j')) = p + (a * y + b * y' - (a * j + b * j')) by linear_combination e] at c4
    have q : ∀ s t : ℝ, (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
      intro s t
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - t))]
    have q1 := q y y'
    have q2 := q j j'
    have e2 : a * (α / p) + b * (α / p) = α / p := by rw [← add_mul, hab, one_mul]
    unfold Bs
    linarith

/-- "The slopes of `Φ(2)` and `Φ̄` are both positive": `0.09`, `-0.051` in the general range, `0.082`, `-0.034` in
the short range -/
theorem slopes_positive : (0:ℝ) < (2 * 0.09 + 2.464 * -0.051) / (2 + 2.464) ∧
    (0:ℝ) < (2 * 0.082 + 2.464 * -0.034) / (2 + 2.464) := by norm_num

/-! ### The two ends at `b = 2` -/

/-- "`|Y| ≤ 4 ≤ p²` and `|X| ≤ max(x²,q²) - 4`, so `4h ≥ 8 - p² > 0` when `b = 2`" -/
theorem h_positive {p x q a z : ℝ} (hp : 2 ≤ p) (hp1 : p ≤ 2.464) (hx : Dom x) (hq : Dom q) (ha : Dom a) (hz : Dom z) :
    |z ^ 2 - a ^ 2| ≤ 4 ∧ 4 ≤ p ^ 2 ∧ |x ^ 2 - q ^ 2| ≤ max (x ^ 2) (q ^ 2) - 4 ∧
    8 - p ^ 2 ≤ 4 * hh x p q a 2 z ∧ 0 < 8 - p ^ 2 := by
  have sq : ∀ {t : ℝ}, Dom t → 4 ≤ t ^ 2 := fun h => by nlinarith [h.1]
  have x4 := sq hx; have q4 := sq hq; have a4 := sq ha; have z4 := sq hz
  have p4 : 4 ≤ p ^ 2 := by nlinarith
  have Y : |z ^ 2 - a ^ 2| ≤ 4 := by rw [abs_le]; constructor <;> linarith [ha.2, hz.2]
  have X : |x ^ 2 - q ^ 2| ≤ max (x ^ 2) (q ^ 2) - 4 := by
    rw [abs_le]; constructor <;> linarith [le_max_left (x ^ 2) (q ^ 2), le_max_right (x ^ 2) (q ^ 2)]
  refine ⟨Y, p4, X, ?_, by nlinarith⟩
  rw [four_h (by linarith)]
  have k : -(x ^ 2 + q ^ 2 - 8) ≤ (x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2) / p ^ 2 := by
    have h1 := abs_diff_le hx hq
    have h2 : |(x ^ 2 - q ^ 2) * (z ^ 2 - a ^ 2) / p ^ 2| ≤ x ^ 2 + q ^ 2 - 8 := by
      rw [abs_div, abs_mul, abs_of_pos (show 0 < p ^ 2 by linarith), div_le_iff₀ (by linarith)]
      exact mul_le_mul h1 (Y.trans p4) (abs_nonneg _) (by linarith)
    exact (abs_le.1 h2).1
  linarith

/-- "`m y max(y-P,0) ≤ 0.011(y²-4)²` by `(y-2)² ≥ 2.08(y-P)`" (the first is `drop_cost`) -/
theorem sq_ge (y : ℝ) : 2.08 * (y - 2.52) ≤ (y - 2) ^ 2 := by nlinarith [sq_nonneg (y - 3.04)]

/-- formula (interpolation) as printed: up to an affine function of `y²`, with `s = j+p`, `d = j-p`, `k`, `w` the
opposite edges of `y`, `j`; `γ_y` is `g`. -/
theorem interpolation_printed (α f₁ f₂ g g' p j k w dy dj dw dk : ℝ) (hp : p ≠ 0) : ∃ A B : ℝ, ∀ y : ℝ,
    y + (j - p) ≠ 0 → y - (j - p) ≠ 0 → y + (j + p) ≠ 0 → (j + p) - y ≠ 0 →
    Phi α f₁ f₂ g g' y p j w 2 k dy dj dw dk = A + B * y ^ 2 + (f₂ * g / (8 * p ^ 2) * y ^ 4
      - Hm p j k w / 4 * ((α - (dy + dj)) / (y + (j - p)) + (α - (dy - dj)) / (y - (j - p)))
      - Hp p j k w / 4 * ((3 * α - (dy + dj)) / (y + (j + p)) + (α + (dy - dj)) / ((j + p) - y))) := by
  refine ⟨rest α f₁ f₂ g g' 0 p j k w dk dw + (α * j * p + α * k ^ 2 - 4 * α - dj * j * p) / p,
    rest α f₁ f₂ g g' 1 p j k w dk dw - rest α f₁ f₂ g g' 0 p j k w dk dw, fun y h1 h2 h3 h4 => ?_⟩
  have r := rest_chord α f₁ f₂ g g' y 0 1 p j k w dk dw
  rw [Phi_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp, Ends.face_eq α y p j k w dy dj hp h1 (by rwa [← sub_eq_add_neg]) h3
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 (sub_ne_zero.1 h4).symm)]
  have e : 1 / (y + -(j + p)) = -(1 / ((j + p) - y)) := by
    rw [show y + -(j + p) = -((j + p) - y) by ring, div_neg]
  rw [e, ← sub_eq_add_neg y (j - p)]
  linear_combination -r

/-- `H_±` as printed -/
theorem H_printed (p j k w : ℝ) :
    Hp p j k w = j * (j + p) + (1 + j / p) * k ^ 2 - j / p * w ^ 2 - 4 ∧
    Hm p j k w = j * (j - p) + (1 - j / p) * k ^ 2 + j / p * w ^ 2 - 4 := ⟨rfl, rfl⟩

/-- "Here `H₊ ≥ j(j+p-4/p) > 0`, and `H₋ ≥ (j-p)(j-4/p) ≥ 0` if `j ≥ p`. Otherwise `H₋ ≥ j(j-p) ≥ -0.928`." -/
theorem H_bounds {p j k w : ℝ} (hp : 2 ≤ p) (hp1 : p ≤ 2.464) (hj : 2 ≤ j) (hk : Dom k) (hw : Dom w) :
    j * (j + p - 4 / p) ≤ Hp p j k w ∧ 0 < j * (j + p - 4 / p) ∧
    (p ≤ j → (j - p) * (j - 4 / p) ≤ Hm p j k w ∧ 0 ≤ (j - p) * (j - 4 / p)) ∧
    (j ≤ p → j * (j - p) ≤ Hm p j k w ∧ -0.928 ≤ j * (j - p)) := by
  have p0 : 0 < p := by linarith
  have k4 : 4 ≤ k ^ 2 := by nlinarith [hk.1]
  have w4 : 4 ≤ w ^ 2 := by nlinarith [hw.1]
  have r0 : 0 ≤ j / p := by positivity
  have r1 : 4 / p ≤ 2 := by rw [div_le_iff₀ p0]; linarith
  have u : j / p * p = j := by field_simp
  have v : j * (4 / p) = 4 * (j / p) := by ring
  have v2 : p * (4 / p) = 4 := by field_simp
  refine ⟨?_, ?_, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have a1 := mul_le_mul_of_nonneg_left k4 (by linarith : 0 ≤ 1 + j / p)
    have a2 := mul_le_mul_of_nonneg_left hw.2 r0
    unfold Hp; linarith
  · exact mul_pos (by linarith) (by linarith)
  · have a0 : 1 ≤ j / p := by rwa [le_div_iff₀ p0, one_mul]
    have a1 := mul_le_mul_of_nonneg_left hk.2 (by linarith : 0 ≤ j / p - 1)
    have a2 := mul_le_mul_of_nonneg_left w4 r0
    unfold Hm; nlinarith
  · exact mul_nonneg (by linarith) (by linarith)
  · have a0 : j / p ≤ 1 := by rwa [div_le_iff₀ p0, one_mul]
    have a1 := mul_le_mul_of_nonneg_left k4 (by linarith : 0 ≤ 1 - j / p)
    have a2 := mul_le_mul_of_nonneg_left w4 r0
    unfold Hm; linarith
  · nlinarith

/-- "Half the second derivative of `1/(y+d)`" in the variable `y²` "equals `(3y+d)/(8y³(y+d)³)`" -/
theorem half_second (d : ℝ) {y : ℝ} (hy : 0 < y) (h : y + d ≠ 0) :
    HasDerivAt (fun Y : ℝ => 1 / (√Y + d)) (-(1 / (2 * y * (y + d) ^ 2))) (y ^ 2) ∧
    HasDerivAt (fun Y : ℝ => -(1 / (2 * √Y * (√Y + d) ^ 2))) (2 * ((3 * y + d) / (8 * y ^ 3 * (y + d) ^ 3))) (y ^ 2) := by
  have s : √(y ^ 2) = y := sqrt_sq hy.le
  have hs : HasDerivAt (fun β : ℝ => √β) (1 / (2 * y)) (y ^ 2) := by
    have := hasDerivAt_sqrt (x := y ^ 2) (by positivity)
    rwa [s] at this
  constructor
  · refine (pole_deriv (c := 1) (hs.add_const d) (by rwa [s])).congr_deriv ?_
    rw [s]; field_simp
  · refine (pole_deriv (c := 1) ((hs.const_mul 2).mul ((hs.add_const d).pow 2)) ?_).neg.congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.pow_apply, s]; positivity
    · simp only [Pi.mul_apply, Pi.pow_apply, s]; norm_num; field_simp; ring

/-- "The four reciprocals are convex in `y²`, since `3y > s`": half the second derivatives of `1/(y±d)`, `1/(y+s)` and
`1/(s-y)` are positive for `s = j+p`, `d = j-p` -/
theorem reciprocals_convex {y j p : ℝ} (hy : Dom y) (hj : Dom j) (hp : 2 ≤ p) (hp1 : p ≤ 2.464) :
    j + p < 3 * y ∧ 0 < (3 * y + (j - p)) / (8 * y ^ 3 * (y + (j - p)) ^ 3) ∧
    0 < (3 * y - (j - p)) / (8 * y ^ 3 * (y - (j - p)) ^ 3) ∧ 0 < (3 * y + (j + p)) / (8 * y ^ 3 * (y + (j + p)) ^ 3) ∧
    0 < -((3 * y - (j + p)) / (8 * y ^ 3 * (y - (j + p)) ^ 3)) := by
  have j8 : j < 2.8285 := by nlinarith [hj.1, hj.2]
  have y8 : y < 2.8285 := by nlinarith [hy.1, hy.2]
  have y2 := hy.1
  have j2 := hj.1
  have a0 : 0 < y := by linarith
  have a1 : 0 < y + (j - p) := by linarith
  have a2 : 0 < y - (j - p) := by linarith
  have a3 : 0 < (j + p) - y := by linarith
  have a4 : 0 < 3 * y - (j + p) := by linarith
  have a5 : 0 < 3 * y + (j - p) := by linarith
  have a6 : 0 < 3 * y - (j - p) := by linarith
  refine ⟨by linarith, by positivity, by positivity, by positivity, ?_⟩
  rw [show (y - (j + p)) ^ 3 = -((j + p) - y) ^ 3 by ring, mul_neg, div_neg, neg_neg]
  positivity

/-- "Its sum with the value for `-d` decreases in `y` and increases in `|d|`, by the power series in `d/y`." -/
theorem sum_monotone {y y' d d' : ℝ} (hy : 0 < y') (h : y' ≤ y) (hd : 0 ≤ d) (hdd : d ≤ d') (hd' : d' < y') :
    (3 * y + d) / (8 * y ^ 3 * (y + d) ^ 3) + (3 * y + -d) / (8 * y ^ 3 * (y + -d) ^ 3)
      ≤ (3 * y' + d') / (8 * y' ^ 3 * (y' + d') ^ 3) + (3 * y' + -d') / (8 * y' ^ 3 * (y' + -d') ^ 3) := by
  have form : ∀ {y d : ℝ}, 0 ≤ d → d < y → (3 * y + d) / (8 * y ^ 3 * (y + d) ^ 3) + (3 * y + -d) / (8 * y ^ 3 * (y + -d) ^ 3)
      = (6 + 12 * (d / y) ^ 2 - 2 * (d / y) ^ 4) / (8 * y ^ 5 * (1 - (d / y) ^ 2) ^ 3) := by
    intro y d h1 h2
    have y0 : 0 < y := by linarith
    have a1 : y + d ≠ 0 := by linarith
    have a2 : y + -d ≠ 0 := by linarith
    have a3 : 1 - (d / y) ^ 2 = (y + d) * (y + -d) / y ^ 2 := by field_simp; ring
    rw [a3]; field_simp; ring
  have y0 : 0 < y := by linarith
  rw [form hd (by linarith), form (hd.trans hdd) hd']
  have q0 : 0 ≤ d / y := by positivity
  have q1 : d / y ≤ d' / y' := by gcongr; linarith
  have q2 : d' / y' < 1 := by rwa [div_lt_one hy]
  generalize d / y = u at *
  generalize d' / y' = v at *
  have uv : u ^ 2 ≤ v ^ 2 := by gcongr
  have v1 : v ^ 2 < 1 := by nlinarith
  have m1 : 6 + 12 * u ^ 2 - 2 * u ^ 4 ≤ 6 + 12 * v ^ 2 - 2 * v ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 uv) (by linarith : 0 ≤ 12 - 2 * (u ^ 2 + v ^ 2))]
  have m2 : 0 ≤ 6 + 12 * v ^ 2 - 2 * v ^ 4 := by nlinarith [sq_nonneg v]
  have m3 : 0 < 1 - v ^ 2 := by linarith
  apply div_le_div₀ m2 m1 (by positivity)
  gcongr

/-- "Use `y = 2`, `|d| = .464` and both numerators at most `α`": the pole part, with `φ₂γ_y/(8p²)`, stays below
`0.0127` at `p = ℓ₊`; at `p = 2` only the first term is left and stays below `0.0087`; "If `δ_j > 0` one numerator can
reach `1.05`, but then `-H₋ < .0025`"; `0.0052` in the last range. -/
theorem curvature_numbers {α f₂ : ℝ} (ha : α < 0.974991) (hf : f₂ < 0.212722) :
    f₂ * (13 / 10) / (8 * 2 ^ 2) < 0.0087 ∧
    f₂ * (13 / 10) / (8 * 2.464 ^ 2) + 0.928 / 4 * (α * ((3 * 2 + 0.464) / (8 * 2 ^ 3 * (2 + 0.464) ^ 3)
      + (3 * 2 + -0.464) / (8 * 2 ^ 3 * (2 + -0.464) ^ 3))) < 0.0127 ∧
    f₂ * (13 / 10) / (8 * 2.464 ^ 2) + 0.0025 / 4 * (1.05 * ((3 * 2 + 0.464) / (8 * 2 ^ 3 * (2 + 0.464) ^ 3)
      + (3 * 2 + -0.464) / (8 * 2 ^ 3 * (2 + -0.464) ^ 3))) < 0.0127 ∧
    (2 * 0.0087 + 2.464 * 0.0127) / (2 + 2.464) < (0.011:ℝ) ∧ f₂ * (10 / 13) / (8 * 2 ^ 2) < 0.0052 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- "A function of `y²` on `[c₁,c₂]` whose half second derivative is at most `ϰ` lies above its chord minus
`ϰ(y²-c₁)(c₂-y²)`." -/
theorem chord_of_curvature {f f' f'' : ℝ → ℝ} {c₁ c₂ κ Y : ℝ} (h12 : c₁ < c₂)
    (h1 : ∀ t ∈ Set.Icc c₁ c₂, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Set.Icc c₁ c₂, HasDerivAt f' (f'' t) t)
    (hκ : ∀ t ∈ Set.Icc c₁ c₂, f'' t / 2 ≤ κ) (hY : Y ∈ Set.Icc c₁ c₂) :
    ((c₂ - Y) * f c₁ + (Y - c₁) * f c₂) / (c₂ - c₁) - κ * (Y - c₁) * (c₂ - Y) ≤ f Y := by
  have C : ConvexOn ℝ (Set.Icc c₁ c₂) (fun t => κ * t ^ 2 - f t) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => κ * (2 * t) - f' t) (f'' := fun t => κ * 2 - f'' t)
      (convex_Icc _ _) ?_ ?_ ?_ ?_
    · intro t ht
      exact (((hasDerivAt_pow 2 t).const_mul κ).sub (h1 t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht := interior_subset ht
      refine (((hasDerivAt_pow 2 t).const_mul κ).sub (h1 t ht)).hasDerivWithinAt.congr_deriv ?_
      norm_num
    · intro t ht
      have ht := interior_subset ht
      refine ((((hasDerivAt_id t).const_mul 2).const_mul κ).sub (h2 t ht)).hasDerivWithinAt.congr_deriv ?_
      norm_num
    · intro t ht
      have := hκ t (interior_subset ht); linarith
  have d : 0 < c₂ - c₁ := by linarith
  have k := C.2 (Set.left_mem_Icc.2 h12.le) (Set.right_mem_Icc.2 h12.le)
    (div_nonneg (sub_nonneg.2 hY.2) d.le) (div_nonneg (sub_nonneg.2 hY.1) d.le) (by field_simp; ring)
  have e : (c₂ - Y) / (c₂ - c₁) * c₁ + (Y - c₁) / (c₂ - c₁) * c₂ = Y := by field_simp; ring
  simp only [smul_eq_mul] at k
  rw [e] at k
  have e2 : (c₂ - Y) / (c₂ - c₁) * (κ * c₁ ^ 2 - f c₁) + (Y - c₁) / (c₂ - c₁) * (κ * c₂ ^ 2 - f c₂) - κ * Y ^ 2
      = κ * (Y - c₁) * (c₂ - Y) - ((c₂ - Y) * f c₁ + (Y - c₁) * f c₂) / (c₂ - c₁) := by
    field_simp; ring
  linarith

/-! ### The three ranges -/

/-- general range: "Interpolation in `x` and `q` costs less than `0.015`", in both pieces of the range of `x`; an
interpolation on `[c₁,c₂]` costs at most `0.011(c₂-c₁)²/4` (`ch_le`). -/
theorem cost_general : 0.011 * ((2.651 ^ 2 - 2.463 ^ 2) ^ 2 / 4) + 0.011 * ((2.464 ^ 2 - 2 ^ 2) ^ 2 / 4) < (0.015:ℝ) ∧
    0.011 * ((8 - 2.651 ^ 2) ^ 2 / 4) + 0.011 * ((2.464 ^ 2 - 2 ^ 2) ^ 2 / 4) < (0.015:ℝ) := by norm_num

/-- "For `y = z,a` interpolation and the omitted `δ_y` together cost at most `0.044(y²-4)`" -/
theorem cost_za {y c : ℝ} (hy : 2 ≤ y) (hc : c ≤ 8) :
    0.011 * ((y ^ 2 - 4) * (c - y ^ 2)) + 0.011 * (y ^ 2 - 4) ^ 2 ≤ 0.044 * (y ^ 2 - 4) := by
  have : 0 ≤ y ^ 2 - 4 := by nlinarith
  nlinarith [mul_nonneg this (by linarith : 0 ≤ 8 - c)]

/-- short range: "So `Φ(2) > 0.15` and `Φ̄ > -0.10 + 0.136 (x²-4)/(ℓ₊²-4)`": the arithmetic from the corner values
`0.206`, `-0.0453`, `0.0909` and the cost `0.048`; `t = (x²-4)/(ℓ₊²-4)` -/
theorem short_numbers {t : ℝ} (h0 : 0 ≤ t) : (0.15:ℝ) < 0.206 - 0.048 ∧
    -0.10 + 0.136 * t < (1 - t) * -0.0453 + t * 0.0909 - 0.048 := by
  constructor
  · norm_num
  · nlinarith

/-- "`(ℓ₊-2)(K(2)+K(x)) = 4(ℓ₊-x)Φ(2) + (2+ℓ₊)(x-2)Φ̄`", and in the other ranges `K(2)+K(p̄) = (2+p₁)Φ̄`; here
`A = Φ(2)`, `B = Φ(p₁)`, `Φ̄ = (2A+p₁B)/(2+p₁)` -/
theorem K_sum {p₁ : ℝ} (h : 2 < p₁) (A B x : ℝ) :
    (p₁ - 2) * (Kf p₁ A B 2 + Kf p₁ A B x)
      = 4 * (p₁ - x) * A + (2 + p₁) * (x - 2) * ((2 * A + p₁ * B) / (2 + p₁)) ∧
    Kf p₁ A B 2 + Kf p₁ A B p₁ = (2 + p₁) * ((2 * A + p₁ * B) / (2 + p₁)) := by
  have : p₁ - 2 ≠ 0 := by linarith
  have : 2 + p₁ ≠ 0 := by linarith
  unfold Kf
  constructor <;> field_simp <;> ring

/-- "by `x²-4 ≥ 4(x-2)`. The lower bound is then a quadratic polynomial in `x` with negative discriminant." With
`u = x - 2` it is `c u² + b u + a`. -/
theorem short_positive {x A F : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 2.464) (hA : 0.15 < A)
    (hF : -0.10 + 0.136 * ((x ^ 2 - 4) / (2.464 ^ 2 - 4)) < F) :
    4 * (x - 2) ≤ x ^ 2 - 4 ∧
    4 * (2.464 - x) * 0.15 + (2 + 2.464) * (x - 2) * (-0.10 + 0.136 * (4 * (x - 2) / (2.464 ^ 2 - 4)))
      ≤ 4 * (2.464 - x) * A + (2 + 2.464) * (x - 2) * F ∧
    4 * (2.464 - x) * 0.15 + (2 + 2.464) * (x - 2) * (-0.10 + 0.136 * (4 * (x - 2) / (2.464 ^ 2 - 4)))
      = 4.464 * 0.544 / (2.464 ^ 2 - 4) * (x - 2) ^ 2 - 1.0464 * (x - 2) + 0.2784 ∧
    1.0464 ^ 2 - 4 * (4.464 * 0.544 / (2.464 ^ 2 - 4)) * 0.2784 < (0:ℝ) ∧
    0 < 4 * (2.464 - x) * A + (2 + 2.464) * (x - 2) * F := by
  have a1 : 4 * (x - 2) ≤ x ^ 2 - 4 := by nlinarith
  have a2 : -0.10 + 0.136 * (4 * (x - 2) / (2.464 ^ 2 - 4)) ≤ F := by
    refine le_trans ?_ hF.le
    gcongr
  have a3 : 4 * (2.464 - x) * 0.15 + (2 + 2.464) * (x - 2) * (-0.10 + 0.136 * (4 * (x - 2) / (2.464 ^ 2 - 4)))
      ≤ 4 * (2.464 - x) * A + (2 + 2.464) * (x - 2) * F := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hA.le (by linarith)
    · exact mul_le_mul_of_nonneg_left a2 (by linarith)
  have a4 : 4 * (2.464 - x) * 0.15 + (2 + 2.464) * (x - 2) * (-0.10 + 0.136 * (4 * (x - 2) / (2.464 ^ 2 - 4)))
      = 4.464 * 0.544 / (2.464 ^ 2 - 4) * (x - 2) ^ 2 - 1.0464 * (x - 2) + 0.2784 := by ring
  refine ⟨a1, a3, a4, by norm_num, lt_of_lt_of_le ?_ a3⟩
  rw [a4]
  norm_num
  nlinarith [sq_nonneg (x - 2 - 0.446)]


end Printed
end VolSpoke
end KeplerHand
