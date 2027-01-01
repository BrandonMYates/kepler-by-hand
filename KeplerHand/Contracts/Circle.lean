module

public import KeplerHand.Statements

/-! Contracts of part Ch2A: the reduction at a fixed circle (Chapter 2, Section 3), stated for
any edge functions, so that Chapters 3, 6, 8 and the insertion chapter can use it too.

The plane height is `h`. The planar angles of the chord triangle are `π/2 - xᵢ`. -/

@[expose] public section

open Filter Topology
namespace KeplerHand

/-- `S = h² + (1-h²) sin² x` -/
noncomputable def circS (h x : ℝ) : ℝ := h ^ 2 + (1 - h ^ 2) * Real.sin x ^ 2
/-- the dot `t = 1 - 2 (1-h²) cos² x = 2 S - 1` -/
noncomputable def circT (h x : ℝ) : ℝ := 1 - 2 * (1 - h ^ 2) * Real.cos x ^ 2
/-- the signed angle `β = arctan (tan x / h)` -/
noncomputable def circB (h x : ℝ) : ℝ := Real.arctan (Real.tan x / h)

/-- complements of the planar angles of a triangle -/
def IsComp (x₁ x₂ x₃ : ℝ) : Prop :=
  |x₁| < Real.pi / 2 ∧ |x₂| < Real.pi / 2 ∧ |x₃| < Real.pi / 2 ∧ x₁ + x₂ + x₃ = Real.pi / 2

/-- Every spherical triangle of height at least `h₀` comes from a circle. -/
def CircleExists : Prop := ∀ h₀ t₁ t₂ t₃ : ℝ, 0 < h₀ → h₀ < 1 → t₁ < 1 → t₂ < 1 → t₃ < 1 →
  HeightGe h₀ t₁ t₂ t₃ → ∃ h x₁ x₂ x₃, h₀ ≤ h ∧ h < 1 ∧ IsComp x₁ x₂ x₃ ∧
    t₁ = circT h x₁ ∧ t₂ = circT h x₂ ∧ t₃ = circT h x₃

/-- Dots and signed angles on a circle. Apply it cyclically for the other corners. -/
def CircleFormulas : Prop := ∀ h x₁ x₂ x₃ : ℝ, 0 < h → h < 1 → IsComp x₁ x₂ x₃ →
  gramD (circT h x₁) (circT h x₂) (circT h x₃) =
    (4 * h * (1 - h ^ 2) * Real.cos x₁ * Real.cos x₂ * Real.cos x₃) ^ 2 ∧
  (∀ h₀, 0 < h₀ → h₀ ≤ h → HeightGe h₀ (circT h x₁) (circT h x₂) (circT h x₃)) ∧
  sgnAng (circT h x₁) (circT h x₂) (circT h x₃) = circB h x₁ ∧
  ang (circT h x₁) (circT h x₂) (circT h x₃) = circB h x₂ + circB h x₃ ∧
  1 + circT h x₁ - circT h x₂ - circT h x₃ =
    4 * (1 - h ^ 2) * Real.sin x₁ * Real.cos x₂ * Real.cos x₃

/-- `f` has curvature at least `κ` at `x`: near `x` it lies below a twice differentiable `m`
touching it at `x`, with `-m''(x) ≥ κ`. At a switch `min` take either branch for `m`. -/
def CurvGe (f : ℝ → ℝ) (x κ : ℝ) : Prop := ∃ (m m' : ℝ → ℝ) (m'' : ℝ), m x = f x ∧
  (∀ᶠ y in 𝓝 x, f y ≤ m y) ∧ (∀ᶠ y in 𝓝 x, HasDerivAt m (m' y) y) ∧
  HasDerivAt m' m'' x ∧ κ ≤ -m''

/-- The part of the score belonging to one edge on the circle: `F(t) b + E(t)`,
for example `F = K - C(t)` and `E = ± ε (contact - t)`. -/
noncomputable def edgeTerm (F E : ℝ → ℝ) (h x : ℝ) : ℝ :=
  F (circT h x) * circB h x + E (circT h x)

/-- One step: keep the angle `x₃` and move the other two until one of them is a contact. -/
def OneCap : Prop := ∀ (h c₁ c₂ x₁ x₂ x₃ : ℝ) (F₁ F₂ E₁ E₂ : ℝ → ℝ), 0 < h → h < 1 →
  Continuous F₁ → Continuous F₂ → Continuous E₁ → Continuous E₂ →
  c₁ < 1 → c₂ < 1 → IsComp x₁ x₂ x₃ → circT h x₁ ≤ c₁ → circT h x₂ ≤ c₂ →
  c₂ + circT h x₃ - 1 < c₁ → c₁ + circT h x₃ - 1 < c₂ →
  (∀ y₁ y₂, IsComp y₁ y₂ x₃ → circT h y₁ < c₁ → circT h y₂ < c₂ →
    ∃ κ₁ κ₂, CurvGe (edgeTerm F₁ E₁ h) y₁ κ₁ ∧ CurvGe (edgeTerm F₂ E₂ h) y₂ κ₂ ∧ 0 < κ₁ + κ₂) →
  ∃ y₁ y₂, IsComp y₁ y₂ x₃ ∧ circT h y₁ ≤ c₁ ∧ circT h y₂ ≤ c₂ ∧
    (circT h y₁ = c₁ ∧ 0 < y₁ ∨ circT h y₂ = c₂ ∧ 0 < y₂) ∧
    edgeTerm F₁ E₁ h y₁ + edgeTerm F₂ E₂ h y₂ ≤ edgeTerm F₁ E₁ h x₁ + edgeTerm F₂ E₂ h x₂

/-- The pair hypothesis: whenever `x` and `y` are two of the three angles, neither at its
cap, the curvatures of their terms have positive sum. -/
def PairCurv (h₀ c₁ c₂ c₃ : ℝ) (F₁ F₂ E₁ E₂ : ℝ → ℝ) : Prop :=
  ∀ h x₁ x₂ x₃, h₀ ≤ h → h < 1 → IsComp x₁ x₂ x₃ →
    circT h x₁ < c₁ → circT h x₂ < c₂ → circT h x₃ ≤ c₃ →
    ∃ κ₁ κ₂, CurvGe (edgeTerm F₁ E₁ h) x₁ κ₁ ∧ CurvGe (edgeTerm F₂ E₂ h) x₂ κ₂ ∧ 0 < κ₁ + κ₂

/-- Two contacts suffice. `cᵢ` are the contact dots. The score is
`k + Σ (Fᵢ(tᵢ) bᵢ + Eᵢ(tᵢ))`; use `sum_weights` below to bring `Σ Wᵢ αᵢ` to this form. -/
def TwoContactsSuffice : Prop := ∀ (h₀ k c₁ c₂ c₃ : ℝ) (F₁ F₂ F₃ E₁ E₂ E₃ : ℝ → ℝ),
  0 < h₀ → h₀ < 1 →
  Continuous F₁ → Continuous F₂ → Continuous F₃ → Continuous E₁ → Continuous E₂ → Continuous E₃ →
  c₁ < 1 → c₂ < 1 → c₃ < 1 → c₂ + c₃ - 1 < c₁ → c₃ + c₁ - 1 < c₂ → c₁ + c₂ - 1 < c₃ →
  PairCurv h₀ c₁ c₂ c₃ F₁ F₂ E₁ E₂ → PairCurv h₀ c₂ c₃ c₁ F₂ F₃ E₂ E₃ →
  PairCurv h₀ c₃ c₁ c₂ F₃ F₁ E₃ E₁ →
  (∀ t₁ t₂ t₃, t₁ ≤ c₁ → t₂ ≤ c₂ → t₃ ≤ c₃ → HeightGe h₀ t₁ t₂ t₃ →
    (t₁ = c₁ ∧ t₂ = c₂ ∨ t₂ = c₂ ∧ t₃ = c₃ ∨ t₃ = c₃ ∧ t₁ = c₁) →
    0 ≤ k + (F₁ t₁ * sgnAng t₁ t₂ t₃ + E₁ t₁) + (F₂ t₂ * sgnAng t₂ t₃ t₁ + E₂ t₂)
      + (F₃ t₃ * sgnAng t₃ t₁ t₂ + E₃ t₃)) →
  ∀ t₁ t₂ t₃, t₁ ≤ c₁ → t₂ ≤ c₂ → t₃ ≤ c₃ → HeightGe h₀ t₁ t₂ t₃ →
    0 ≤ k + (F₁ t₁ * sgnAng t₁ t₂ t₃ + E₁ t₁) + (F₂ t₂ * sgnAng t₂ t₃ t₁ + E₂ t₂)
      + (F₃ t₃ * sgnAng t₃ t₁ t₂ + E₃ t₃)

/-- `Σ Wᵢ αᵢ = Σ (Wⱼ + W_k) bᵢ` -/
theorem sum_weights (W₁ W₂ W₃ t₁ t₂ t₃ : ℝ) :
    W₁ * ang t₁ t₂ t₃ + W₂ * ang t₂ t₃ t₁ + W₃ * ang t₃ t₁ t₂ =
      (W₂ + W₃) * sgnAng t₁ t₂ t₃ + (W₃ + W₁) * sgnAng t₂ t₃ t₁
        + (W₁ + W₂) * sgnAng t₃ t₁ t₂ := by
  unfold sgnAng; ring

/-! ### Curvature of the angular factor `(2S)^m β` -/

/-- minus the second derivative of `(2S)^m β` -/
noncomputable def curvJ (m h x : ℝ) : ℝ :=
  (2 * circS h x) ^ m / circS h x ^ 2 *
    ((1 - 2 * m) * h * ((1 - h ^ 2) * Real.sin (2 * x))
      - m * (circS h x * (2 * (1 - h ^ 2) * Real.cos (2 * x))
          - (1 - m) * ((1 - h ^ 2) * Real.sin (2 * x)) ^ 2) * circB h x)

/-- An edge term on the branch `λ (1+t)^m b + r b - e t`, any `m` (with `m = 0` for the
branch `K b`): the curvature is `λ J_m + r J_0 + 4 e (1-h²) cos 2x`. The hypothesis is only
needed near `x`. At a switch use the branch you like, as long as the term is below it. -/
def BranchCurv : Prop := ∀ (F E : ℝ → ℝ) (h x lam r m e e₀ : ℝ), 0 < h → h < 1 →
  |x| < Real.pi / 2 →
  edgeTerm F E h x =
    (lam * (1 + circT h x) ^ m + r) * circB h x + e₀ - e * circT h x →
  (∀ᶠ y in 𝓝 x, edgeTerm F E h y ≤
    (lam * (1 + circT h y) ^ m + r) * circB h y + e₀ - e * circT h y) →
  CurvGe (edgeTerm F E h) x
    (lam * curvJ m h x + r * curvJ 0 h x + 4 * e * (1 - h ^ 2) * Real.cos (2 * x))

/-- `J_{1/3}` is odd, positive and increasing for `x > 0`, and `J_{1/3}/(h (1-h²))` decreases
in `h` for `0 < x ≤ .83`. The range of `h` is the one all chapters have. -/
def CubeCurv : Prop :=
  (∀ m h x, curvJ m h (-x) = -curvJ m h x) ∧
  (∀ h x y, 0.63 ≤ h → h < 1 → 0 ≤ x → x < y → y < Real.pi / 2 →
    curvJ (1/3) h x < curvJ (1/3) h y) ∧
  (∀ h h' x, 0.63 ≤ h → h ≤ h' → h' < 1 → 0 < x → x ≤ 0.83 →
    curvJ (1/3) h' x / (h' * (1 - h' ^ 2)) ≤ curvJ (1/3) h x / (h * (1 - h ^ 2)))

end KeplerHand
