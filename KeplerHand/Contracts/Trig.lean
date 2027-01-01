module

public import KeplerHand.Defs

/-! Contracts of the shared scalar trigonometry library (part Trig).
Everything is stated on the dots `t₁ t₂ t₃`. For the other corners apply the statement to the
rotated triple `t₂ t₃ t₁` or `t₃ t₁ t₂`, using `TriDots.rot`, `gramD_rot`. The proofs are in
`KeplerHand/Trig.lean`: theorem `cosAng : CosAng` and so on (same name, first letter lower case). -/

@[expose] public section

open Real
namespace KeplerHand

/-- The admissible dots: all in `(-1,1)` and positive Gram determinant. -/
structure TriDots (t₁ t₂ t₃ : ℝ) : Prop where
  lo₁ : -1 < t₁
  hi₁ : t₁ < 1
  lo₂ : -1 < t₂
  hi₂ : t₂ < 1
  lo₃ : -1 < t₃
  hi₃ : t₃ < 1
  pos : 0 < gramD t₁ t₂ t₃

/-- `r₁ = 1 + t₁ - t₂ - t₃`, the numerator of `tan b₁`. -/
def rdot (t₁ t₂ t₃ : ℝ) : ℝ := 1 + t₁ - t₂ - t₃
/-- `M² = 2 ∏ (1 - tᵢ)`. -/
def gramM2 (t₁ t₂ t₃ : ℝ) : ℝ := 2 * ((1 - t₁) * (1 - t₂) * (1 - t₃))
/-- The rational function of `angle-ratio.tex`. -/
noncomputable def Rrat (h : ℝ) : ℝ := h - h ^ 2 / (4 * (1 + 11 * h / 6))

/-! ### Already proved: symmetry and polynomial identities -/

theorem gramD_rot (a b c : ℝ) : gramD b c a = gramD a b c := by unfold gramD; ring
theorem gramD_swap (a b c : ℝ) : gramD a c b = gramD a b c := by unfold gramD; ring
theorem gramM2_rot (a b c : ℝ) : gramM2 b c a = gramM2 a b c := by unfold gramM2; ring
theorem gramM2_swap (a b c : ℝ) : gramM2 a c b = gramM2 a b c := by unfold gramM2; ring
theorem rdot_swap (a b c : ℝ) : rdot a c b = rdot a b c := by unfold rdot; ring
theorem ang_swap (a b c : ℝ) : ang a c b = ang a b c := by
  unfold ang; rw [mul_comm c b, mul_comm (√(1 - c ^ 2))]
theorem sgnAng_swap (a b c : ℝ) : sgnAng a c b = sgnAng a b c := by
  unfold sgnAng; rw [ang_swap a b c, ang_swap b c a, ang_swap c a b]; ring
theorem TriDots.rot {a b c : ℝ} (h : TriDots a b c) : TriDots b c a :=
  ⟨h.lo₂, h.hi₂, h.lo₃, h.hi₃, h.lo₁, h.hi₁, by rw [gramD_rot]; exact h.pos⟩
theorem TriDots.swap {a b c : ℝ} (h : TriDots a b c) : TriDots a c b :=
  ⟨h.lo₁, h.hi₁, h.lo₃, h.hi₃, h.lo₂, h.hi₂, by rw [gramD_swap]; exact h.pos⟩
/-- `α₁ = b₂ + b₃`. -/
theorem ang_eq_sgn (a b c : ℝ) : ang a b c = sgnAng b c a + sgnAng c a b := by
  unfold sgnAng; ring
/-- `D + r₁² = 2(1+t₁)(1-t₂)(1-t₃)`. -/
theorem gramD_add_rdot_sq (a b c : ℝ) :
    gramD a b c + rdot a b c ^ 2 = 2 * (1 + a) * (1 - b) * (1 - c) := by
  unfold gramD rdot; ring
/-- `D = (1-t₂²)(1-t₃²) - (t₁-t₂t₃)²`. -/
theorem gramD_eq (a b c : ℝ) :
    gramD a b c = (1 - b ^ 2) * (1 - c ^ 2) - (a - b * c) ^ 2 := by unfold gramD; ring
/-- `D + M² = 2 ∑ pⱼpₖ - ∑ pⱼ²` with `pᵢ = 1 - tᵢ`; also equal to `∑ rⱼ rₖ`. -/
theorem gramD_add_gramM2 (a b c : ℝ) : gramD a b c + gramM2 a b c =
    2 * ((1 - a) * (1 - b) + (1 - b) * (1 - c) + (1 - c) * (1 - a))
      - ((1 - a) ^ 2 + (1 - b) ^ 2 + (1 - c) ^ 2) := by unfold gramD gramM2; ring
theorem gramD_add_gramM2' (a b c : ℝ) : gramD a b c + gramM2 a b c =
    rdot a b c * rdot b c a + rdot b c a * rdot c a b + rdot c a b * rdot a b c := by
  unfold gramD gramM2 rdot; ring

/-! ### Angles -/

/-- Dots in `[-1,1]` with `D > 0` are admissible. -/
def TriDotsOfLe : Prop := ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → 0 < gramD a b c → TriDots a b c
def AngRange : Prop := ∀ a b c : ℝ, TriDots a b c → 0 < ang a b c ∧ ang a b c < π
def CosAng : Prop := ∀ a b c : ℝ, TriDots a b c →
  cos (ang a b c) = (a - b * c) / (√(1 - b ^ 2) * √(1 - c ^ 2))
def SinAng : Prop := ∀ a b c : ℝ, TriDots a b c →
  sin (ang a b c) = √(gramD a b c) / (√(1 - b ^ 2) * √(1 - c ^ 2))
/-- cotangent form -/
def AngArctan : Prop := ∀ a b c : ℝ, TriDots a b c →
  ang a b c = π / 2 - arctan ((a - b * c) / √(gramD a b c))
/-- the cosine rule solved for the dot, for prescribed `Z` -/
def CosineRule : Prop := ∀ b c Z : ℝ, |b| < 1 → |c| < 1 → 0 < Z → Z < π →
  let t := b * c + √(1 - b ^ 2) * √(1 - c ^ 2) * cos Z
  TriDots t b c ∧ ang t b c = Z ∧ √(gramD t b c) = √(1 - b ^ 2) * √(1 - c ^ 2) * sin Z
/-- the angle decreases in its opposite dot; no determinant condition -/
def AngAntitone : Prop := ∀ a a' b c : ℝ, a ≤ a' → ang a' b c ≤ ang a b c
/-- continuity up to `D = 0` -/
def AngContinuous : Prop := ∀ a b c : ℝ, |b| < 1 → |c| < 1 →
  ContinuousAt (fun p : ℝ × ℝ × ℝ => ang p.1 p.2.1 p.2.2) (a, b, c)
def AngSmooth : Prop := ∀ (n : ℕ) (a b c : ℝ), TriDots a b c →
  ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ => ang p.1 p.2.1 p.2.2) (a, b, c)

/-! ### Derivatives. The first is the chain rule along any curve; the partials follow. -/

def AngDeriv : Prop := ∀ (x y z : ℝ → ℝ) (x' y' z' s : ℝ),
  HasDerivAt x x' s → HasDerivAt y y' s → HasDerivAt z z' s → TriDots (x s) (y s) (z s) →
  HasDerivAt (fun s => ang (x s) (y s) (z s))
    ((-x' + (z s - x s * y s) / (1 - y s ^ 2) * y' + (y s - x s * z s) / (1 - z s ^ 2) * z')
      / √(gramD (x s) (y s) (z s))) s
def AngDeriv₁ : Prop := ∀ a b c : ℝ, TriDots a b c →
  HasDerivAt (fun x => ang x b c) (-1 / √(gramD a b c)) a
def AngDeriv₂ : Prop := ∀ a b c : ℝ, TriDots a b c →
  HasDerivAt (fun x => ang a x c) ((c - a * b) / ((1 - b ^ 2) * √(gramD a b c))) b
def AngDeriv₃ : Prop := ∀ a b c : ℝ, TriDots a b c →
  HasDerivAt (fun x => ang a b x) ((b - a * c) / ((1 - c ^ 2) * √(gramD a b c))) c
def SgnDeriv : Prop := ∀ (x y z : ℝ → ℝ) (x' y' z' s : ℝ),
  HasDerivAt x x' s → HasDerivAt y y' s → HasDerivAt z z' s → TriDots (x s) (y s) (z s) →
  HasDerivAt (fun s => sgnAng (x s) (y s) (z s))
    (((1 + x s + y s + z s) / (2 * (1 + x s)) * x'
      + (x s + y s - z s - 1) / (2 * (1 - y s)) * y'
      + (x s + z s - y s - 1) / (2 * (1 - z s)) * z')
      / √(gramD (x s) (y s) (z s))) s
def GramDeriv : Prop := ∀ (x y z : ℝ → ℝ) (x' y' z' s : ℝ),
  HasDerivAt x x' s → HasDerivAt y y' s → HasDerivAt z z' s →
  HasDerivAt (fun s => gramD (x s) (y s) (z s))
    (2 * ((y s * z s - x s) * x' + (z s * x s - y s) * y' + (x s * y s - z s) * z')) s
def SqrtGramDeriv : Prop := ∀ (x y z : ℝ → ℝ) (x' y' z' s : ℝ),
  HasDerivAt x x' s → HasDerivAt y y' s → HasDerivAt z z' s → 0 < gramD (x s) (y s) (z s) →
  HasDerivAt (fun s => √(gramD (x s) (y s) (z s)))
    (((y s * z s - x s) * x' + (z s * x s - y s) * y' + (x s * y s - z s) * z')
      / √(gramD (x s) (y s) (z s))) s

/-! ### Signed angles -/

def SgnArctan : Prop := ∀ a b c : ℝ, TriDots a b c →
  sgnAng a b c = arctan (rdot a b c / √(gramD a b c))
def SgnRange : Prop := ∀ a b c : ℝ, TriDots a b c → -(π / 2) < sgnAng a b c ∧ sgnAng a b c < π / 2
/-- `sin b₁ = r₁ / √(2(1+t₁)(1-t₂)(1-t₃))`, and the cosine. -/
def SinSgn : Prop := ∀ a b c : ℝ, TriDots a b c →
  sin (sgnAng a b c) = rdot a b c / √(2 * (1 + a) * (1 - b) * (1 - c)) ∧
  cos (sgnAng a b c) = √(gramD a b c) / √(2 * (1 + a) * (1 - b) * (1 - c))
/-- `r₁/M = √((1+t₁)/(1-t₁)) sin b₁`. -/
def RDivM : Prop := ∀ a b c : ℝ, TriDots a b c →
  rdot a b c / √(gramM2 a b c) = √((1 + a) / (1 - a)) * sin (sgnAng a b c)
/-- two faces at an edge with dot `a` -/
def RDivMPair : Prop := ∀ a b c b' c' : ℝ, TriDots a b c → TriDots a b' c' →
  0 ≤ sgnAng a b c + sgnAng a b' c' →
  0 ≤ rdot a b c / √(gramM2 a b c) + rdot a b' c' / √(gramM2 a b' c')

/-! ### A triangle on a circle of fixed height: `tᵢ = 1 - 2(1-h²)cos²θᵢ`, `∑ θᵢ = π/2`. -/

def CircleParam : Prop := ∀ a b c : ℝ, TriDots a b c → ∃ h x y z : ℝ,
  0 < h ∧ h < 1 ∧ h ^ 2 = gramD a b c / (gramD a b c + gramM2 a b c) ∧
  |x| < π / 2 ∧ |y| < π / 2 ∧ |z| < π / 2 ∧ x + y + z = π / 2 ∧
  a = 1 - 2 * (1 - h ^ 2) * cos x ^ 2 ∧ b = 1 - 2 * (1 - h ^ 2) * cos y ^ 2 ∧
  c = 1 - 2 * (1 - h ^ 2) * cos z ^ 2 ∧
  sgnAng a b c = arctan (tan x / h) ∧ sgnAng b c a = arctan (tan y / h) ∧
  sgnAng c a b = arctan (tan z / h)
def CircleConv : Prop := ∀ h x y z : ℝ, 0 < h → h < 1 →
  |x| < π / 2 → |y| < π / 2 → |z| < π / 2 → x + y + z = π / 2 →
  let a := 1 - 2 * (1 - h ^ 2) * cos x ^ 2
  let b := 1 - 2 * (1 - h ^ 2) * cos y ^ 2
  let c := 1 - 2 * (1 - h ^ 2) * cos z ^ 2
  TriDots a b c ∧ (1 - h ^ 2) * gramD a b c = h ^ 2 * gramM2 a b c ∧
  √(gramD a b c) = 4 * (1 - h ^ 2) * h * (cos x * cos y * cos z) ∧
  sgnAng a b c = arctan (tan x / h) ∧ sgnAng b c a = arctan (tan y / h) ∧
  sgnAng c a b = arctan (tan z / h)

/-! ### The height condition -/

/-- `HeightGe h₀` in terms of `M²`, and what it says about one dot and about the sum. -/
def HeightDot : Prop := ∀ h a b c : ℝ, 0 ≤ h → h < 1 → |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
  HeightGe h a b c → TriDots a b c ∧ h ^ 2 * gramM2 a b c ≤ (1 - h ^ 2) * gramD a b c ∧
    2 * h ^ 2 - 1 ≤ a ∧ 2 * h ^ 2 - 1 ≤ b ∧ 2 * h ^ 2 - 1 ≤ c ∧
    (1 - a) + (1 - b) + (1 - c) ≤ 9 / 2 * (1 - h ^ 2)
/-- the case `h₀ = .63` -/
def Height63 : Prop := ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → HeightGe 0.63 a b c →
  TriDots a b c ∧ 1.316 * ((1 - a) * (1 - b) * (1 - c)) < gramD a b c ∧
  0.658 * gramM2 a b c < gramD a b c ∧
  -0.2062 ≤ a ∧ -0.2062 ≤ b ∧ -0.2062 ≤ c ∧ (1 - a) + (1 - b) + (1 - c) < 2.714
/-- Chapter 3: every angle exceeds `.55`. -/
def AngLower : Prop := ∀ a b c : ℝ, TriDots a b c → a ≤ 0.63 → b ≤ 0.63 → c ≤ 0.63 →
  1.316 * ((1 - a) * (1 - b) * (1 - c)) ≤ gramD a b c → 0.55 < ang a b c

/-! ### Ranges of the determinant -/

def GramLeOne : Prop := ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → gramD a b c ≤ 1
def GramConcave : Prop := ∀ b c : ℝ, ConcaveOn ℝ Set.univ (fun x => gramD x b c)
/-- `√D` is concave in one dot where `D ≥ 0` -/
def SqrtGramConcave : Prop := ∀ (b c : ℝ) (S : Set ℝ), Convex ℝ S →
  (∀ x ∈ S, 0 ≤ gramD x b c) → ConcaveOn ℝ S (fun x => √(gramD x b c))
/-- a lower bound for `D` on a box follows from its eight corners -/
def GramBox : Prop := ∀ m a₀ a₁ b₀ b₁ c₀ c₁ a b c : ℝ,
  a₀ ≤ a → a ≤ a₁ → b₀ ≤ b → b ≤ b₁ → c₀ ≤ c → c ≤ c₁ →
  m ≤ gramD a₀ b₀ c₀ → m ≤ gramD a₀ b₀ c₁ → m ≤ gramD a₀ b₁ c₀ → m ≤ gramD a₀ b₁ c₁ →
  m ≤ gramD a₁ b₀ c₀ → m ≤ gramD a₁ b₀ c₁ → m ≤ gramD a₁ b₁ c₀ → m ≤ gramD a₁ b₁ c₁ →
  m ≤ gramD a b c
/-- Chapter 10: `.59 ≤ √D ≤ 1` for dots in `[-.207,.5]` -/
def GramThreeRows : Prop := ∀ a b c : ℝ, -0.207 ≤ a → a ≤ 0.5 → -0.207 ≤ b → b ≤ 0.5 →
  -0.207 ≤ c → c ≤ 0.5 → TriDots a b c ∧ 0.59 ≤ √(gramD a b c) ∧ √(gramD a b c) ≤ 1

/-! ### The contact dot; `a, b` are lifts -/

/-- the contact restriction for a local configuration -/
def DotLeContact : Prop := ∀ (n : ℕ) (p : Fin n → V3), IsLocal p → ∀ i j, i ≠ j →
  dot p i j ≤ contact (1 + lift p i) (1 + lift p j)
def ContactExpand : Prop := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
  contact (1 + a) (1 + b) =
    0.5 + (a + b) / 2 - (3 + a + b) / (2 * (1 + a) * (1 + b)) * (a * b)
def ContactBounds : Prop := ∀ a b : ℝ, 0 ≤ a → a ≤ 0.26 → 0 ≤ b → b ≤ 0.26 →
  0.5 + 0.5 * (a + b) - 1.5 * (a * b) ≤ contact (1 + a) (1 + b) ∧
  contact (1 + a) (1 + b) ≤ 0.5 + 0.5 * (a + b) - 1.10 * (a * b) ∧
  contact (1 + a) (1 + b) ≤ 0.63 + 0.216 * a ∧ contact (1 + a) (1 + b) ≤ 0.63 + 0.216 * b ∧
  0.5 ≤ contact (1 + a) (1 + b) ∧ contact (1 + a) (1 + b) < 0.686
/-- (2) of Chapter 9 -/
def ContactSmall : Prop := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 0.26 →
  contact (1 + a) (1 + b) ≤ 0.5 + (a + b) / 2 - 1.25 * (a * b) ∧
  contact (1 + a) (1 + b) ≤ 0.63
/-- first partial of the contact dot; the other one by `contact_comm` -/
def ContactDeriv : Prop := ∀ x y : ℝ, 0 < x → 0 < y →
  HasDerivAt (fun x => contact x y) ((1 - (y ^ 2 - 1) / x ^ 2) / (2 * y)) x
/-- slopes on `[1,1.26]²` in the first argument, as difference bounds -/
def ContactSlope : Prop := ∀ x x' y : ℝ, 1 ≤ x → x ≤ x' → x' ≤ 1.26 → 1 ≤ y → y ≤ 1.26 →
  0 ≤ contact x' y - contact x y ∧ 0.163 * (x' - x) ≤ contact x' y - contact x y ∧
  contact x' y - contact x y ≤ 0.5 * (x' - x)
/-- at fixed sum of the lifts the contact dot is least at equal lifts -/
def ContactMean : Prop := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
  1 - 1 / (2 * (1 + (a + b) / 2) ^ 2) ≤ contact (1 + a) (1 + b)
theorem contact_comm (x y : ℝ) : contact x y = contact y x := by
  unfold contact; rw [show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring, show 2 * y * x = 2 * x * y by ring]

/-! ### `angle-ratio.tex` -/

def RratMono : Prop := StrictMonoOn Rrat (Set.Icc (-(1 / 2)) 1)
def RratConcave : Prop := ConcaveOn ℝ (Set.Icc (-(1 / 2)) 1) Rrat
/-- the boxed bound -/
def AngleRatio : Prop := ∀ α : ℝ, 0 ≤ α → α ≤ π →
  Rrat ((1 - 3 * cos α) / 4) ≤ (α - Astar) / √2
/-- arbitrary accuracy: any real `m ≥ 2` -/
def AngleHalving : Prop := ∀ α m : ℝ, 0 ≤ α → α ≤ π → 2 ≤ m →
  let e := (α - Astar) / m
  let X := 1 - cos e
  m * Rrat ((X + 2 * √2 * sin e) / 4) ≤ (α - Astar) / √2 ∧
  (α - Astar) / √2 ≤ -(m * Rrat ((X - 2 * √2 * sin e) / 4))
/-- cosine and sine of `α - A_*` -/
def AngleShift : Prop := ∀ α : ℝ,
  cos (α - Astar) = (cos α + 2 * √2 * sin α) / 3 ∧
  sin (α - Astar) = (sin α - 2 * √2 * cos α) / 3

end KeplerHand
