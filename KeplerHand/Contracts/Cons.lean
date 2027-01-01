module

public import KeplerHand.Contracts.Density
public import KeplerHand.Contracts.ConsArea
public import KeplerHand.Contracts.Shell

/-! Definitions and statements of the introduction and of Section 24 ("Consequences"), as printed.
Each statement is a `Prop`. Owned by part Stm. A packing (of unit balls) is given by its set of
centers `V` and is written `Separated V`, that is `V.Pairwise fun x y => 2 ≤ dist x y`. -/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise
namespace KeplerHand
namespace Cons

/-! ### Packings and densities -/

/-- a packing of balls of radius `r` -/
def PackingR (r : ℝ) (V : Set V3) : Prop := V.Pairwise fun x y => 2 * r ≤ dist x y

/-- the fraction of `B_R(x)` occupied by the balls of radius `r` about `V` -/
noncomputable def fracR (r : ℝ) (V : Set V3) (x : V3) (R : ℝ) : ℝ :=
  (volume ((⋃ v ∈ V, ball v r) ∩ ball x R)).toReal / (volume (ball x R)).toReal
/-- the same for unit balls; `frac V 0` is `coveredFraction V` of `ChallengeDeps.lean` -/
noncomputable def frac (V : Set V3) (x : V3) (R : ℝ) : ℝ := fracR 1 V x R

/-- the upper density of the packing of balls of radius `r` -/
noncomputable def upperDensityR (r : ℝ) (V : Set V3) : ℝ := limsup (fracR r V 0) atTop
/-- the upper density -/
noncomputable def upperDensity (V : Set V3) : ℝ := limsup (frac V 0) atTop
/-- `V` has density `δ` (the limit exists) -/
def HasDensity (V : Set V3) (δ : ℝ) : Prop := Tendsto (frac V 0) atTop (𝓝 δ)
/-- the moving upper density: upper limit of the supremum over `x` -/
noncomputable def movingUpperDensity (V : Set V3) : ℝ := limsup (fun R => ⨆ x, frac V x R) atTop

/-- invariant under three independent translations -/
def IsPeriodic (V : Set V3) : Prop :=
  ∃ t : Fin 3 → V3, LinearIndependent ℝ t ∧ ∀ i x, x + t i ∈ V ↔ x ∈ V

/-- the outer parallel domain `P_λ = ⋃ B_{1+λ}(v)` -/
noncomputable def outer (C : Set V3) (lam : ℝ) : Set V3 := ⋃ v ∈ C, ball v (1 + lam)
/-- the `λ`-truncated density: upper limit of `|P ∩ B_R| / |P_λ ∩ B_R|` -/
noncomputable def truncatedDensity (C : Set V3) (lam : ℝ) : ℝ :=
  limsup (fun R => (volume ((⋃ v ∈ C, ball v 1) ∩ ball 0 R)).toReal /
    (volume (outer C lam ∩ ball 0 R)).toReal) atTop

/-- `√2 {(i,j,k) ∈ ℤ³ : i+j+k even}` -/
def fccSet : Set V3 := {x | ∃ i j k : ℤ, Even (i + j + k) ∧
  x = Real.sqrt 2 • (!₂[(i : ℝ), (j : ℝ), (k : ℝ)] : V3)}

/-! ### Contacts and deficits -/

/-- the centers whose balls touch the ball at `v` -/
def touching (V : Set V3) (v : V3) : Set V3 := {w ∈ V | dist v w = 2}

open Classical in
/-- the number of (unordered) touching pairs, for balls of radius `r` -/
noncomputable def touchingPairsR (r : ℝ) (S : Finset V3) : ℕ :=
  ((S.powersetCard 2).filter fun e => ∃ v w, e = {v, w} ∧ dist v w = 2 * r).card
/-- the number of touching pairs of unit balls -/
noncomputable def touchingPairs (S : Finset V3) : ℕ := touchingPairsR 1 S

/-- the deficit `D_v` with `S = V`, `V` possibly infinite (finitely many nonzero terms) -/
noncomputable def defi (V : Set V3) (v : V3) : ℝ :=
  12 - ∑ᶠ w ∈ V \ {v}, Lfun (dist w v / 2)

/-! ### Barlow packings -/

/-- A Barlow packing. The layer lattice is `ℤa + ℤb` of spacing `2`, the layer planes are
perpendicular to `n` at distance `√(8/3)`, and the next layer is offset by `(a+b)/3` or `-(a+b)/3`,
the centers of the triangles of one or the other orientation. -/
def IsBarlow (V : Set V3) : Prop :=
  ∃ (o a b n : V3) (s : ℤ → ℤ), ‖a‖ = 2 ∧ ‖b‖ = 2 ∧ ⟪a, b⟫ = 2 ∧ ‖n‖ = 1 ∧ ⟪a, n⟫ = 0 ∧
    ⟪b, n⟫ = 0 ∧ (∀ k, s (k + 1) = s k + 1 ∨ s (k + 1) = s k - 1) ∧
    V = {x | ∃ i j k : ℤ, x = o + (i : ℝ) • a + (j : ℝ) • b + ((s k : ℝ) / 3) • (a + b) +
      ((k : ℝ) * Real.sqrt (8 / 3)) • n}

/-! ### Convergence, limits, recurrence -/

/-- the translate `V - y` -/
def shift (V : Set V3) (y : V3) : Set V3 := {x | x + y ∈ V}
/-- `d_L(V,W) = sup_{|z| ≤ L} |dist(z,V) - dist(z,W)|` -/
noncomputable def dL (L : ℝ) (V W : Set V3) : ℝ :=
  ⨆ z : closedBall (0 : V3) L, |infDist (z : V3) V - infDist (z : V3) W|
/-- `V_j` converges to `V`. To be used for nonempty closed sets only, as in the text. -/
def Converges (Vs : ℕ → Set V3) (V : Set V3) : Prop :=
  ∀ L > 0, Tendsto (fun j => dL L (Vs j) V) atTop (𝓝 0)
/-- `W` is a limit of `V`: the limit of a sequence of translates of `V` -/
def IsLimit (V W : Set V3) : Prop :=
  V.Nonempty ∧ W.Nonempty ∧ IsClosed W ∧ ∃ y : ℕ → V3, Converges (fun j => shift V (y j)) W
/-- `V` is a limit of each of its limits -/
def UniformlyRecurrent (V : Set V3) : Prop := ∀ W, IsLimit V W → IsLimit W V
/-- a limit of uniformly recurrent packings of density `π/√18` -/
def WeaklyRecurrent (V : Set V3) : Prop :=
  V.Nonempty ∧ IsClosed V ∧ ∃ Vs : ℕ → Set V3, Converges Vs V ∧ ∀ j, (Vs j).Nonempty ∧
    Separated (Vs j) ∧ UniformlyRecurrent (Vs j) ∧ HasDensity (Vs j) (Real.pi / Real.sqrt 18)
/-- the same with density read as upper density -/
def WeaklyRecurrentUpper (V : Set V3) : Prop :=
  V.Nonempty ∧ IsClosed V ∧ ∃ Vs : ℕ → Set V3, Converges Vs V ∧ ∀ j, (Vs j).Nonempty ∧
    Separated (Vs j) ∧ UniformlyRecurrent (Vs j) ∧
    upperDensity (Vs j) = Real.pi / Real.sqrt 18

/-! ### The introduction -/

/-- Theorem A, (1) -/
def TheoremA1 : Prop := ∀ S : Finset V3, Separated (S : Set V3) →
  4 * Real.sqrt 2 * S.card ≤ (volume (⋃ v ∈ S, ball v (Real.sqrt 2))).toReal
/-- Theorem A, (2), with the bounds on `k₂` -/
def TheoremA2 : Prop := (0.06471751 < k₂ ∧ k₂ < 0.06471752) ∧
  ∀ S : Finset V3, Separated (S : Set V3) →
    4 * Real.sqrt 2 * S.card + Real.pi * k₂ * ∑ v ∈ S, deficit S v ≤
      (volume (⋃ v ∈ S, ball v (Real.sqrt 2))).toReal ∧ ∀ v ∈ S, 0 ≤ deficit S v
/-- Theorem B -/
def TheoremB : Prop := ∀ (n : ℕ) (p : Fin n → V3), (∀ i, 1 ≤ ‖p i‖ ∧ ‖p i‖ ≤ 1.26) →
  (∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) →
  ∑ i, (1.26 - ‖p i‖) / 0.26 ≤ 12 ∧
    (∑ i, (1.26 - ‖p i‖) / 0.26 = 12 ↔ n = 12 ∧ ∀ i, ‖p i‖ = 1)
/-- Corollary C. The last part: the density of the lattice exists, not only the upper limit. -/
def CorollaryC : Prop :=
  (∀ r > 0, ∀ V, PackingR r V → upperDensityR r V ≤ Real.pi / Real.sqrt 18) ∧
    Separated fccSet ∧ upperDensity fccSet = Real.pi / Real.sqrt 18 ∧
    HasDensity fccSet (Real.pi / Real.sqrt 18)
/-- `#(C ∩ B_R)/R³` has a positive lower limit -/
def PosLowerDensity (C : Set V3) : Prop :=
  0 < liminf (fun R : ℝ => ((C ∩ ball 0 R).ncard : ℝ) / R ^ 3) atTop
/-- Corollary D -/
def CorollaryD : Prop := ∀ lam : ℝ, Real.sqrt 2 - 1 ≤ lam →
  (∀ C, Separated C → PosLowerDensity C → truncatedDensity C lam ≤ Real.pi / Real.sqrt 18) ∧
    Separated fccSet ∧ PosLowerDensity fccSet ∧
    truncatedDensity fccSet lam = Real.pi / Real.sqrt 18
/-- Corollary E for unit balls (part Touch) -/
def CorollaryE1 : Prop := ∀ S : Finset V3, S.Nonempty → Separated (S : Set V3) →
  (touchingPairs S : ℝ) < 6 * S.card - 1.383 * (S.card : ℝ) ^ (2 / 3 : ℝ)
/-- Corollary E, congruent balls of any radius (part Stm, from `CorollaryE1`) -/
def CorollaryE : Prop := ∀ r > 0, ∀ S : Finset V3, S.Nonempty → PackingR r (S : Set V3) →
  (touchingPairsR r S : ℝ) < 6 * S.card - 1.383 * (S.card : ℝ) ^ (2 / 3 : ℝ)

/-! ### Section 24.1, 24.2 -/

/-- Corollary 24.1 (a) -/
def Cor1a : Prop := ∀ V, Separated V → ∀ v ∈ V, ∀ F : Finset V3, (F : Set V3) ⊆ V → v ∉ F →
  F.card = 13 → 26.52 < ∑ w ∈ F, dist v w
/-- Corollary 24.1 (b) -/
def Cor1b : Prop := ∀ V, Separated V → ∀ v ∈ V, (touching V v).ncard = 12 →
  ∀ w ∈ V, w ≠ v → dist v w ≠ 2 → 2.52 < dist v w
/-- Corollary 24.2 -/
def Cor2 : Prop := ∀ C : Finset V3, Separated (C : Set V3) → ∀ ρ : ℝ, Real.sqrt 2 ≤ ρ →
  C.card * (volume (ball (0 : V3) 1)).toReal /
    (volume (convexHull ℝ (C : Set V3) + ball (0 : V3) ρ)).toReal ≤ Real.pi / Real.sqrt 18

/-! ### Section 24.3. Lemma 24.1 is `ExposedArea` in `ConsArea.lean`. -/

/-- `σ = 3A - π` -/
noncomputable def sig : ℝ := 3 * Astar - Real.pi
/-- `b(t) = t - arctan(√(2/3) tan t)` -/
noncomputable def bfun (t : ℝ) : ℝ := t - Real.arctan (Real.sqrt (2 / 3) * Real.tan t)
/-- (eq:cellarea) for the cells `Z_i` in the proof of Lemma 24.1 -/
def CellArea : Prop := (0.94217 < 5 / 3 * sig + bfun (2 * Real.pi - 5 * Astar)) ∧
  ∀ (d : ℕ) (w : Fin d → V3), (∀ i, ‖w i‖ = 1) → (∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 1 / 2) → ∀ i,
    5 / 3 * sig + bfun (2 * Real.pi - 5 * Astar) ≤ sphereArea.real
      {u : sphere (0 : V3) 1 | 0.63 ≤ ⟪(u : V3), w i⟫ ∧ ∀ j, ⟪(u : V3), w j⟫ ≤ ⟪(u : V3), w i⟫}

/-! ### Section 24.4. Theorem 24.1; the hypothesis is `IsShell` in `Shell.lean`. -/

/-- the spherical polygon with corners `v i`, `i ∈ f`, as the cone over it -/
def coneOn (v : Fin 12 → V3) (f : Finset (Fin 12)) : Set V3 :=
  {x | ∃ c : Fin 12 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ f, c i • v i}
/-- an equilateral triangle: three mutual contacts -/
def IsTri (v : Fin 12 → V3) (f : Finset (Fin 12)) : Prop :=
  f.card = 3 ∧ ∀ i ∈ f, ∀ j ∈ f, i ≠ j → ⟪v i, v j⟫ = 1 / 2
/-- a square: four successive contacts, equal diagonals (of dot product `0`) -/
def IsSq (v : Fin 12 → V3) (f : Finset (Fin 12)) : Prop :=
  ∃ a c b d, f = {a, c, b, d} ∧ f.card = 4 ∧ ⟪v a, v c⟫ = 1 / 2 ∧ ⟪v c, v b⟫ = 1 / 2 ∧
    ⟪v b, v d⟫ = 1 / 2 ∧ ⟪v d, v a⟫ = 1 / 2 ∧ ⟪v a, v b⟫ = 0 ∧ ⟪v c, v d⟫ = 0
/-- The division of the sphere: eight triangles and six squares cover it without overlap, two of
each at every point, and every contact is a side of exactly two of the fourteen regions. -/
def Divides (v : Fin 12 → V3) : Prop := ∃ T Q : Finset (Finset (Fin 12)),
  (∀ f, f ∈ T ↔ IsTri v f) ∧ (∀ f, f ∈ Q ↔ IsSq v f) ∧ T.card = 8 ∧ Q.card = 6 ∧
  (∀ i, (T.filter (i ∈ ·)).card = 2 ∧ (Q.filter (i ∈ ·)).card = 2) ∧
  (⋃ f ∈ T ∪ Q, coneOn v f) = univ ∧
  (∀ f ∈ T ∪ Q, ∀ g ∈ T ∪ Q, f ≠ g → Disjoint (interior (coneOn v f)) (interior (coneOn v g))) ∧
  (∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2 → ((T ∪ Q).filter fun f => i ∈ f ∧ j ∈ f).card = 2)
/-- The gaps at a point: four contacts `q 0, …, q 3` in cyclic order, with gaps `A, B, A, B`
(first case) or `A, A, B, B` (second case), given by the dot products. -/
def GapsAt (v : Fin 12 → V3) (i : Fin 12) : Prop := ∃ q : Fin 4 → Fin 12, Function.Injective q ∧
  (∀ j, ⟪v i, v j⟫ = 1 / 2 ↔ ∃ k, q k = j) ∧
  ((⟪v (q 0), v (q 1)⟫ = 1 / 2 ∧ ⟪v (q 1), v (q 2)⟫ = 0 ∧ ⟪v (q 2), v (q 3)⟫ = 1 / 2 ∧
      ⟪v (q 3), v (q 0)⟫ = 0 ∧ ⟪v (q 0), v (q 2)⟫ = -1 / 2 ∧ ⟪v (q 1), v (q 3)⟫ = -1 / 2) ∨
    (⟪v (q 0), v (q 1)⟫ = 1 / 2 ∧ ⟪v (q 1), v (q 2)⟫ = 1 / 2 ∧ ⟪v (q 2), v (q 3)⟫ = 0 ∧
      ⟪v (q 3), v (q 0)⟫ = 0 ∧ ⟪v (q 0), v (q 2)⟫ = -1 / 3 ∧ ⟪v (q 1), v (q 3)⟫ = -1 / 2))
/-- the metric half of Theorem 24.1, all that Theorem 24.2 uses -/
def ShellAround : Prop := ∀ v, IsShell v → ∀ i, GapsAt v i
/-- **Theorem 24.1** -/
def ShellTheorem : Prop := ∀ v, IsShell v → Divides v ∧ ∀ i, GapsAt v i

/-! ### Section 24.5 -/

/-- **Theorem 24.2** -/
def BarlowTheorem : Prop := ∀ V : Set V3, V.Nonempty → Separated V →
  (∀ v ∈ V, (touching V v).ncard = 12) → IsBarlow V
/-- a Barlow packing is a packing, every ball touches twelve others, and every point of space is
within `√2` of a center -/
def BarlowFacts : Prop := ∀ V, IsBarlow V → Separated V ∧
  (∀ v ∈ V, (touching V v).ncard = 12) ∧ ∀ x : V3, ∃ v ∈ V, dist x v ≤ Real.sqrt 2

/-! ### Section 24.6 -/

/-- the moving upper density is at most `π/√18` -/
def MovingLe : Prop := ∀ V, Separated V → movingUpperDensity V ≤ Real.pi / Real.sqrt 18
/-- Lemma 24.2, first sentence -/
def Compact1 : Prop := ∀ Vs : ℕ → Set V3, (∀ j, Separated (Vs j) ∧ (0 : V3) ∈ Vs j) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V, Separated V ∧ (0 : V3) ∈ V ∧ Converges (fun j => Vs (φ j)) V
/-- Lemma 24.2, second sentence -/
def Compact2 : Prop := ∀ (Vs : ℕ → Set V3) (V : Set V3),
  (∀ j, Separated (Vs j) ∧ (0 : V3) ∈ Vs j) → V.Nonempty → IsClosed V → Converges Vs V →
  (∀ L > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Vs j ∩ ball 0 L, |defi (Vs j) v| < ε) → IsBarlow V
/-- Lemma 24.2, third sentence -/
def Compact3 : Prop := ∀ (Vs : ℕ → Set V3) (V : Set V3), (∀ j, IsBarlow (Vs j) ∧ (0 : V3) ∈ Vs j) →
  V.Nonempty → IsClosed V → Converges Vs V → IsBarlow V

/-- a ball `B_R(x)` contains `|B_R|/(4√2) + O(R²)` centers of a Barlow packing, uniformly in `x` and
in the packing (part Recurrent) -/
def BarlowCount : Prop := ∃ K : ℝ, ∀ V, IsBarlow V → ∀ (x : V3) (R : ℝ), 1 ≤ R →
  |((V ∩ ball x R).ncard : ℝ) - (volume (ball x R)).toReal / (4 * Real.sqrt 2)| ≤ K * R ^ 2
/-- Barlow packings have density `π/√18`, also uniformly in the center of the balls -/
def BarlowDensity : Prop := ∀ V, IsBarlow V → HasDensity V (Real.pi / Real.sqrt 18) ∧
  upperDensity V = Real.pi / Real.sqrt 18 ∧ movingUpperDensity V = Real.pi / Real.sqrt 18
/-- (eq:deficitsum), with an absolute constant in the error -/
def DeficitSum : Prop := ∃ K : ℝ, ∀ V, Separated V → ∀ (x : V3) (R : ℝ), 1 ≤ R →
  Real.pi * k₂ * ∑ᶠ v ∈ V ∩ ball x R, defi V v ≤
    (volume (ball x R)).toReal - 4 * Real.sqrt 2 * (V ∩ ball x R).ncard + K * R ^ 2

/-- Theorem 24.3 (a), for the limit and for the upper limit -/
def EqualityA : Prop := ∀ V, Separated V → IsPeriodic V →
  (HasDensity V (Real.pi / Real.sqrt 18) ↔ IsBarlow V) ∧
    (upperDensity V = Real.pi / Real.sqrt 18 ↔ IsBarlow V)
/-- Theorem 24.3 (b) -/
def EqualityB : Prop := ∀ (V : ℕ → Set V3) (x : ℕ → V3) (R : ℕ → ℝ), (∀ j, Separated (V j)) →
  Tendsto R atTop atTop →
  Tendsto (fun j => frac (V j) (x j) (R j)) atTop (𝓝 (Real.pi / Real.sqrt 18)) →
  ∀ L > 0, ∀ ε > 0, Tendsto (fun j => (({v ∈ V j ∩ ball (x j) (R j) |
    ¬ ∃ W, IsBarlow W ∧ dL L (shift (V j) v) W < ε}).ncard : ℝ) / R j ^ 3) atTop (𝓝 0)
/-- Theorem 24.3 (c) -/
def EqualityC : Prop := ∀ V, Separated V →
  (movingUpperDensity V = Real.pi / Real.sqrt 18 ↔ ∃ W, IsLimit V W ∧ IsBarlow W)
/-- **Theorem 24.3** -/
def EqualityTheorem : Prop := EqualityA ∧ EqualityB ∧ EqualityC
/-- Corollary F for unit balls. "All but a vanishing proportion of the centers": the number of
exceptions divided by the number of centers in the ball tends to zero. -/
def CorollaryF : Prop := EqualityA ∧
  ∀ (V : ℕ → Set V3) (x : ℕ → V3) (R : ℕ → ℝ), (∀ j, Separated (V j)) → Tendsto R atTop atTop →
  Tendsto (fun j => frac (V j) (x j) (R j)) atTop (𝓝 (Real.pi / Real.sqrt 18)) →
  ∀ L > 0, ∀ ε > 0, Tendsto (fun j => (({v ∈ V j ∩ ball (x j) (R j) |
    ¬ ∃ W, IsBarlow W ∧ dL L (shift (V j) v) W < ε}).ncard : ℝ) /
      ((V j ∩ ball (x j) (R j)).ncard : ℝ)) atTop (𝓝 0)
/-- **Corollary 24.3**, for both readings of "of density `π/√18`" -/
def RecurrentTheorem : Prop := ∀ V, Separated V →
  (WeaklyRecurrent V ↔ IsBarlow V) ∧ (WeaklyRecurrentUpper V ↔ IsBarlow V)

end Cons
end KeplerHand
