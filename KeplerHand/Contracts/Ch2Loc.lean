module

public import KeplerHand.Defs

/-! Shared definitions and contracts for the local lemma of Chapter 2 ("Triangle inequality").
Used by Ch2Sum, Ch2A, Ch2B, Ch2C. -/

@[expose] public section

namespace KeplerHand.Ch2

inductive Lab | L | H | F
deriving DecidableEq, Fintype
open Lab

/-- table (2), upper part -/
noncomputable def wt : Lab → ℝ | L => 1 | H => 1.23 | F => 1.46
noncomputable def sl : Lab → ℝ | L => 0.46 | H => 0.04 | F => 0
/-- `W = w + s u` -/
noncomputable def W (l : Lab) (u : ℝ) : ℝ := wt l + sl l * u

/-- table (2): the price of a corner labelled by the first argument, in the row given by all three.
Symmetric in the last two arguments. Zero for the rows that do not occur. -/
noncomputable def price : Lab → Lab → Lab → ℝ
  | L, L, L => 0.48
  | L, H, L => 0.581
  | L, L, H => 0.581
  | L, H, H => 0.7195
  | L, F, L => 0.763
  | L, L, F => 0.763
  | H, L, L => 0.38
  | H, H, L => 0.545
  | H, L, H => 0.545
  | H, H, H => 0.62
  | F, L, L => 0.536
  | _, _, _ => 0

/-- the rows of (2), in any order -/
def Allowed (l₁ l₂ l₃ : Lab) : Prop :=
  (l₁ ≠ F ∧ l₂ ≠ F ∧ l₃ ≠ F) ∨ (l₁ = F ∧ l₂ = L ∧ l₃ = L) ∨
    (l₁ = L ∧ l₂ = F ∧ l₃ = L) ∨ (l₁ = L ∧ l₂ = L ∧ l₃ = F)
instance (a b c : Lab) : Decidable (Allowed a b c) := by unfold Allowed; infer_instance

/-- The coefficient `lambda` of (3), written `num / (1+y)^{1/3}` in the last two rows. -/
noncomputable def lam (j k : Lab) (b c : ℝ) : ℝ :=
  match j, k with
  | L, L => 0.907 * (W j b + W k c) - 0.17 * ((b + c) / 2)
  | H, L => 0.907 * (W j b + W k c) - 0.44 * ((b + c) / 2)
  | L, H => 0.907 * (W j b + W k c) - 0.44 * ((b + c) / 2)
  | H, H => (2.212 + 0.18 * ((b + c) / 2)) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ)
  | F, L => (2.218 + 0.14 * b + 0.36 * c) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ)
  | L, F => (2.218 + 0.14 * c + 0.36 * b) / (1 + (b + c) / 2) ^ (1 / 3 : ℝ)
  | _, _ => 0

/-- `C = [K - lambda (1+t)^{1/3}]₊` for the edge with labels `j k`, lifts `b c`, dot `t` -/
noncomputable def Cedge (j k : Lab) (b c t : ℝ) : ℝ :=
  max (W j b + W k c - lam j k b c * (1 + t) ^ (1 / 3 : ℝ)) 0

/-- One corner of (4): label `i`, other labels `j k`, lifts `a` and `b c`, dots `t` (opposite)
and `X Y` (opposite `j`, `k`, in cyclic order). -/
noncomputable def term (i j k : Lab) (a b c t X Y : ℝ) : ℝ :=
  W i a * (ang t X Y - Astar) + price i j k * a - Cedge j k b c t * sgnAng t X Y

/-- `R` of (4): labels, lifts, and `tᵢ` opposite corner `i`. -/
noncomputable def R (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  term l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ + term l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ +
    term l₃ l₁ l₂ u₃ u₁ u₂ t₃ t₁ t₂

/-- lifts in range -/
def Lifts (a b c : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 0.26 ∧ 0 ≤ b ∧ b ≤ 0.26 ∧ 0 ≤ c ∧ c ≤ 0.26 ∧ a + b + c ≤ 0.52

/-- the contact dot in terms of lifts -/
noncomputable def ct (a b : ℝ) : ℝ := contact (1 + a) (1 + b)

/-- **The local lemma** (Lemma "Triangle inequality"). Proved by Ch2C from the next three. -/
def TriangleIneq : Prop := ∀ (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ),
  Allowed l₁ l₂ l₃ → Lifts u₁ u₂ u₃ → -1 < t₁ → -1 < t₂ → -1 < t₃ →
  t₁ ≤ ct u₂ u₃ → t₂ ≤ ct u₃ u₁ → t₃ ≤ ct u₁ u₂ → HeightGe 0.63 t₁ t₂ t₃ →
  0 ≤ R l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃

/-- Section 3 (Ch2A): two contacts suffice. The free edge may be taken to be the first after a
rotation of the labels, so the conclusion is one of three cyclic cases. -/
def TwoContacts : Prop := ∀ (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ),
  Allowed l₁ l₂ l₃ → Lifts u₁ u₂ u₃ → -1 < t₁ → -1 < t₂ → -1 < t₃ →
  t₁ ≤ ct u₂ u₃ → t₂ ≤ ct u₃ u₁ → t₃ ≤ ct u₁ u₂ → HeightGe 0.63 t₁ t₂ t₃ →
  ∃ t₁' t₂' t₃', -1 < t₁' ∧ -1 < t₂' ∧ -1 < t₃' ∧
    t₁' ≤ ct u₂ u₃ ∧ t₂' ≤ ct u₃ u₁ ∧ t₃' ≤ ct u₁ u₂ ∧ HeightGe 0.63 t₁' t₂' t₃' ∧
    ((t₂' = ct u₃ u₁ ∧ t₃' = ct u₁ u₂) ∨ (t₃' = ct u₁ u₂ ∧ t₁' = ct u₂ u₃) ∨
      (t₁' = ct u₂ u₃ ∧ t₂' = ct u₃ u₁)) ∧
    R l₁ l₂ l₃ u₁ u₂ u₃ t₁' t₂' t₃' ≤ R l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃

/-- Section 4 (Ch2A): three contacts. No height hypothesis. -/
def ThreeContacts : Prop := ∀ (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ : ℝ),
  Allowed l₁ l₂ l₃ → Lifts u₁ u₂ u₃ →
  0 ≤ R l₁ l₂ l₃ u₁ u₂ u₃ (ct u₂ u₃) (ct u₃ u₁) (ct u₁ u₂)

/-- The eight ordered rows of (16); the free edge is opposite the first label. -/
def Row (i j k : Lab) : Prop :=
  (i, j, k) ∈ ([(L, L, L), (H, L, L), (L, H, L), (H, H, L), (L, H, H), (H, H, H), (F, L, L),
    (L, F, L)] : List (Lab × Lab × Lab))
instance (a b c : Lab) : Decidable (Row a b c) := by unfold Row; infer_instance

/-- table (11), by the labels `j k` of the free edge -/
noncomputable def Qpos : Lab → Lab → ℝ
  | H, L => 0.030 | H, H => 0.046 | F, L => 0.033 | _, _ => 0
noncomputable def Qneg : Lab → Lab → ℝ
  | H, L => 0.030 | H, H => 0.052 | F, L => 0.024 | _, _ => 0
/-- minus the lower bound for `L` -/
noncomputable def Lneg : Lab → Lab → ℝ
  | H, L => 0.62 | H, H => 0.75 | F, L => 0.81 | _, _ => 0.49

/-- Sections 5 and 6 (Ch2B): one free edge. Labels `i j k`, lifts `a b c`; the dots at `j`, `k`
are contacts, `t` is free. Either the third contact is no better, or (10), (11), (13), (14) give
a lower bound in terms of a displacement `D` (the paper's `L = Z - Z₀`) and a slope `J`. -/
def FreeEdge : Prop := ∀ (i j k : Lab) (a b c t : ℝ), Row i j k → Lifts a b c →
  -1 < t → t ≤ ct b c → HeightGe 0.63 t (ct c a) (ct a b) →
  R i j k a b c (ct b c) (ct c a) (ct a b) ≤ R i j k a b c t (ct c a) (ct a b) ∨
  ∃ D J : ℝ,
    let v := ct c a + ct a b - 1
    let q := (ct a b - ct c a) / (1 - v)
    let K := W j b + W k c
    let M := W i a + K / 2
    let δ := (W j b - W k c) / 2
    let f := Real.sqrt 2 / 3 * v - 0.1964 * v ^ 2 + 0.103 * v ^ 3
    0.9428 ≤ J ∧ J ≤ 0.948 + 0.16 * v ∧
    -Lneg j k ≤ D ∧ D ≤ 0.26 + 1.2 * v ∧
    M * (Real.pi - Astar - f - 0.16 * q ^ 2) - (W i a + K) * Astar + δ * (J * q)
      + (price i j k * a + price j k i * b + price k i j * c)
      + (M - lam j k b c * (1 + v) ^ (1 / 3 : ℝ) - δ * q) * D
      + (if 0 ≤ D then Qpos j k else Qneg j k) * D ^ 2
      ≤ R i j k a b c t (ct c a) (ct a b)

end KeplerHand.Ch2
