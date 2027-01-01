module

public import KeplerHand.Ch7B.Defs
public import KeplerHand.Contracts.Insertion
public import KeplerHand.Ch2TwoContacts
public import KeplerHand.Trig

/-! Chapter 7, Section 3, first step: at a fixed circle and a fixed base, move the other two
sides until one of them is a contact with positive planar complement. The two contributions have
the `FL` form of Chapter 2, so its pair concavity (`pairCurv_cube`) applies.

* `scoreC`: the score in the planar complements `θ, φ, r`.
* `insScoreOut_circ`: it is the score of `ExteriorFace` on the circle.
* `reduce`: "we can move to a cap without increasing the score; interchange `j, k` if necessary". -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- the coefficient `λ` of an `FL` side, `a` the lift at `F` -/
noncomputable def lamFL (a c : ℝ) : ℝ :=
  (2.218 + 0.14 * a + 0.36 * c) / (1 + (a + c) / 2) ^ (1 / 3 : ℝ)

/-- the score on a circle of height `h`, in the planar complements `θ` (base), `φ, r` -/
noncomputable def scoreC (a b c h θ φ r : ℝ) : ℝ :=
  1.79 * (1 + circT h θ) ^ (1 / 3 : ℝ) * circB h θ - 0.78 * (0.5 - circT h θ)
    + edgeTerm (cubeEdge (2.46 + 0.46 * c) (lamFL a c)) (fun _ => 0) h φ
    + edgeTerm (cubeEdge (2.46 + 0.46 * b) (lamFL a b)) (fun _ => 0) h r
    - (3.46 + 0.46 * (b + c)) * Astar + 2.50 * a + 0.925 * (b + c)

theorem scoreC_swap (a b c h θ φ r : ℝ) : scoreC a b c h θ φ r = scoreC a c b h θ r φ := by
  unfold scoreC; ring

theorem coefFL_eq (a c x : ℝ) :
    coefFL a c x = 2.46 + 0.46 * c - cubeEdge (2.46 + 0.46 * c) (lamFL a c) x := by
  unfold coefFL cubeEdge lamFL; ring

theorem insScoreOut_circ {a b c h θ φ r : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp θ φ r) :
    insScoreOut a b c (circT h θ) (circT h φ) (circT h r) = scoreC a b c h θ φ r := by
  have e1 := (circleFormulas h θ φ r h0 h1 H).2.2.1
  have e2 := (circleFormulas h φ r θ h0 h1 H.rot).2.2.1
  have e3 := (circleFormulas h r θ φ h0 h1 H.rot.rot).2.2.1
  have s := sum_weights 1.46 (1 + 0.46 * b) (1 + 0.46 * c) (circT h θ) (circT h φ) (circT h r)
  unfold insScoreOut scoreC edgeTerm
  rw [coefFL_eq, coefFL_eq, insC, insD]
  rw [e1, e2, e3] at *
  linear_combination s

/-- the facts on one `FL` side that Chapter 2 supplies -/
theorem fl_facts {a c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.26) (c0 : 0 ≤ c) (c1 : c ≤ 0.26) :
    2 ≤ 2.46 + 0.46 * c ∧ 1.77 ≤ lamFL a c ∧ lamFL a c ≤ 2.251 ∧
      lamFL a c * (1 + 0.34) ^ (1/3 : ℝ) ≤ 2.46 + 0.46 * c ∧
      2.46 + 0.46 * c ≤ lamFL a c * (1 + contact (1 + a) (1 + c)) ^ (1/3 : ℝ) := by
  have := Ch2A.edge_facts (l := .F) (m := .L) (Or.inr (Or.inl ⟨rfl, rfl⟩)) a0 a1 c0 c1
  have e : Ch2.W .F a + Ch2.W .L c = 2.46 + 0.46 * c := by
    simp only [Ch2.W, Ch2.wt, Ch2.sl]; ring
  rw [e] at this
  exact this

theorem reduce
    (H : ∀ a b c h θ φ r : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c ≤ 0.26 → 0.63 ≤ h → h < 1 →
      IsComp θ φ r → circT h θ < 0.39 → circT h φ = contact (1 + a) (1 + c) → 0 < φ →
      circT h r ≤ contact (1 + a) (1 + b) → 0 ≤ scoreC a b c h θ φ r) : ExteriorFace := by
  intro a b c t X Y I
  have a0 := I.a0; have b0 := I.b0; have c0 := I.c0; have s := I.sum
  have a1 : a ≤ 0.26 := by linarith
  have b1 : b ≤ 0.26 := by linarith
  have c1 : c ≤ 0.26 := by linarith
  obtain ⟨p1, p2, p3, p4, -⟩ := fl_facts a0 a1 c0 c1
  obtain ⟨q1, q2, q3, q4, -⟩ := fl_facts a0 a1 b0 b1
  have X1 := (contactSmall a c a0 c0 (by linarith)).2
  have Y1 := (contactSmall a b a0 b0 (by linarith)).2
  have X0 := (contactBounds a c a0 a1 c0 c1).2.2.2.2.1
  have Y0 := (contactBounds a b a0 a1 b0 b1).2.2.2.2.1
  have hX := I.hX; have hY := I.hY; have ht := I.t_hi
  obtain ⟨h, θ, φ, r, hh, h1, C, rfl, rfl, rfl⟩ := circleExists 0.63 t X Y (by norm_num)
    (by norm_num) (by linarith) (by linarith [I.X_hi]) (by linarith [I.Y_hi]) I.height
  have h0 : 0 < h := by linarith
  rw [insScoreOut_circ h0 h1 C]
  obtain ⟨φ', r', C', T1, T2, cap, le⟩ := oneCap h (contact (1 + a) (1 + c))
    (contact (1 + a) (1 + b)) φ r θ
    (cubeEdge (2.46 + 0.46 * c) (lamFL a c)) (cubeEdge (2.46 + 0.46 * b) (lamFL a b))
    (fun _ => 0) (fun _ => 0) h0 h1 (continuous_cubeEdge _ _) (continuous_cubeEdge _ _)
    continuous_const continuous_const (by linarith) (by linarith) C.rot hX hY
    (by linarith) (by linarith) (fun y₁ y₂ C' u v =>
      pairCurv_cube (c₃ := 0.39) (by linarith) (by linarith) (by norm_num) p1 q1 p2 p3 q2 q3 p4 q4
        (by linarith) (by linarith) h y₁ y₂ θ hh h1 C' u v ht.le)
  have key : 0 ≤ scoreC a b c h θ φ' r' := by
    rcases cap with ⟨e, p⟩ | ⟨e, p⟩
    · exact H a b c h θ φ' r' a0 b0 c0 s hh h1 C'.rot.rot ht e p T2
    · rw [scoreC_swap]
      have D := C'.rot.rot
      exact H a c b h θ r' φ' a0 c0 b0 (by linarith) hh h1
        ⟨D.1, D.2.2.1, D.2.1, by linarith [D.2.2.2]⟩ ht e p T1
  unfold scoreC at key ⊢
  linarith

end KeplerHand.Ch7B
