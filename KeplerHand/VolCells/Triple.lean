module

public import KeplerHand.VolCells.TetVolume

/-! Chapter 23, Section 1: the type 3 cells. Over a triangle `A B C` of sites the cell is empty unless
the sides are at least `2` and the circumradius is below `√2`; otherwise it is the disjoint union of the
tetrahedra `A B C y`, `y` running over the (at most two) points at distance `√2` from `A, B, C` that lie
in no open ball.

Argument. With `x, p, q` the sides and `y` at distance `√2` from the corners, the determinant `W` of
`A B C y` satisfies `4 W² = x² (8 rad2 - p² q²)`: this is `W = 2 Area · h` with `h² = 2 - R²` the squared
height of `y` over the plane and `R² = p² q² / (4 rad2)`. So `A - y, B - y, C - y` are independent exactly
if `R < √2`. All apexes have the same `W²`. Two with the same `W` differ by a vector that is orthogonal to
the plane and has no height, so they agree; two different ones have opposite `W`, so the tetrahedra lie on
opposite sides of the plane. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Vol
noncomputable section
open scoped Classical

/-! ### Independence and the determinant -/

theorem det4_ne_zero_iff (A B C y : V3) :
    det4 A B C y ≠ 0 ↔ LinearIndependent ℝ ![A - y, B - y, C - y] := by
  let L : V3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (L ∘ ![A - y, B - y, C - y])
  have hM : M.det = - det4 A B C y := by
    simp [M, L, Matrix.det_fin_three, det4]; ring
  rw [← L.toLinearMap.linearIndependent_iff_of_injOn L.injective.injOn]
  change _ ↔ LinearIndependent ℝ M.row
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hM, isUnit_iff_ne_zero,
    neg_ne_zero]

theorem linInd_triple (A B C y : V3) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    LinearIndependent ℝ (fun w : ({A, B, C} : Finset V3) => (w : V3) - y) ↔ det4 A B C y ≠ 0 := by
  let e : Fin 3 → ({A, B, C} : Finset V3) := ![⟨A, by simp⟩, ⟨B, by simp⟩, ⟨C, by simp⟩]
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [e]
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [det4_ne_zero_iff, ← linearIndependent_equiv (Equiv.ofBijective e he)]
  apply iff_of_eq
  congr 1
  ext i
  fin_cases i <;> rfl

theorem affInd_of_det (A B C y : V3) (h : det4 A B C y ≠ 0) :
    AffineIndependent ℝ ![A, B, C, y] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (3 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (3 : Fin 4))]
  convert (det4_ne_zero_iff A B C y).1 h using 1
  ext i
  fin_cases i <;> rfl

/-! ### The height of an apex -/

theorem det4_apex (A B C y : V3) (hAC : A ≠ C) (hA : dist y A = Real.sqrt 2)
    (hB : dist y B = Real.sqrt 2) (hC : dist y C = Real.sqrt 2) :
    4 * det4 A B C y ^ 2 = dist A C ^ 2 *
      (8 * rad2 (dist A C) (dist A B) (dist B C) - dist A B ^ 2 * dist B C ^ 2) := by
  have hx : dist A C ≠ 0 := dist_ne_zero.2 hAC
  rw [← det4_sq A B C y hAC, dist_comm A y, dist_comm C y, dist_comm B y, hA, hB, hC]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold rad2 perp axial
  rw [h2]
  field_simp
  ring

theorem dist_pos_tri {A B C : V3} (h : TriCell A B C) : A ≠ C := fun e => by
  have := h.1
  rw [e, dist_self] at this
  norm_num at this

theorem det4_ne_zero {A B C y : V3} (h : TriCell A B C) (hA : dist y A = Real.sqrt 2)
    (hB : dist y B = Real.sqrt 2) (hC : dist y C = Real.sqrt 2) : det4 A B C y ≠ 0 := by
  have hAC := dist_pos_tri h
  have k := det4_apex A B C y hAC hA hB hC
  have hx : 0 < dist A C := dist_pos.2 hAC
  have h4 := h.2.2.2.2
  intro h0
  rw [h0] at k
  have : 0 < dist A C ^ 2 *
      (8 * rad2 (dist A C) (dist A B) (dist B C) - dist A B ^ 2 * dist B C ^ 2) :=
    mul_pos (by positivity) (by linarith)
  linarith

/-- Apexes on the same side agree. -/
theorem apex_inj {A B C y y' : V3} (hA : dist y A = Real.sqrt 2)
    (hB : dist y B = Real.sqrt 2) (hC : dist y C = Real.sqrt 2) (hA' : dist y' A = Real.sqrt 2)
    (hB' : dist y' B = Real.sqrt 2) (hC' : dist y' C = Real.sqrt 2)
    (h0 : det4 A B C y ≠ 0) (h : det4 A B C y = det4 A B C y') : y = y' := by
  have a := dist_sq_coord y A
  have b := dist_sq_coord y B
  have c := dist_sq_coord y C
  have a' := dist_sq_coord y' A
  have b' := dist_sq_coord y' B
  have c' := dist_sq_coord y' C
  rw [hA] at a; rw [hB] at b; rw [hC] at c; rw [hA'] at a'; rw [hB'] at b'; rw [hC'] at c'
  -- `e = y' - y` is orthogonal to `u = B - A`, `v = C - A` and to `n = u × v`
  obtain ⟨u0, hu0⟩ : ∃ t, t = B 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ t, t = B 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ t, t = B 2 - A 2 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ t, t = C 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ t, t = C 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ t, t = C 2 - A 2 := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ t, t = y' 0 - y 0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ t, t = y' 1 - y 1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ t, t = y' 2 - y 2 := ⟨_, rfl⟩
  have eu : e0 * u0 + e1 * u1 + e2 * u2 = 0 := by
    subst_vars; linear_combination (-a' + b' + a - b) / 2
  have ev : e0 * v0 + e1 * v1 + e2 * v2 = 0 := by
    subst_vars; linear_combination (-a' + c' + a - c) / 2
  have en : e0 * (u1 * v2 - u2 * v1) + e1 * (u2 * v0 - u0 * v2) + e2 * (u0 * v1 - u1 * v0) = 0 := by
    subst_vars; unfold det4 at h; linear_combination -h
  have hn : (u1 * v2 - u2 * v1) ^ 2 + (u2 * v0 - u0 * v2) ^ 2 + (u0 * v1 - u1 * v0) ^ 2 ≠ 0 := by
    intro hz
    have z0 : u1 * v2 - u2 * v1 = 0 := by
      refine pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ?_ (sq_nonneg _))
      linarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u2 * v0 - u0 * v2),
        sq_nonneg (u0 * v1 - u1 * v0)]
    have z1 : u2 * v0 - u0 * v2 = 0 := by
      refine pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ?_ (sq_nonneg _))
      linarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u2 * v0 - u0 * v2),
        sq_nonneg (u0 * v1 - u1 * v0)]
    have z2 : u0 * v1 - u1 * v0 = 0 := by
      refine pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ?_ (sq_nonneg _))
      linarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u2 * v0 - u0 * v2),
        sq_nonneg (u0 * v1 - u1 * v0)]
    apply h0
    subst_vars
    unfold det4
    linear_combination (y 0 - A 0) * z0 + (y 1 - A 1) * z1 + (y 2 - A 2) * z2
  have k0 : e0 = 0 := by
    apply (mul_eq_zero.1 _).resolve_right hn
    linear_combination (u1 * v2 - u2 * v1) * en
      + (v1 * (u0 * v1 - u1 * v0) - v2 * (u2 * v0 - u0 * v2)) * eu
      + (u2 * (u2 * v0 - u0 * v2) - u1 * (u0 * v1 - u1 * v0)) * ev
  have k1 : e1 = 0 := by
    apply (mul_eq_zero.1 _).resolve_right hn
    linear_combination (u2 * v0 - u0 * v2) * en
      + (v2 * (u1 * v2 - u2 * v1) - v0 * (u0 * v1 - u1 * v0)) * eu
      + (u0 * (u0 * v1 - u1 * v0) - u2 * (u1 * v2 - u2 * v1)) * ev
  have k2 : e2 = 0 := by
    apply (mul_eq_zero.1 _).resolve_right hn
    linear_combination (u0 * v1 - u1 * v0) * en
      + (v0 * (u2 * v0 - u0 * v2) - v1 * (u1 * v2 - u2 * v1)) * eu
      + (u1 * (u1 * v2 - u2 * v1) - u0 * (u2 * v0 - u0 * v2)) * ev
  ext i
  fin_cases i
  · change y 0 = y' 0; linarith
  · change y 1 = y' 1; linarith
  · change y 2 = y' 2; linarith

/-- The signed height is affine: a point of the tetrahedron has the sign of the apex. -/
theorem det4_comb (A B C y : V3) (a b c d : ℝ) (h : a + b + c + d = 1) :
    det4 A B C (a • A + b • B + c • C + d • y) = d * det4 A B C y := by
  have : a = 1 - b - c - d := by linarith
  subst this
  simp only [det4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The cell as a set -/

theorem joinCell_triple (S : Finset V3) (A B C : V3) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    joinCell S {A, B, C} = {z | ∃ y ∈ apexSet S A B C, det4 A B C y ≠ 0 ∧ z ∈ openTet A B C y} := by
  have sum3 : ∀ {M : Type} [AddCommMonoid M] (f : V3 → M),
      ∑ w ∈ ({A, B, C} : Finset V3), f w = f A + f B + f C := fun f => by
    rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]),
      Finset.sum_singleton, add_assoc]
  ext z
  simp only [joinCell, Set.mem_ofPred_eq, linInd_triple A B C _ hAB hBC hAC, sum3]
  refine exists_congr fun y => and_congr ?_ (and_congr Iff.rfl ?_)
  · simp only [Apex, Kset, apexSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    tauto
  · constructor
    · rintro ⟨c, hc, hs, rfl⟩
      refine ⟨c A, c B, c C, 1 - (c A + c B + c C), hc A (by simp), hc B (by simp), hc C (by simp),
        by linarith, by ring, ?_⟩
      module
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, hs, rfl⟩
      refine ⟨fun w => if w = A then a else if w = B then b else c, ?_, ?_, ?_⟩
      · intro w _
        dsimp only
        split_ifs <;> assumption
      · simp only [ite_true, hAB.symm, hAC.symm, hBC.symm, ite_false]; linarith
      · simp only [ite_true, hAB.symm, hAC.symm, hBC.symm, ite_false]
        have : d = 1 - a - b - c := by linarith
        subst this
        module

/-- Type 3 cells are unions of at most two disjoint tetrahedra. -/
theorem tripleCell : TripleCell := by
  intro S hS A hA B hB C hC hAB hBC hAC
  rw [joinCell_triple S A B C hAB hBC hAC]
  constructor
  · intro hT
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨y, ⟨yA, yB, yC, _⟩, hd, _⟩
    apply hT
    have k := det4_apex A B C y hAC yA yB yC
    have p2 : 2 ≤ dist A B := hS hA hB hAB
    have q2 : 2 ≤ dist B C := hS hB hC hBC
    have x2 : 2 ≤ dist A C := hS hA hC hAC
    have hp : 0 < 4 * det4 A B C y ^ 2 := by positivity
    rw [k] at hp
    have h1 := pos_of_mul_pos_right hp (by positivity)
    have h2 : 0 < dist A B ^ 2 * dist B C ^ 2 := by positivity
    exact ⟨x2, p2, q2, by linarith, by linarith⟩
  · intro hT
    have nz : ∀ y ∈ apexSet S A B C, det4 A B C y ≠ 0 := fun y hy =>
      det4_ne_zero hT hy.1 hy.2.1 hy.2.2.1
    have inj : ∀ y ∈ apexSet S A B C, ∀ y' ∈ apexSet S A B C, det4 A B C y = det4 A B C y' →
        y = y' := fun y hy y' hy' h =>
      apex_inj hy.1 hy.2.1 hy.2.2.1 hy'.1 hy'.2.1 hy'.2.2.1 (nz y hy) h
    have sq : ∀ y ∈ apexSet S A B C, ∀ y' ∈ apexSet S A B C,
        det4 A B C y = det4 A B C y' ∨ det4 A B C y = - det4 A B C y' := fun y hy y' hy' => by
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      have k := det4_apex A B C y hAC hy.1 hy.2.1 hy.2.2.1
      have k' := det4_apex A B C y' hAC hy'.1 hy'.2.1 hy'.2.2.1
      linarith
    refine ⟨?_, ?_, fun y hy => affInd_of_det A B C y (nz y hy), ?_⟩
    · rcases (apexSet S A B C).eq_empty_or_nonempty with h | ⟨y₀, h₀⟩
      · rw [h]; exact Set.finite_empty
      · refine Set.Finite.of_injOn (f := det4 A B C)
          (t := {det4 A B C y₀, - det4 A B C y₀}) ?_ ?_ (Set.toFinite _)
        · intro y hy
          simpa using sq y hy y₀ h₀
        · intro y hy y' hy' h
          exact inj y hy y' hy' h
    · ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact exists_congr fun y => and_congr_right fun hy => and_iff_right (nz y hy)
    · intro y hy y' hy' hne
      change Disjoint (openTet A B C y) (openTet A B C y')
      rw [Set.disjoint_left]
      rintro z ⟨a, b, c, d, -, -, -, hd, hs, rfl⟩ ⟨a', b', c', d', -, -, -, hd', hs', hz⟩
      have e := congrArg (det4 A B C) hz
      rw [det4_comb _ _ _ _ _ _ _ _ hs, det4_comb _ _ _ _ _ _ _ _ hs'] at e
      rcases sq y hy y' hy' with h | h
      · exact hne (inj y hy y' hy' h)
      · rw [h] at e
        have : (d + d') * det4 A B C y' = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact nz y' hy' h

end
end KeplerHand.Vol
