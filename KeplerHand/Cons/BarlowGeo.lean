module

public import KeplerHand.Defs

/-! Section 24, "Twelve contacts at every ball": geometry of a triangular layer in space.
`Frame a b n`: `a`, `b` generate the triangular lattice of spacing `2`, `n` is a unit normal. -/

@[expose] public section

open Real
namespace KeplerHand.Cons.Barlow

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The distance `√(8/3)` of neighboring layers. -/
noncomputable def hh : ℝ := √(8 / 3)
theorem hh_sq : hh ^ 2 = 8 / 3 := sq_sqrt (by norm_num)
theorem hh_pos : 0 < hh := sqrt_pos.2 (by norm_num)

structure Frame (a b n : V3) : Prop where
  aa : ⟪a, a⟫ = 4
  bb : ⟪b, b⟫ = 4
  ab : ⟪a, b⟫ = 2
  nn : ⟪n, n⟫ = 1
  an : ⟪a, n⟫ = 0
  bn : ⟪b, n⟫ = 0

theorem Frame.neg {a b n : V3} (h : Frame a b n) : Frame a b (-n) :=
  ⟨h.aa, h.bb, h.ab, by rw [inner_neg_neg, h.nn], by simp [h.an], by simp [h.bn]⟩

/-- A unit normal exists. -/
theorem exists_frame {a b : V3} (aa : ⟪a, a⟫ = 4) (bb : ⟪b, b⟫ = 4) (ab : ⟪a, b⟫ = 2) :
    ∃ n, Frame a b n := by
  let f : V3 →ₗ[ℝ] ℝ × ℝ := (innerₛₗ ℝ a).prod (innerₛₗ ℝ b)
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have hm' : ⟪a, m⟫ = 0 ∧ ⟪b, m⟫ = 0 := by simpa [f, Prod.ext_iff] using hm
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 m0
  refine ⟨‖m‖⁻¹ • m, aa, bb, ab, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [real_inner_smul_right, hm'.1, mul_zero]
  · rw [real_inner_smul_right, hm'.2, mul_zero]

/-- A vector orthogonal to `a`, `b`, `n` vanishes. -/
theorem Frame.eq_zero {a b n z : V3} (h : Frame a b n) (ha : ⟪a, z⟫ = 0) (hb : ⟪b, z⟫ = 0)
    (hn : ⟪n, z⟫ = 0) : z = 0 := by
  by_contra z0
  have li : LinearIndependent ℝ ![a, 2 • b - a, n, z] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · intro e; have := h.aa; simp at e; simp [e] at this
      · intro e
        have e' : 2 • b - a = 0 := by simpa using e
        have : ⟪2 • b - a, 2 • b - a⟫ = 12 := by
          simp only [two_smul, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
            h.aa, h.bb, h.ab, real_inner_comm a b]
          norm_num
        rw [e'] at this; simp at this
      · intro e; have := h.nn; simp at e; simp [e] at this
      · simpa using z0
    · have e1 : ⟪a, 2 • b - a⟫ = 0 := by
        simp only [two_smul, inner_sub_right, inner_add_right, h.aa, h.ab]; norm_num
      have e2 : ⟪2 • b - a, n⟫ = 0 := by
        simp only [two_smul, inner_sub_left, inner_add_left, h.an, h.bn]; norm_num
      have e3 : ⟪2 • b - a, z⟫ = 0 := by
        simp only [two_smul, inner_sub_left, inner_add_left, ha, hb]; norm_num
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simpa using e1
        | simpa using e2
        | simpa using e3
        | simpa using h.an
        | simpa using ha
        | simpa using hn
        | (rw [real_inner_comm]; first
            | simpa using e1
            | simpa using e2
            | simpa using e3
            | simpa using h.an
            | simpa using ha
            | simpa using hn)
  have := li.fintype_card_le_finrank
  simp at this

/-- Coordinates in the frame. -/
theorem Frame.coords {a b n : V3} (h : Frame a b n) (z : V3) :
    ∃ x y t : ℝ, z = x • a + y • b + t • n := by
  refine ⟨(2 * ⟪a, z⟫ - ⟪b, z⟫) / 6, (2 * ⟪b, z⟫ - ⟪a, z⟫) / 6, ⟪n, z⟫, ?_⟩
  rw [← sub_eq_zero]
  have ba : ⟪b, a⟫ = 2 := by rw [real_inner_comm, h.ab]
  have na : ⟪n, a⟫ = 0 := by rw [real_inner_comm, h.an]
  have nb : ⟪n, b⟫ = 0 := by rw [real_inner_comm, h.bn]
  apply h.eq_zero <;>
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h.aa, h.bb, h.ab, h.an,
      h.bn, h.nn, ba, na, nb] <;> ring

/-- Squared length in the frame. -/
theorem Frame.sq {a b n : V3} (h : Frame a b n) (x y t : ℝ) :
    ⟪x • a + y • b + t • n, x • a + y • b + t • n⟫ = 4 * (x ^ 2 + x * y + y ^ 2) + t ^ 2 := by
  have ba : ⟪b, a⟫ = 2 := by rw [real_inner_comm, h.ab]
  have na : ⟪n, a⟫ = 0 := by rw [real_inner_comm, h.an]
  have nb : ⟪n, b⟫ = 0 := by rw [real_inner_comm, h.bn]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_left, h.aa,
    h.bb, h.ab, h.an, h.bn, h.nn, ba, na, nb]
  ring

theorem touch_iff {x y : V3} : dist x y = 2 ↔ ⟪x - y, x - y⟫ = 4 := by
  rw [real_inner_self_eq_norm_sq, dist_eq_norm]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg (x - y)]

/-- "On each side of the plane of the triangle there is at most one [cap], above the centroid at
height `√(8/3)`." -/
theorem cap_pos {a b n v y : V3} (h : Frame a b n) (h0 : dist y v = 2) (h1 : dist y (v + a) = 2)
    (h2 : dist y (v + b) = 2) :
    y = v + (1 / 3 : ℝ) • (a + b) + hh • n ∨ y = v + (1 / 3 : ℝ) • (a + b) - hh • n := by
  obtain ⟨p, q, t, e⟩ := h.coords (y - v)
  rw [touch_iff] at h0 h1 h2
  have e1 : y - (v + a) = (p - 1) • a + q • b + t • n := by
    rw [← sub_sub, e]; module
  have e2 : y - (v + b) = p • a + (q - 1) • b + t • n := by
    rw [← sub_sub, e]; module
  rw [e, h.sq] at h0
  rw [e1, h.sq] at h1
  rw [e2, h.sq] at h2
  have hp : p = 1 / 3 := by linarith
  have hq : q = 1 / 3 := by linarith
  subst hp hq
  have ht : (t - hh) * (t + hh) = 0 := by nlinarith [hh_sq]
  have ey : y = v + ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + t • n) := by rw [← e]; abel
  rcases mul_eq_zero.1 ht with ht | ht
  · left; rw [ey, sub_eq_zero.1 ht]; module
  · right; rw [ey, eq_neg_of_add_eq_zero_left ht]; module

/-- Every point of a plane is within `2/√3` of a point of the triangular lattice. -/
theorem lattice_near (x y : ℝ) :
    ∃ i j : ℤ, (x - i) ^ 2 + (x - i) * (y - j) + (y - j) ^ 2 ≤ 1 / 3 := by
  have x0 := Int.fract_nonneg x
  have x1 := (Int.fract_lt_one x).le
  have y0 := Int.fract_nonneg y
  have y1 := (Int.fract_lt_one y).le
  have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
  have hy : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
  generalize Int.fract x = p at *
  generalize Int.fract y = q at *
  generalize ⌊x⌋ = i at *
  generalize ⌊y⌋ = j at *
  subst hx hy
  by_contra! H
  have a1 := H (i + 1) j
  have a2 := H i (j + 1)
  push_cast at a1 a2
  rcases le_total (p + q) 1 with h | h
  · have a0 := H i j
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 a0.le), mul_nonneg x0 (sub_nonneg.2 a1.le),
      mul_nonneg y0 (sub_nonneg.2 a2.le), sq_nonneg (p - q), sq_nonneg (p - 1 / 3),
      sq_nonneg (q - 1 / 3), sq_nonneg (p + q - 2 / 3)]
  · have a0 := H (i + 1) (j + 1)
    push_cast at a0
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 a0.le),
      mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 a1.le),
      mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 a2.le), sq_nonneg (p - q), sq_nonneg (p - 2 / 3),
      sq_nonneg (q - 2 / 3), sq_nonneg (p + q - 4 / 3)]

end KeplerHand.Cons.Barlow
