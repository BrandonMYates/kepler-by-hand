module

public import KeplerHand.Main
public import KeplerHand.Equality
public import KeplerHand.Ch9A.Draw
public import KeplerHand.Ch9Short.Near
public import KeplerHand.Trig.Signed
public import KeplerHand.Ch18.PrintedEdge
public import KeplerHand.Ch20.Printed
public import KeplerHand.Ch4B.PrintedTheorem
public import KeplerHand.Ch5.PrintedLemma
public import KeplerHand.VolSector.Lemma
public import KeplerHand.Density
public import KeplerHand.ThreeRows.Printed
public import KeplerHand.ThreeRows.PrintedMotion

/-! The numbered theorems, lemmas and corollaries of the paper, under their printed numbers. No statement here
has an open hypothesis. Theorems 1 and 2 of the paper are called A and B in the text.

Conventions. `IsLocal p` says `1 ≤ |pᵢ| ≤ 1.26` and `|pᵢ - pⱼ| ≥ 1`; `U p = ∑ (|pᵢ| - 1)`, so `E = U p / .26`.
`IsHullTri p T` says that `T` is a triangulated hull of the directions of `p` with all face planes at height
greater than `.63`; `hullTriExists` proves that there is one when the directions cover. `T.excess` is `H`.
`tᵢ` is the dot of the side opposite corner `i`, and `ang`, `sgnAng` are the angles `αᵢ` and `bᵢ`. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace BigOperators
namespace KeplerHand.Paper
noncomputable section

/-! ### Section 1 -/

/-- **Lemma 1.1.** -/
theorem lemma_1_1 (n : ℕ) (p : Fin n → V3) (hn : 15 ≤ n) (hp : IsLocal p) :
    (n : ℝ) - U p / 0.26 < 11.991 := main_harmonicBound n p hn hp

/-! ### Section 2 -/

/-- **Theorem 2.1.** -/
theorem theorem_2_1 (p : Fin 14 → V3) (hp : IsLocal p) : 2 < U p / 0.26 := by
  have := main_fourteenBound p hp
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- **Lemma 2.1.** The formula for `bᵢ`, `αᵢ = bⱼ + bₖ`, and the nonnegative sum across a shared edge. The face
`x v w` lies on the other side of the edge `v w`; `p`, `p'` are the unit normals of the two face planes. -/
theorem lemma_2_1 {u v w p : V3} {h : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (L : LinearIndependent ℝ ![u, v, w]) (F : TrigSigned.FaceNormal p h u v w) :
    let t₁ := ⟪v, w⟫; let t₂ := ⟪w, u⟫; let t₃ := ⟪u, v⟫
    let D := gramD t₁ t₂ t₃
    sgnAng t₁ t₂ t₃ = Real.arctan ((1 + t₁ - t₂ - t₃) / √D) ∧
    sgnAng t₂ t₃ t₁ = Real.arctan ((1 + t₂ - t₃ - t₁) / √D) ∧
    sgnAng t₃ t₁ t₂ = Real.arctan ((1 + t₃ - t₁ - t₂) / √D) ∧
    ang t₁ t₂ t₃ = sgnAng t₂ t₃ t₁ + sgnAng t₃ t₁ t₂ ∧
    ∀ (x p' z : V3) (h' : ℝ), ‖x‖ = 1 → LinearIndependent ℝ ![x, v, w] →
      TrigSigned.FaceNormal p' h' x v w → ⟪p', u⟫ ≤ h' → TrigSigned.SideNormal z v w u → ⟪z, x⟫ < 0 →
      0 ≤ sgnAng t₁ t₂ t₃ + sgnAng t₁ ⟪w, x⟫ ⟪x, v⟫ :=
  TrigSigned.lemma_signed hu hv hw L F

/-- **Lemma 2.2** (triangle inequality), (2.4) in every row of (2.2). `Ch2.R` is the expression `R`. -/
theorem lemma_2_2 (l₁ l₂ l₃ : Ch2.Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) (hl : Ch2.Allowed l₁ l₂ l₃)
    (hu : Ch2.Lifts u₁ u₂ u₃) (h₁ : -1 < t₁) (h₂ : -1 < t₂) (h₃ : -1 < t₃)
    (c₁ : t₁ ≤ contact (1 + u₂) (1 + u₃)) (c₂ : t₂ ≤ contact (1 + u₃) (1 + u₁))
    (c₃ : t₃ ≤ contact (1 + u₁) (1 + u₂)) (hh : HeightGe 0.63 t₁ t₂ t₃) :
    0 ≤ Ch2.R l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ :=
  main_triangleIneq l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ hl hu h₁ h₂ h₃ c₁ c₂ c₃ hh

/-- **Lemma 2.3**, the three items; the second item has the parts `H = 2` and `H = 3`. -/
theorem lemma_2_3 : AppA13 ∧ (AppA14Two ∧ AppA14Three) ∧ AppA14Four :=
  ⟨appA13, ⟨appA14Two, appA14Three⟩, appA14Four'⟩

/-! ### Sections 3 to 5 -/

/-- **Lemma 3.1.** `Zsum T S` is `Z(S)`. -/
theorem lemma_3_1 (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) (S : Finset (Fin 13)) (hS : IsSupported T S) :
    ((∀ v, T.deg v ≤ 7) → ¬ 4 * Y 6 + 5 * Y 5 ≤ Zsum T S) ∧
    ((∀ v, T.deg v ≤ 6) → (∀ v, 5 ≤ T.deg v → v ∈ S) → ¬ 4 * Y 6 + 6 * Y 5 ≤ Zsum T S) := by
  obtain ⟨a, b⟩ := Ch3A.newS main_s1 p T hp hT hU S hS
  exact ⟨fun h => not_le.2 (a h), fun h k => not_le.2 (b h k)⟩

/-- **Theorem 4.1.** The two hexagons of (F9) are given by their lists of faces. -/
theorem theorem_4_1 (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) :
    ∑ v, (T.deg v - 5) ≤ 4 ∧
      (∑ v, (T.deg v - 5) = 4 → T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces) :=
  ⟨main_excessLeFour p T hp hT hU, main_excessFour p T hp hT hU⟩

open PrintedHexagon in
/-- **Theorem 4.1**, last sentence, as printed. At `H = 4` the vertices can be named by the letters of (F1) so
that the triangulation is (F1) with `bd` or `Dd` flipped, and it is the hexagon with `v = 2` or `v = 3` whose
vertices `P Q X Y | S₀ … S₅ | D M E` are named by the row of (F9). `F1` and `faces` are the printed lists of
faces of (F1) and of Section 6.2. -/
theorem theorem_4_1_hexagons (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) (h : ∑ v, (T.deg v - 5) = 4) :
    ∃ a A x c C b B i I d D e E : Fin 13, [a, A, x, c, C, b, B, i, I, d, D, e, E].Nodup ∧
      ((T.faces = flipEdge (F1 a A x c C b B i I d D e E) b d e i ∧
          T.faces = faces 2 i e b d (six A c a B D E) x C I) ∨
       (T.faces = flipEdge (F1 a A x c C b B i I d D e E) D d e E ∧
          T.faces = faces 3 e E d D (six a b i A I B) c x C)) :=
  hexagons_printed (main_excessFour p T hp hT hU h)

/-- **Lemma 4.1.** -/
theorem lemma_4_1 (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (hU : U p ≤ 0.26) :
    T.excess ≤ 5 ∧ ∀ S : Finset (Fin 13), (∀ a ∈ S, ∀ b ∈ S, ¬ T.Adj a b) →
      ∑ v ∈ S, (T.deg v - 5) ≤ 2 :=
  ⟨Ch4A.excessLeFive astarBounds piBounds (Ch2.sum5 main_triangleIneq) p T hp hT hU,
    main_noIndep p T hp hT hU⟩

/-- **Lemma 5.1.** The preceding exclusion that is used is the second half of Lemma 4.1. The descriptions are
given by their lists of faces: the insertion, and the three graphs that the second description allows. -/
theorem lemma_5_1 (T : SphereTri 13) (h : T.excess = 3) (hi : T.NoIndepThree) :
    T.IsoTo insertionFaces ∨ T.IsoTo ringFanFaces ∨ T.IsoTo ringEars1Faces ∨ T.IsoTo ringEars2Faces :=
  excessThreeRings T h hi

/-- **Lemma 5.1** in the words of the paper. `RingDescription` has one field for each clause of the second
description. -/
theorem lemma_5_1_printed (T : SphereTri 13) (h : T.excess = 3) (hi : T.NoIndepThree) :
    Ch5Lemma.InsertedInConstantFive T ∨
      ∃ A B X Y M I x r t s, Ch5Lemma.RingDescription T A B X Y M I x r t s :=
  Ch5Lemma.lemma_rings_printed T h hi

/-! ### Section 9 -/

/-- **Theorem 9.1.** -/
theorem theorem_9_1 (p : Fin 13 → V3) (T : SphereTri 13) (hp : IsLocal p) (hT : IsHullTri p T)
    (h : ∑ v, (T.deg v - 5) = 2) : 0.26 < U p := main_excessTwo p T hp hT h

/-- The array `K` of Lemma 9.1, for one `F`, on the indices `0, …, n`. `D i` is `fᵢ'(0)`. -/
def drawK {n : ℕ} (F : (Fin n → ℝ) → ℝ) (M : Fin n → Fin n → ℝ) (D E : Fin n → ℝ) (s : ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.cons (Fin.cons (F 0) fun i => F 0 + 1 / 2 * (D i - s * E i))
    fun i => Fin.cons (F 0 + 1 / 2 * (D i - s * E i))
      fun j => 1 / 2 * (F (Pi.single i 1) + F (Pi.single j 1) - M i j)

/-- **Lemma 9.1** (two draws), (D). The affine interpolation `C` and the quadratic `Hᵢ` are written out; the
lemma holds for any numbers `D ν i` that satisfy the second comparison, in particular for `fᵢ'(0)`. -/
theorem lemma_9_1 {n : ℕ} {ι : Type*} [Finite ι] [Nonempty ι] (R : ℝ) (F : ι → (Fin n → ℝ) → ℝ)
    (M : ι → Fin n → Fin n → ℝ) (D E : ι → Fin n → ℝ) (p : Fin n → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) (hR : ⨅ ν, F ν p ≤ R)
    (hM : ∀ ν i, M ν i i = 0) (hM' : ∀ ν i j, M ν i j = M ν j i)
    (h₁ : ∀ ν (q : Fin n → ℝ) (i j : Fin n), i ≠ j → (∀ l, 0 ≤ q l) → ∑ l, q l ≤ 1 → 0 < q i + q j →
      q i / (q i + q j) * F ν (Function.update (Function.update q i (q i + q j)) j 0)
        + q j / (q i + q j) * F ν (Function.update (Function.update q j (q i + q j)) i 0)
        - M ν i j * q i * q j ≤ F ν q)
    (h₂ : ∀ ν (i : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      F ν 0 + D ν i * x + (F ν (Pi.single i 1) - F ν 0 - D ν i) * x ^ 2 - E ν i * x ^ 2 * (1 - x)
        ≤ F ν (Pi.single i x)) :
    let q : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ l, p l) p
    ∑ i, ∑ j, q i * q j * ⨅ ν, drawK (F ν) (M ν) (D ν) (E ν) (∑ l, p l) i j ≤ R := by
  intro q
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact sub_nonneg.2 hs
    · exact hp i
  refine le_trans (le_ciInf fun ν => ?_) hR
  have key := Ch9.twoDraw n (F ν) (M ν) (D ν) (E ν) (hM ν) (hM' ν)
    (fun r i j hij hr hr1 => by
      rcases (add_nonneg (hr i) (hr j)).eq_or_lt with h0 | h0
      · have a : r i = 0 := by linarith [hr i, hr j]
        have b : r j = 0 := by linarith [hr i, hr j]
        simp [a, b]
      · have := mul_le_mul_of_nonneg_left (h₁ ν r i j hij hr hr1 h0) h0.le
        refine le_trans (le_of_eq ?_) this
        field_simp)
    (fun i x h0 h1 => by
      refine le_trans (le_of_eq ?_) (h₂ ν i x h0 h1); ring)
    p hp hs
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow ν) (mul_nonneg (hq i) (hq j)))
    (le_trans (le_of_eq ?_) key)
  simp only [Fin.sum_univ_succ, q, drawK, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  have e : ∀ i, p i * (1 - ∑ l, p l) * (F ν 0 + 1 / 2 * (D ν i - (∑ l, p l) * E ν i)) =
      (1 - ∑ l, p l) * (p i * (F ν 0 + (D ν i - (∑ l, p l) * E ν i) / 2)) := fun i => by ring
  have e' : ∀ i, (1 - ∑ l, p l) * p i * (F ν 0 + 1 / 2 * (D ν i - (∑ l, p l) * E ν i)) =
      (1 - ∑ l, p l) * (p i * (F ν 0 + (D ν i - (∑ l, p l) * E ν i) / 2)) := fun i => by ring
  have e'' : ∀ i j, p i * p j * (1 / 2 * (F ν (Pi.single i 1) + F ν (Pi.single j 1) - M ν i j)) =
      p i * p j * ((F ν (Pi.single i 1) + F ν (Pi.single j 1) - M ν i j) / 2) := fun i j => by ring
  simp only [e, e', e'', ← Finset.mul_sum]
  ring

/-- **Lemma 9.2.** -/
theorem lemma_9_2 {P Q R X Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (h₁ : max Q R ≤ 50 * min Q R) (h₂ : 0.527 * max Q R ≤ P + 0.908 * min Q R)
    (hY : 0.5 ≤ Y) (hYX : Y ≤ X) (hX : X ≤ 0.63) :
    ConcaveOn ℝ (Icc (11 / 27) 0.5)
      (fun t => P * ang t X Y + Q * ang X Y t + R * ang Y t X) := by
  have a := le_max_left Q R
  have b := le_max_right Q R
  have c := min_le_left Q R
  have d := min_le_right Q R
  exact Short.near_concave angDeriv₁ angDeriv₂ angDeriv₃ gramDeriv hP.le hQ.le hR.le
    (by linarith) (by linarith) (by linarith) (by linarith) hY hYX hX

/-! ### Section 10. A side is given by `pᵢ = 1 - tᵢ`; `rdot`, `gramD`, `gramM2` are `rᵢ`, `D`, `M²`. -/

/-- **Lemma 10.1.** `Mot` is the motion `ṗᵢ = -pᵢ` and `Δ = -F d/ds`, so the derivative is `-Δ/F`. The first
part is `(1 + ρ²)' = 1 + ρ²`, that is `(1/(1-h²))' = 1/(1-h²)`: the height increases. By cyclic symmetry the
corner `1` stands for all three. -/
theorem lemma_10_1 {x y z : ℝ → ℝ} {s : ℝ} (h : ThreeRows.Printed.Mot x y z s)
    (T : TriDots (x s) (y s) (z s)) (hx : -0.207 ≤ x s ∧ x s ≤ 0.5) (hy : -0.207 ≤ y s ∧ y s ≤ 0.5)
    (hz : -0.207 ≤ z s ∧ z s ≤ 0.5) :
    HasDerivAt (fun s => 1 + gramD (x s) (y s) (z s) / gramM2 (x s) (y s) (z s))
      (1 + gramD (x s) (y s) (z s) / gramM2 (x s) (y s) (z s)) s ∧
    HasDerivAt (fun s => sgnAng (x s) (y s) (z s))
      (-(rdot (x s) (y s) (z s) * ((1 - x s) / (2 * (2 - (1 - x s))))) / √(gramD (x s) (y s) (z s))) s ∧
    ∃ Δα, 0 < Δα ∧
      HasDerivAt (fun s => ang (x s) (y s) (z s)) (-Δα / √(gramD (x s) (y s) (z s))) s := by
  refine ⟨ThreeRows.Printed.ratio_deriv h ?_, ThreeRows.Printed.sgn_dot h T, _,
    ThreeRows.Printed.Dal_pos hx.2 hy.1 hy.2 hz.1 hz.2, ThreeRows.Printed.ang_dot h T⟩
  have a : 0 < 1 - x s := by linarith [T.hi₁]
  have b : 0 < 1 - y s := by linarith [T.hi₂]
  have c : 0 < 1 - z s := by linarith [T.hi₃]
  unfold gramM2; positivity

/-- **Lemma 10.2.** `p = pᵢ`, `b`, `c` the other two, `q = b + c`, `r = q - p`; `Lq` is `L`, with its two
printed end values. -/
theorem lemma_10_2 {p b c : ℝ} (hb : 1 / 2 ≤ b) (hc : 1 / 2 ≤ c) (hp : 16 / 27 ≤ p) (hp' : p ≤ 1.207)
    (hq : p + b + c ≤ 2.714) (hD : 0 ≤ gramD (1 - p) (1 - b) (1 - c)) :
    ThreeRows.Printed.Lq p 1 = (2.35 - 1.35 * p) * (p - 1) ∧
    ThreeRows.Printed.Lq p (2.714 - p) = (2.25 - 1.19 * p) * (p - (2.714 - p)) ∧
    ThreeRows.Printed.Lq p (b + c) ≤
      -(√(gramD (1 - p) (1 - b) (1 - c)) / √(gramM2 (1 - p) (1 - b) (1 - c)) * (b + c - p)) :=
  ⟨(ThreeRows.Printed.Lq_ends hp').1, (ThreeRows.Printed.Lq_ends hp').2,
    ThreeRows.Printed.minus_rho_r hb hc hp hp' hq hD⟩

/-- **Lemma 10.3.** `Cond` holds the assumptions of the section and (10.2). -/
theorem lemma_10_3 (R₀ : ℝ) (w g a d e f lam t : Fin 3 → ℝ) (h : ThreeRows.Printed.Cond w g a d e f lam)
    (h1 : ∀ i, |t i| ≤ 1) (hh : HeightGe 0.63 (t 0) (t 1) (t 2)) :
    AntitoneOn (fun s => ThreeRows.zeroScore R₀ w g a d e f (ThreeRows.Printed.path t s))
      {s | 0 ≤ s ∧ ∀ i, ThreeRows.Printed.path t s i ≤ 1 / 2} :=
  ThreeRows.Printed.motion_antitone R₀ w g a d e f lam t h h1 hh

/-! ### Sections 19 and 20 -/

/-- **Lemma 19.1.** -/
theorem lemma_19_1 {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Ch19Printed.Uh l a b ≤ Ch19Printed.U l a b := Ch19Printed.U_ge hl ha hb hab

/-- **Lemma 19.2.** -/
theorem lemma_19_2 {l a b o : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 0.6) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (ho : o = 1 - a - b) :
    o ^ 2 * Ch19Printed.Uh l 0 0 + a ^ 2 * Ch19Printed.Uh l 1 0 + b ^ 2 * Ch19Printed.Uh l 0 1
      + 2 * o * a * Ch19Printed.UOA l + 2 * o * b * Ch19Printed.UOB l
      + a * b * (Ch19Printed.Uh l 1 0 + Ch19Printed.Uh l 0 1) ≤ Ch19Printed.U l a b :=
  Ch19Printed.lemma2 hl hl1 ha hb hab ho

/-- **Lemma 20.1**, (20.2), for arbitrary lifts `u l m i v d = l i * v + m i * d`. `I` runs over the five entries
`O, A, B, OA, OB`; the indices `0, 1, 2` are the corners `1, 2, 3`. The first part says that the function is four
times differentiable on `[0,1]`, so that the fourth derivative in the second part is a true one. -/
theorem lemma_20_1 {w s l m : Fin 3 → ℝ} {A₁ : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i) (hA : 0 ≤ A₁)
    (hu : ∀ i, Ch20Printed.u l m i 0.13 0.13 ∈ Icc (0 : ℝ) 0.26 ∧ Ch20Printed.u l m i 0.26 0 ∈ Icc (0 : ℝ) 0.26)
    (h₁ : w 0 + 0.26 * s 0 ≤ 0.8 * (w 1 + w 2)) (h₂ : w 2 + 0.26 * s 2 ≤ 0.95 * w 0 + w 1 + A₁ / 2)
    (I : Fin 5) :
    (∃ F, Long.Fourth F ∧
      EqOn (Ch20Printed.entry (Ch20Printed.total w s l m A₁) I) F (Icc 0 1)) ∧
    ∀ f ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 4 (Ch20Printed.entry (Ch20Printed.total w s l m A₁) I) (Icc 0 1) f ≤ 0 :=
  Ch20Printed.fourth_nonpos hw hs hA hu h₁ h₂ I

/-! ### Section 21 -/

/-- **Theorem 21.1.** -/
theorem theorem_21_1 {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) :
    (n : ℝ) - U p / 0.26 ≤ 12 ∧ (13 ≤ n → (n : ℝ) - U p / 0.26 < 12) := by
  refine ⟨main_neighborBound n p hp, fun hn => (main_neighborBound n p hp).lt_of_ne fun h => ?_⟩
  have := ((main_neighborBound_eq p hp).1 h).1
  omega

/-! ### Section 23 -/

/-- **Theorem 23.1.** (a) for the cells of type 4, 1, 2 and 3 in this order, (b) formula (23.1). The scores of
types 1 and 2 are per unit of angle. -/
theorem theorem_23_1 :
    (Vol.SignA4 ∧ 0 ≤ Vol.sphRate ∧ (∀ x, 2 ≤ x → x ≤ 2 * √2 → 0 ≤ Vol.arcRate x) ∧
      ∀ x p q, Vol.TriOK x p q → Vol.triCount x p q = 0 → 0 ≤ Vol.pyrScore x p q) ∧
    ∀ (x : ℝ) (T : Vol.Turn x), Vol.Crit x → 0 ≤ T.total :=
  have hF := Vol.volSector spokesA spokesB Vol.longA2 Vol.longA3
  have g := Vol.gapBounds_of_gapLemma Vol.gapLemma
  ⟨⟨hF.signA, g.sph.le, g.arc_nonneg, g.pyr_nonneg⟩, Vol.turnSign g hF⟩

/-- **Lemma 23.1**, for the types 1, 2, 3; `pyrCharge` is `G_X / c_X`. -/
theorem lemma_23_1 : 0 ≤ Vol.sphRate ∧
    (∀ x, 2 ≤ x → x ≤ 2 * √2 → 0 ≤ Vol.arcRate x ∧ (Vol.Crit x → 0.00815 ≤ Vol.arcRate x)) ∧
    ∀ x p q, Vol.TriOK x p q → (Vol.triCount x p q = 0 → 0 ≤ Vol.pyrScore x p q) ∧
      (Vol.Crit x → 0.00815 * Vol.pyrDih x p q ≤ Vol.pyrCharge x p q) :=
  have g := Vol.gapBounds_of_gapLemma Vol.gapLemma
  ⟨g.sph.le, fun x h h' => ⟨g.arc_nonneg x h h', g.arc_crit x⟩,
    fun x p q h => ⟨g.pyr_nonneg x p q h, g.pyr_crit x p q h⟩⟩

/-- **Lemma 23.2** (shortening the spokes), (a), (b), (c). -/
theorem lemma_23_2 : Vol.SpokesA ∧ Vol.SpokesB ∧ Vol.SpokesC := ⟨spokesA, spokesB, spokesC⟩

/-- **Lemma 23.3.** -/
theorem lemma_23_3 :
    (∀ x ∈ Icc 2 (√8),
      ConcaveOn ℝ (Icc (Vol.tc x 2) (Vol.tc x 2.52)) (fun t => Vol.Gc x (Vol.zz x t)) ∧
      ConcaveOn ℝ (Icc (Vol.tc x 2.52) (Vol.tc x (√8))) (fun t => Vol.Gc x (Vol.zz x t)) ∧
      ConcaveOn ℝ (Icc (Vol.tc x 2) (Vol.tc x 2.52)) (fun t => Vol.Gc (Vol.zz x t) x) ∧
      ConcaveOn ℝ (Icc (Vol.tc x 2.52) (Vol.tc x (√8))) (fun t => Vol.Gc (Vol.zz x t) x) ∧
      ∀ z ∈ Icc 2 (√8), Vol.zz x (Vol.tc x z) = z) ∧
    Vol.G₀Concave := Vol.lemma_concave

end
end KeplerHand.Paper
