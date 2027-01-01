module

public import KeplerHand.Insertion.Interior
public import KeplerHand.Ch2Sum.Sphere
public import KeplerHand.Contracts.Ch5
public import KeplerHand.Iso

/-! Chapter 7, Section 1: facts on angles and faces used by the summation in `ExcludeText.lean`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ins
open Ch2 Lab

/-! ### The ring at `T` -/

theorem pos_of_sgn {x b c : ℝ} (h : TriDots x b c) (hh : HeightGe 0.63 x b c)
    (hs : 0.7935 ≤ sgnAng x b c) : 0 < x := by
  obtain ⟨h1, h2⟩ := cos_sgn_sq h hh
  have h3 := (sgnRange x b c h).2
  have h4 : cos (sgnAng x b c) ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt]) (by linarith [pi_lt])
  rw [cos_pi_div_four] at h4
  have h5 : cos (sgnAng x b c) ^ 2 ≤ 1 / 2 := by
    calc _ ≤ (√2 / 2) ^ 2 := by gcongr
      _ = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [h.lo₁, mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + x by linarith [h.lo₁])]

theorem two_sgn {t X Y : ℝ} (h : TriDots t X Y) (hh : HeightGe 0.63 t X Y) (hX : X ≤ 0.63)
    (hY : Y ≤ 0.63) : ang t X Y = sgnAng X Y t + sgnAng Y t X ∧ sgnAng X Y t ≤ 1.174 ∧
      sgnAng Y t X ≤ 1.174 ∧ (0.7935 ≤ sgnAng X Y t → 0 < X) ∧ (0.7935 ≤ sgnAng Y t X → 0 < Y) :=
  ⟨ang_eq_sgn t X Y, sgn_le h.rot (heightGe_rot hh) hX,
    sgn_le h.rot.rot (heightGe_rot (heightGe_rot hh)) hY, pos_of_sgn h.rot (heightGe_rot hh),
    pos_of_sgn h.rot.rot (heightGe_rot (heightGe_rot hh))⟩

/-- three faces around `T`; `x₁ x₂ x₃` are the dots at `T` -/
theorem ring3 {x₁ x₂ x₃ t₁ t₂ t₃ : ℝ} (d₁ : TriDots t₁ x₃ x₂) (d₂ : TriDots t₂ x₃ x₁)
    (d₃ : TriDots t₃ x₂ x₁) (e₁ : HeightGe 0.63 t₁ x₃ x₂) (e₂ : HeightGe 0.63 t₂ x₃ x₁)
    (e₃ : HeightGe 0.63 t₃ x₂ x₁) (h₁ : x₁ ≤ 0.63) (h₂ : x₂ ≤ 0.63) (h₃ : x₃ ≤ 0.63)
    (hs : ang t₃ x₂ x₁ + ang t₂ x₃ x₁ + ang t₁ x₃ x₂ = 2 * π) :
    0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 2 * π - 4 * 1.174 ≤ ang t₁ x₃ x₂ ∧
      2 * π - 4 * 1.174 ≤ ang t₂ x₃ x₁ ∧ 2 * π - 4 * 1.174 ≤ ang t₃ x₂ x₁ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := two_sgn d₁ e₁ h₃ h₂
  obtain ⟨b1, b2, b3, b4, b5⟩ := two_sgn d₂ e₂ h₃ h₁
  obtain ⟨c1, c2, c3, c4, c5⟩ := two_sgn d₃ e₃ h₂ h₁
  have hp := pi_gt
  refine ⟨?_, ?_, ?_, by linarith, by linarith, by linarith⟩
  · by_cases h : 0.7935 ≤ sgnAng x₁ t₂ x₃
    · exact b5 h
    · push Not at h; exact c5 (by linarith)
  · by_cases h : 0.7935 ≤ sgnAng x₂ t₁ x₃
    · exact a5 h
    · push Not at h; exact c4 (by linarith)
  · by_cases h : 0.7935 ≤ sgnAng x₃ x₂ t₁
    · exact a4 h
    · push Not at h; exact b4 (by linarith)

theorem base_lt {t X Y : ℝ} (h : TriDots t X Y) (hX0 : 0 < X) (hY0 : 0 < Y) (hX : X ≤ 0.63)
    (hY : Y ≤ 0.63) (hZ : 2 * π - 4 * 1.174 ≤ ang t X Y) : t < 0.39 := by
  have hc := cosAng t X Y h
  have h1 : cos (ang t X Y) ≤ cos 1.587 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (angRange t X Y h).2.le (by linarith [pi_gt])
  have h2 : cos 1.587 < -0.016 := by num_bound
  have h3 := sin_mul_ge hX0 hX hY0 hY
  rw [hc, div_le_iff₀ (by linarith)] at h1
  have h4 : X * Y ≤ 0.63 * 0.63 := by gcongr
  nlinarith

/-! ### The transfer and the faces -/

noncomputable def pairD (p : Fin 13 → V3) (v : Fin 13) (f : Finset (Fin 13)) : ℝ :=
  (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, insD (dot p a b)) / 2
theorem pairD_eq (p : Fin 13 → V3) {v a b : Fin 13} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) :
    pairD p v {v, a, b} = insD (dot p a b) :=
  half_sum hva hvb hab _ (by rw [dot_symm])

variable {p : Fin 13 → V3}
variable {T : SphereTri 13}

/-- the common facts on a face -/
theorem face_facts (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin 13}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hf : ({i, j, k} : Finset (Fin 13)) ∈ T.faces) :
    TriDots (dot p j k) (dot p k i) (dot p i j) ∧ HeightGe 0.63 (dot p j k) (dot p k i) (dot p i j)
      ∧ dot p j k ≤ 0.63 ∧ dot p k i ≤ 0.63 ∧ dot p i j ≤ 0.63 ∧
      -0.2062 ≤ dot p j k ∧ -0.2062 ≤ dot p k i ∧ -0.2062 ≤ dot p i j := by
  have hh := hT.height i j k hij hjk hik hf
  have ab : ∀ a b, |dot p a b| ≤ 1 := fun a b => by
    have := abs_real_inner_le_norm (dir p a) (dir p b)
    rwa [norm_dir hp, norm_dir hp, one_mul] at this
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ := height63 _ _ _ (ab _ _) (ab _ _) (ab _ _) hh
  have s := lift3 hp hij hjk hik
  have a0 := lift_nonneg hp i
  have b0 := lift_nonneg hp j
  have c0 := lift_nonneg hp k
  have hct : ∀ a b, a ≠ b → 0 ≤ lift p a → 0 ≤ lift p b → lift p a + lift p b ≤ 0.26 →
      dot p a b ≤ 0.63 := fun a b hab ha hb hs => by
    have h1 := dot_le_ct hp hab
    have h2 := contact_le ha hb
    unfold ct at h1; linarith
  exact ⟨h1, hh, hct _ _ hjk b0 c0 (by linarith), hct _ _ hik.symm c0 a0 (by linarith),
    hct _ _ hij a0 b0 (by linarith), h4, h5, h6⟩

theorem insFace_of (hp : IsLocal p) (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin 13}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hf : ({i, j, k} : Finset (Fin 13)) ∈ T.faces)
    (ht : dot p j k < 0.39) :
    InsFace (lift p i) (lift p j) (lift p k) (dot p j k) (dot p k i) (dot p i j) := by
  obtain ⟨-, hh, h1, h2, h3, h4, h5, h6⟩ := face_facts hp hT hU hij hjk hik hf
  have s := lift3 hp hij hjk hik
  exact ⟨lift_nonneg hp i, lift_nonneg hp j, lift_nonneg hp k, by linarith,
    dot_le_ct hp hjk, by rw [dot_symm]; exact dot_le_ct hp hik, dot_le_ct hp hij, hh,
    by linarith, by linarith, by linarith, ht, h2, h3⟩

/-- `C` is positive on a base -/
theorem insC_pos {b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h0 : -1 < t) (ht : t < 0.39) :
    0 ≤ insC b c t := by
  have : cr (1 + t) ≤ 2 / 1.79 := cr_le (by linarith) (by norm_num) (by norm_num; linarith)
  have e : insC b c t = 2 + 0.46 * (b + c) - 1.79 * cr (1 + t) := rfl
  rw [e]
  have : 1.79 * cr (1 + t) ≤ 2 := by
    calc 1.79 * cr (1 + t) ≤ 1.79 * (2 / 1.79) := by gcongr
      _ = 2 := by norm_num
  linarith

end KeplerHand.Ins
