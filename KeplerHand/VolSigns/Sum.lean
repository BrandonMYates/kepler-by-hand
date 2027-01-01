module

public import KeplerHand.Contracts.VolCells

/-! Chapter 23, "The two local signs": summation over the cells of one generic set. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real MeasureTheory

noncomputable section
open scoped Classical

/-! ### Symmetry of the cells and of sums over them -/

theorem IsCell4.swap12 {A B C D : V3} (h : IsCell4 A B C D) : IsCell4 B A C D := by
  obtain ⟨hi, ⟨h1, h2, h3, h4, h5, h6⟩, o, c, hc, a1, a2, a3, a4⟩ := h
  refine ⟨?_, ⟨by rwa [dist_comm], h4, h5, h2, h3, h6⟩, o, c, hc, a2, a1, a3, a4⟩
  convert hi.comp_embedding (Equiv.swap (0 : Fin 4) 1).toEmbedding using 1
  funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
theorem IsCell4.swap23 {A B C D : V3} (h : IsCell4 A B C D) : IsCell4 A C B D := by
  obtain ⟨hi, ⟨h1, h2, h3, h4, h5, h6⟩, o, c, hc, a1, a2, a3, a4⟩ := h
  refine ⟨?_, ⟨h2, h1, h3, by rwa [dist_comm], h6, h5⟩, o, c, hc, a1, a3, a2, a4⟩
  convert hi.comp_embedding (Equiv.swap (1 : Fin 4) 2).toEmbedding using 1
  funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
theorem IsCell4.swap34 {A B C D : V3} (h : IsCell4 A B C D) : IsCell4 A B D C := by
  obtain ⟨hi, ⟨h1, h2, h3, h4, h5, h6⟩, o, c, hc, a1, a2, a3, a4⟩ := h
  refine ⟨?_, ⟨h1, h3, h2, h5, h4, by rwa [dist_comm]⟩, o, c, hc, a1, a2, a4, a3⟩
  convert hi.comp_embedding (Equiv.swap (2 : Fin 4) 3).toEmbedding using 1
  funext i; fin_cases i <;> simp [Equiv.swap_apply_def]

theorem cell_iff12 (A B C D : V3) : IsCell4 A B C D ↔ IsCell4 B A C D := ⟨.swap12, .swap12⟩
theorem cell_iff23 (A B C D : V3) : IsCell4 A B C D ↔ IsCell4 A C B D := ⟨.swap23, .swap23⟩
theorem cell_iff34 (A B C D : V3) : IsCell4 A B C D ↔ IsCell4 A B D C := ⟨.swap34, .swap34⟩

variable (S : Finset V3) (F G : V3 → V3 → V3 → V3 → ℝ)

theorem tetSum_swap12 : tetSum S (fun A B C D => F B A C D) = tetSum S F := by
  unfold tetSum
  rw [Finset.sum_comm]
  simp only [cell_iff12]
theorem tetSum_swap23 : tetSum S (fun A B C D => F A C B D) = tetSum S F := by
  unfold tetSum
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ =>
    Finset.sum_congr rfl fun D _ => ?_
  rw [cell_iff23]
theorem tetSum_swap34 : tetSum S (fun A B C D => F A B D C) = tetSum S F := by
  unfold tetSum
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [cell_iff34]

theorem tetSum_add : tetSum S (fun A B C D => F A B C D + G A B C D) = tetSum S F + tetSum S G := by
  simp only [tetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> simp
theorem tetSum_mul (c : ℝ) : tetSum S (fun A B C D => c * F A B C D) = c * tetSum S F := by
  simp only [tetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> simp
variable {F G}
theorem tetSum_congr (h : ∀ A B C D, IsCell4 A B C D → F A B C D = G A B C D) :
    tetSum S F = tetSum S G := by
  unfold tetSum
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  split_ifs with hc
  · exact h _ _ _ _ hc
  · rfl
theorem tetSum_nonneg (h : ∀ A B C D, IsCell4 A B C D → 0 ≤ F A B C D) : 0 ≤ tetSum S F := by
  unfold tetSum
  refine Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
    Finset.sum_nonneg fun C _ => Finset.sum_nonneg fun D _ => ?_
  split_ifs with hc
  · exact h _ _ _ _ hc
  · exact le_rfl
variable (F G)

/-- Sum over the six bonds of a cell. -/
theorem tetSum_six : tetSum S (fun A B C D => F A B C D + F B A D C + F A C B D + F C A B D
    + F A B D C + F C B D A) = 6 * tetSum S F := by
  rw [tetSum_add, tetSum_add, tetSum_add, tetSum_add, tetSum_add]
  have hz : tetSum S (fun A B C D => F B A D C) = tetSum S F :=
    (tetSum_swap12 S (fun A B C D => F A B D C)).trans (tetSum_swap34 S F)
  have hp := tetSum_swap23 S F
  have hq : tetSum S (fun A B C D => F C A B D) = tetSum S F :=
    (tetSum_swap23 S (fun A B C D => F B A C D)).trans (tetSum_swap12 S F)
  have ha := tetSum_swap34 S F
  have hb : tetSum S (fun A B C D => F C B D A) = tetSum S F := by
    have h1 := tetSum_swap12 S (fun A B C D => F C A D B)
    have h2 := tetSum_swap23 S (fun A B C D => F B A D C)
    exact h1.trans (h2.trans hz)
  rw [hz, hp, hq, ha, hb]; ring

theorem tetSum_reorder : tetSum S F =
    ∑ v ∈ S, ∑ w ∈ S, ∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then F v B w D else 0 := by
  unfold tetSum
  exact Finset.sum_congr rfl fun A _ => Finset.sum_comm

/-! ### Sums over type 3 cells -/

def triSum (f : V3 → V3 → V3 → ℕ) (H : V3 → V3 → V3 → ℝ) : ℝ :=
  ∑ A ∈ S, ∑ B ∈ S, ∑ C ∈ S, f A B C * H A B C

variable {S}
variable (C : Cells S) (H H' : V3 → V3 → V3 → ℝ)

theorem triSum_swap12 : triSum S C.free (fun A B D => H B A D) = triSum S C.free H := by
  unfold triSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun D _ => ?_
  rw [C.free_swap₁]
theorem triSum_swap23 : triSum S C.free (fun A B D => H A D B) = triSum S C.free H := by
  unfold triSum
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
  rw [C.free_swap₂]
theorem triSum_add (f : V3 → V3 → V3 → ℕ) :
    triSum S f (fun A B D => H A B D + H' A B D) = triSum S f H + triSum S f H' := by
  simp only [triSum, ← Finset.sum_add_distrib, mul_add]
theorem triSum_mul (f : V3 → V3 → V3 → ℕ) (c : ℝ) :
    triSum S f (fun A B D => c * H A B D) = c * triSum S f H := by
  simp only [triSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun D _ => ?_
  ring
variable {H H'}
theorem triSum_congr (h : ∀ A B D, TriCell A B D → H A B D = H' A B D) :
    triSum S C.free H = triSum S C.free H' := by
  unfold triSum
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun D _ => ?_
  by_cases h0 : C.free A B D = 0
  · simp [h0]
  · rw [h _ _ _ (C.free_tri _ _ _ h0).2.2.2]
theorem triSum_nonneg (h : ∀ A B D, TriCell A B D → 0 ≤ H A B D) :
    0 ≤ triSum S C.free H := by
  unfold triSum
  refine Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
    Finset.sum_nonneg fun D _ => ?_
  by_cases h0 : C.free A B D = 0
  · simp [h0]
  · exact mul_nonneg (Nat.cast_nonneg _) (h _ _ _ (C.free_tri _ _ _ h0).2.2.2)
variable (H H')
/-- Sum over the three sides of the base. -/
theorem triSum_three : triSum S C.free (fun A B D => H A B D + H A D B + H D A B) =
    3 * triSum S C.free H := by
  rw [triSum_add, triSum_add]
  have hp := triSum_swap23 C H
  have hq : triSum S C.free (fun A B D => H D A B) = triSum S C.free H :=
    (triSum_swap23 C (fun A B D => H B A D)).trans (triSum_swap12 C H)
  rw [hp, hq]; ring
/-- Sum over the three corners of the base. -/
theorem triSum_corners : triSum S C.free (fun A B D => H A B D + H B D A + H D B A) =
    3 * triSum S C.free H := by
  rw [triSum_add, triSum_add]
  have h1 : triSum S C.free (fun A B D => H B D A) = triSum S C.free H :=
    (triSum_swap12 C (fun A B D => H A D B)).trans (triSum_swap23 C H)
  have h2 : triSum S C.free (fun A B D => H D B A) = triSum S C.free H :=
    (triSum_swap12 C (fun A B D => H D A B)).trans
      ((triSum_swap23 C (fun A B D => H B A D)).trans (triSum_swap12 C H))
  rw [h1, h2]; ring
theorem triSum_reorder : triSum S C.free H =
    ∑ v ∈ S, ∑ w ∈ S, ∑ B ∈ S, C.free v B w * H v B w := by
  unfold triSum
  exact Finset.sum_congr rfl fun A _ => Finset.sum_comm

/-! ### Symmetries of the scalar functions -/

theorem dih_symm (x p q a b z : ℝ) : dih x p q a b z = dih x a b p q z := by
  unfold dih perp; rw [mul_comm (rad2 x p q)]
  congr 2; ring
theorem tetW_symm (x p q a b z : ℝ) : tetW x p q a b z = tetW x a b p q z := by
  unfold tetW perp; rw [mul_comm (rad2 x p q)]
  congr 3; ring
/-- Exchanging the ends of the bond. -/
theorem dih_ends {x : ℝ} (hx : x ≠ 0) (p q a b z : ℝ) : dih x p q a b z = dih x q p b a z := by
  have h1 : ∀ p q, rad2 x p q = rad2 x q p := fun p q => by
    unfold rad2 axial; field_simp; ring
  have h2 : perp x p q a b z = perp x q p b a z := by
    unfold perp axial; field_simp; ring
  unfold dih; rw [h1 p, h1 a, h2]
theorem at4_symm {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x p q a b z, x ≠ 0 → z ≠ 0 → f x p q a b z = f x a b p q z) {v w B D : V3}
    (h1 : v ≠ w) (h2 : B ≠ D) : at4 f v B w D = at4 f v D w B := by
  unfold at4
  rw [h _ _ _ _ _ _ (dist_ne_zero.2 h1) (dist_ne_zero.2 h2), dist_comm D w, dist_comm w B, dist_comm B D]

/-! ### One bond -/

/-- `k₂ L`, the coefficient of the angle at a bond. -/
def K (x : ℝ) : ℝ := k₁ - cc x
theorem K_eq (x : ℝ) : K x = k₂ * Lfun (x / 2) := by
  unfold K cc mm Lfun
  have : max ((1.26 - x / 2) / 0.26) 0 = max (2.52 - x) 0 / 0.52 := by
    rw [← max_div_div_right (by norm_num)]
    congr 1 <;> ring
  rw [this]; ring

/-- Sum of a cell quantity over everything around a bond. -/
theorem turn_eval {v w : V3} (T : Turn (dist v w)) (u : Fin T.n → V3)
    (hd : ∀ i, T.a i = dist v (u i) ∧ T.b i = dist w (u i) ∧
        T.z i = dist (u i) (u (finRotate T.n i)))
    (h0 : T.n = 0 → C.arc v w = 2 * π)
    (h1 : T.n ≠ 0 → C.arc v w = ∑ i, if T.full i then 0 else T.arc i)
    (h4 : ∀ F : V3 → V3 → ℝ, (∀ B D, F B D = F D B) →
        (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then F B D else 0) =
          2 * ∑ i, if T.full i then F (u i) (u (finRotate T.n i)) else 0)
    (h3 : ∀ F : V3 → ℝ, (∑ B ∈ S, C.free v B w * F B) =
          ∑ i, if T.full i then 0 else F (u i) + F (u (finRotate T.n i)))
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hf : ∀ x p q a b z, x ≠ 0 → z ≠ 0 → f x p q a b z = f x a b p q z)
    (hvw : v ≠ w) (g : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :
    (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 f v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 g v B w) + r * C.arc v w =
    if T.n = 0 then r * (2 * π) else ∑ i, if T.full i then
      f (dist v w) (T.a i) (T.b i) (T.a (finRotate T.n i)) (T.b (finRotate T.n i)) (T.z i)
      else g (dist v w) (T.a i) (T.b i) + r * T.arc i
        + g (dist v w) (T.a (finRotate T.n i)) (T.b (finRotate T.n i)) := by
  have e4 : (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 f v B w D else 0) =
      ∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then (if B = D then 0 else at4 f v B w D) else 0 := by
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
    split_ifs with hc he
    · have := hc.sep.2.2.2.2.1
      rw [he, dist_self] at this; norm_num at this
    · rfl
    · rfl
  rw [e4, h4 (fun B D => if B = D then 0 else at4 f v B w D) (fun B D => by
    by_cases h : B = D
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; exact at4_symm hf hvw h), h3]
  split_ifs with hn
  · rw [h0 hn]
    have : IsEmpty (Fin T.n) := by rw [hn]; infer_instance
    simp
  · rw [h1 hn, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi he
    · obtain ⟨A', B', C', D', hc, -, -, -, -, -, hz⟩ := (T.tet i hi).1
      have := hc.sep.2.2.2.2.1
      rw [hz, (hd i).2.2, ← he, dist_self] at this; norm_num at this
    · simp only [hd, at4, dist_comm w]; ring
    · simp only [hd, at3, dist_comm w]; ring

theorem bond_angle {v w : V3} (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) (hd : dist v w < 2 * √2) :
    (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 dih v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 pyrDih v B w) + C.arc v w = 2 * π := by
  obtain ⟨T, u, -, -, hu, h0, h1, h4, h3⟩ := C.turn v hv w hw hvw hd
  have := turn_eval C T u hu h0 h1 h4 h3 dih (fun _ _ _ _ _ _ _ _ => dih_symm ..) hvw pyrDih 1
  rw [one_mul] at this
  rw [this]
  split_ifs with hn
  · ring
  · rw [← T.sum hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact (T.tet i hi).2.symm
    · rw [T.gap i (by simpa using hi)]; ring

/-! ### Invariance of the scores -/

theorem tetW_eq {x : ℝ} (hx : 0 < x) (p q a b z : ℝ) : tetW x p q a b z =
    √(x ^ 2 * (rad2 x p q * rad2 x a b - perp x p q a b z ^ 2)) := by
  unfold tetW; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
theorem tetW_swap23 {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (q a b z : ℝ) :
    tetW p x q a z b = tetW x p q a b z := by
  rw [tetW_eq hx, tetW_eq hp]; congr 1
  unfold rad2 perp axial; field_simp; ring
theorem tetW_swap34 {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (p q b z : ℝ) :
    tetW a p z x b q = tetW x p q a b z := by
  rw [tetW_eq hx, tetW_eq ha]; congr 1
  unfold rad2 perp axial; field_simp; ring
theorem tetW_swap12 {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (p a b z : ℝ) :
    tetW q p x z b a = tetW x p q a b z := by
  rw [tetW_eq hx, tetW_eq hq]; congr 1
  unfold rad2 perp axial; field_simp; ring

theorem tetG_symm {x p q a b z : ℝ} (hz : z ≠ 0) : tetG x p q a b z = tetG x a b p q z := by
  unfold tetG
  rw [tetW_symm, dih_symm x p q, dih_ends hz p a q b x, dih_symm p x q, dih_symm q x p,
    dih_symm a p z, dih_symm b q z]
  ring
theorem tetG_swap23 {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    tetG p x q a z b = tetG x p q a b z := by
  unfold tetG
  rw [tetW_swap23 hx hp, dih_symm b x a q z p, dih_ends hq.ne' p x z b a, dih_symm a x b p z q,
    dih_symm z q b p a x]
  ring
theorem tetG_swap34 {x p q a b z : ℝ} (hx : 0 < x) (ha : 0 < a) (hq : 0 < q) (hb : 0 < b)
    (hz : 0 < z) : tetG a p z x b q = tetG x p q a b z := by
  unfold tetG
  rw [tetW_swap34 hx ha, dih_ends hq.ne' p x z b a, dih_symm p a z x q b, dih_ends hz.ne' a p b q x,
    dih_ends hb.ne' z q a x p]
  ring
theorem tetG_swap12 {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    tetG q p x z b a = tetG x p q a b z := by
  unfold tetG
  rw [tetW_swap12 hx hq, dih_ends hq.ne' p x z b a, dih_ends hp.ne' q x z a b, dih_ends hx.ne' q p b a z,
    dih_symm b x a q z p]
  ring

theorem IsCell4.pos {A B C D : V3} (h : IsCell4 A B C D) : 0 < dist A C ∧ 0 < dist A B ∧
    0 < dist B C ∧ 0 < dist A D ∧ 0 < dist C D ∧ 0 < dist B D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.sep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem G12 {A B C D : V3} (h : IsCell4 A B C D) : at4 tetG B A C D = at4 tetG A B C D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.pos
  unfold at4; rw [dist_comm B A]; exact tetG_swap12 h1 h2 h3
theorem G23 {A B C D : V3} (h : IsCell4 A B C D) : at4 tetG A C B D = at4 tetG A B C D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.pos
  unfold at4; rw [dist_comm C B]; exact tetG_swap23 h1 h2 h3
theorem G34 {A B C D : V3} (h : IsCell4 A B C D) : at4 tetG A B D C = at4 tetG A B C D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.pos
  unfold at4; rw [dist_comm D C]; exact tetG_swap34 h1 h4 h3 h5 h6

/-- An indicator of critical bonds. -/
def cr (x : ℝ) : ℝ := if Crit x then 1 else 0
theorem cr_nonneg (x : ℝ) : 0 ≤ cr x := by unfold cr; split_ifs <;> norm_num
theorem critCount_eq (x p q a b z : ℝ) :
    (critCount x p q a b z : ℝ) = cr x + cr p + cr q + cr a + cr b + cr z := by
  have h : ∀ (l : List ℝ), ((l.filter (Crit ·)).length : ℝ) = (l.map cr).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : Crit i
      · simp [hi, cr, ← ih, add_comm]
      · simp [hi, cr, ← ih]
  unfold critCount; rw [h]; simp; ring
theorem triCount_eq (x p q : ℝ) : (triCount x p q : ℝ) = cr x + cr p + cr q := by
  have h : ∀ (l : List ℝ), ((l.filter (Crit ·)).length : ℝ) = (l.map cr).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases hi : Crit i
      · simp [hi, cr, ← ih, add_comm]
      · simp [hi, cr, ← ih]
  unfold triCount; rw [h]; simp; ring

/-- the number of critical bonds, as a real -/
def cN (x p q a b z : ℝ) : ℝ := cr x + cr p + cr q + cr a + cr b + cr z

theorem betaCorr_anti (x p q a b z : ℝ) : betaCorr z p a q b x = - betaCorr x p q a b z := by
  unfold betaCorr
  by_cases h : Crit x ∧ Crit z ∧ Short p ∧ Short q ∧ Short a ∧ Short b
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp [h1, h2, h3, h4, h5, h6]
  · rw [ite_eq_right h, ite_eq_right (by tauto)]; simp
theorem charge_symm (x p q a b z : ℝ) (_ : x ≠ 0) (hz : z ≠ 0) :
    charge x p q a b z = charge x a b p q z := by
  unfold charge
  have h : betaCorr x p q a b z = betaCorr x a b p q z := by
    unfold betaCorr
    exact if_congr (by tauto) rfl rfl
  have h' : cr x + cr p + cr q + cr a + cr b + cr z = cr x + cr a + cr b + cr p + cr q + cr z := by
    ring
  rw [tetG_symm hz, critCount_eq, critCount_eq, h, h']

theorem pyrDih_ends {x : ℝ} (hx : x ≠ 0) (p q : ℝ) : pyrDih x p q = pyrDih x q p := dih_ends hx ..
theorem pyrSolid_symm (x p q : ℝ) : pyrSolid x p q = pyrSolid p x q := by
  unfold pyrSolid solidA; rw [dih_symm √2 p √2 x √2 q]; ring
theorem pyrScore_swap23 {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    pyrScore p x q = pyrScore x p q := by
  unfold pyrScore pyrVol
  rw [tetW_swap23 hx hp, pyrSolid_symm p x q, pyrDih_ends hq.ne' p x]; ring
theorem pyrScore_swap12 {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    pyrScore q p x = pyrScore x p q := by
  unfold pyrScore pyrVol
  rw [tetW_swap12 hx hq, pyrSolid_symm q p x, pyrSolid_symm p x q, pyrSolid_symm q x p,
    pyrDih_ends hq.ne' p x, pyrDih_ends hp.ne' q x, pyrDih_ends hx.ne' q p]; ring
theorem TriCell.pos {A B D : V3} (h : TriCell A B D) :
    0 < dist A D ∧ 0 < dist A B ∧ 0 < dist B D := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem P23 {A B D : V3} (h : TriCell A B D) : at3 pyrScore A D B = at3 pyrScore A B D := by
  obtain ⟨h1, h2, h3⟩ := h.pos
  unfold at3; rw [dist_comm D B]; exact pyrScore_swap23 h1 h2 h3
theorem P12 {A B D : V3} (h : 0 < dist A D ∧ 0 < dist A B ∧ 0 < dist B D) :
    at3 pyrScore B A D = at3 pyrScore A B D := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold at3; rw [dist_comm B A]; exact pyrScore_swap12 h1 h2 h3

/-! ### The identity: the scores add up to the two sides of (V) -/

theorem tet_total : tetSum S (at4 tetG) = tetSum S (at4 fun x p q a b z => tetW x p q a b z / 6)
    + 6 * tetSum S (fun A B D E => K (dist A D) * at4 dih A B D E)
    - 2 * k₁ * tetSum S (at4 solidA) := by
  have e1 := tetSum_six S (fun A B D E => K (dist A D) * at4 dih A B D E)
  have e2 := tetSum_six S (at4 dih)
  have e3 : tetSum S (at4 solidA) = 3 * tetSum S (at4 dih) - π * tetSum S (fun _ _ _ _ => 1) := by
    have hp := tetSum_swap23 S (at4 dih)
    have ha := tetSum_swap34 S (at4 dih)
    rw [show 3 * tetSum S (at4 dih) - π * tetSum S (fun _ _ _ _ => 1) = tetSum S (at4 dih)
      + tetSum S (fun A B C D => at4 dih A C B D) + tetSum S (fun A B C D => at4 dih A B D C)
      + -π * tetSum S (fun _ _ _ _ => 1) by rw [hp, ha]; ring]
    rw [← tetSum_mul, ← tetSum_add, ← tetSum_add, ← tetSum_add]
    refine tetSum_congr S fun A B D E _ => ?_
    simp only [at4, solidA, dist_comm D B, dist_comm E D]; ring
  rw [e3, ← e1]
  have : tetSum S (at4 tetG) = tetSum S (at4 fun x p q a b z => tetW x p q a b z / 6)
      + 2 * π * k₁ * tetSum S (fun _ _ _ _ => 1)
      + tetSum S (fun A B C D => K (dist A C) * at4 dih A B C D + K (dist B D) * at4 dih B A D C
        + K (dist A B) * at4 dih A C B D + K (dist C B) * at4 dih C A B D
        + K (dist A D) * at4 dih A B D C + K (dist C D) * at4 dih C B D A)
      + -k₁ * tetSum S (fun A B C D => at4 dih A B C D + at4 dih B A D C + at4 dih A C B D
        + at4 dih C A B D + at4 dih A B D C + at4 dih C B D A) := by
    rw [← tetSum_mul, ← tetSum_mul, ← tetSum_add, ← tetSum_add, ← tetSum_add]
    refine tetSum_congr S fun A B D E _ => ?_
    simp only [at4, tetG, K, dist_comm D B, dist_comm E D, dist_comm B A, dist_comm D A,
      dist_comm E A, dist_comm E B]
    ring
  rw [this, e2]; ring

theorem tri_total : triSum S C.free (at3 pyrScore) = triSum S C.free (at3 pyrVol)
    + 3 * triSum S C.free (fun A B D => K (dist A D) * at3 pyrDih A B D)
    - 3 * k₁ / 2 * triSum S C.free (at3 pyrSolid) := by
  have e1 := triSum_three C (fun A B D => K (dist A D) * at3 pyrDih A B D)
  have e2 := triSum_corners C (at3 pyrSolid)
  have : triSum S C.free (at3 pyrScore) = triSum S C.free (at3 pyrVol)
      + triSum S C.free (fun A B D => K (dist A D) * at3 pyrDih A B D
        + K (dist A B) * at3 pyrDih A D B + K (dist D B) * at3 pyrDih D A B)
      + -(k₁ / 2) * triSum S C.free (fun A B D => at3 pyrSolid A B D + at3 pyrSolid B D A
        + at3 pyrSolid D B A) := by
    rw [← triSum_mul, ← triSum_add, ← triSum_add]
    refine triSum_congr C fun A B D _ => ?_
    simp only [at3, pyrScore, K, dist_comm D B, dist_comm B A, dist_comm D A]
    ring
  rw [this, e1, e2]; ring

/-- The sum of all scores. -/
def total : ℝ := tetSum S (at4 tetG) / 24 + triSum S C.free (at3 pyrScore) / 6
  + (∑ v ∈ S, ∑ w ∈ S, arcRate (dist v w) * C.arc v w) / 2 + ∑ v ∈ S, sphRate * C.sph v

theorem arc_self (v : V3) : C.arc v v = 0 := by
  by_contra h; exact (C.arc_bond v v h).2.2.1 rfl
theorem free_self (v B : V3) : C.free v B v = 0 := by
  by_contra h
  have := (C.free_tri v B v h).2.2.2.pos.1
  simp at this
theorem cell_self (v B D : V3) : ¬ IsCell4 v B v D := fun h => by
  have := h.pos.1; simp at this

theorem K_zero {x : ℝ} (hx : 2 * √2 ≤ x) : K x = 0 := by
  have : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold K cc
  rw [max_eq_right (by linarith)]; ring

theorem sum_K : ∑ v ∈ S, ∑ w ∈ S, K (dist v w) *
      ((∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 dih v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 pyrDih v B w) + C.arc v w) =
    2 * π * ∑ v ∈ S, ∑ w ∈ S.erase v, K (dist v w) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hv]
  have : (∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B v D then at4 dih v B v D else 0) = 0 :=
    Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun D _ => ite_eq_right (cell_self v B D)
  rw [this]
  simp only [free_self, arc_self, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_div, add_zero,
    mul_zero, zero_add]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
  by_cases hd : dist v w < 2 * √2
  · rw [bond_angle C hv hw hne.symm hd]; ring
  · rw [K_zero (not_lt.1 hd)]; ring

theorem total_eq : total C = (volume (⋃ v ∈ S, Metric.ball v √2)).toReal
    - 2 * π * k₁ * S.card + π * ∑ v ∈ S, ∑ w ∈ S.erase v, K (dist v w) := by
  have h1 := sum_K C
  have h2 : ∑ v ∈ S, (4 * π) = 4 * π * S.card := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← Finset.sum_congr rfl fun v hv => C.solid v hv] at h2
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h2
  have e4 : (∑ v ∈ S, ∑ B ∈ S, ∑ D ∈ S, ∑ E ∈ S, if IsCell4 v B D E then at4 solidA v B D E else 0)
    = tetSum S (at4 solidA) := rfl
  have e3 : (∑ v ∈ S, ∑ B ∈ S, ∑ D ∈ S, (C.free v B D : ℝ) * at3 pyrSolid v B D)
    = triSum S C.free (at3 pyrSolid) := rfl
  rw [e4, e3] at h2
  have h3 : ∑ v ∈ S, ∑ w ∈ S, K (dist v w) *
      ((∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 dih v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 pyrDih v B w) + C.arc v w) =
      tetSum S (fun A B D E => K (dist A D) * at4 dih A B D E) / 2
      + triSum S C.free (fun A B D => K (dist A D) * at3 pyrDih A B D)
      + ∑ v ∈ S, ∑ w ∈ S, K (dist v w) * C.arc v w := by
    rw [tetSum_reorder, triSum_reorder, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_add, mul_add]
    congr 2
    · rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      split_ifs <;> simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      ring
  have h4 : ∑ v ∈ S, ∑ w ∈ S, arcRate (dist v w) * C.arc v w =
      (∑ v ∈ S, ∑ w ∈ S, dist v w / 2 * (2 - (dist v w / 2) ^ 2) / 3 * C.arc v w)
      - k₁ * (∑ v ∈ S, ∑ w ∈ S, (1 - dist v w / 2 / √2) * C.arc v w)
      + ∑ v ∈ S, ∑ w ∈ S, K (dist v w) * C.arc v w := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    unfold arcRate K; ring
  have h5 : ∑ v ∈ S, sphRate * C.sph v =
      (∑ v ∈ S, 2 * √2 / 3 * C.sph v) - k₁ / 2 * ∑ v ∈ S, C.sph v := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold sphRate; ring
  have h6 : (∑ A ∈ S, ∑ B ∈ S, ∑ D ∈ S, (C.free A B D : ℝ) * at3 pyrVol A B D)
    = triSum S C.free (at3 pyrVol) := rfl
  rw [C.vol, h6, total, tet_total, tri_total, h4, h5]
  linear_combination (1 / 2) * (h3.symm.trans h1) - k₁ / 2 * h2

/-! ### The signs -/

theorem cr_pos_of_crit {x : ℝ} (h : Crit x) : cr x = 1 := ite_eq_left h

theorem tet_crit (hA : SignA4) :
    6 * tetSum S (fun A B D E => cr (dist A D) * at4 charge A B D E) ≤ tetSum S (at4 tetG) := by
  have hb : tetSum S (at4 betaCorr) = 0 := by
    have h : tetSum S (fun A B C D => at4 betaCorr B A D C) = tetSum S (at4 betaCorr) :=
      (tetSum_swap12 S (fun A B C D => at4 betaCorr A B D C)).trans (tetSum_swap34 S (at4 betaCorr))
    have h' : tetSum S (fun A B C D => at4 betaCorr B A D C) = -1 * tetSum S (at4 betaCorr) := by
      rw [← tetSum_mul]
      refine tetSum_congr S fun A B D E _ => ?_
      simp only [at4, dist_comm B A, dist_comm E D]
      rw [betaCorr_anti]; ring
    linarith
  have hsplit : tetSum S (fun A B D E => cr (dist A D) * at4 charge A B D E) =
      tetSum S (fun A B D E => cr (dist A D) * (at4 tetG A B D E / at4 cN A B D E)) := by
    rw [← add_zero (tetSum S fun A B D E => cr (dist A D) * (at4 tetG A B D E / at4 cN A B D E)),
      ← hb, ← tetSum_add]
    refine tetSum_congr S fun A B D E _ => ?_
    simp only [at4, charge, critCount_eq, cN]
    rw [mul_add]; congr 1
    unfold cr betaCorr
    split_ifs with h1 h2 h2
    · simp
    · simp
    · exact absurd h2.1 h1
    · simp
  rw [hsplit, ← tetSum_six, ← sub_nonneg, sub_eq_add_neg, ← neg_one_mul, ← tetSum_mul, ← tetSum_add]
  refine tetSum_nonneg S fun A B D E h => ?_
  have g1 : at4 tetG B A E D = at4 tetG A B D E := (G12 h.swap34).trans (G34 h)
  have g2 := G23 h
  have g3 : at4 tetG D A B E = at4 tetG A B D E := (G12 h.swap23).trans (G23 h)
  have g4 := G34 h
  have g5 : at4 tetG D B E A = at4 tetG A B D E := by
    have k1 := G34 (A := D) (B := B) (C := A) (D := E) h.swap23.swap12.swap23
    have k2 := G23 (A := D) (B := A) (C := B) (D := E) h.swap23.swap12
    rw [k1, k2, g3]
  have c1 : at4 cN B A E D = at4 cN A B D E := by
    simp only [at4, cN, dist_comm B A, dist_comm E D]; ring
  have c2 : at4 cN A D B E = at4 cN A B D E := by simp only [at4, cN, dist_comm D B]; ring
  have c3 : at4 cN D A B E = at4 cN A B D E := by
    simp only [at4, cN, dist_comm D B, dist_comm D A]; ring
  have c4 : at4 cN A B E D = at4 cN A B D E := by simp only [at4, cN, dist_comm E D]; ring
  have c5 : at4 cN D B E A = at4 cN A B D E := by
    simp only [at4, cN, dist_comm D B, dist_comm D A, dist_comm E A, dist_comm B A]; ring
  rw [g1, g2, g3, g4, g5, c1, c2, c3, c4, c5]
  have key : cr (dist A D) + cr (dist B E) + cr (dist A B) + cr (dist D B) + cr (dist A E)
      + cr (dist D E) = at4 cN A B D E := by simp only [at4, cN, dist_comm D B]; ring
  have : ∀ g c : ℝ, at4 tetG A B D E = g → at4 cN A B D E = c → 0 ≤ g + -1 * (cr (dist A D) * (g / c)
      + cr (dist B E) * (g / c) + cr (dist A B) * (g / c) + cr (dist D B) * (g / c)
      + cr (dist A E) * (g / c) + cr (dist D E) * (g / c)) := by
    intro g c hg hc
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, key, hc]
    by_cases h0 : c = 0
    · rw [h0]; simp only [zero_mul, mul_zero, add_zero]
      rw [← hg]
      refine hA _ _ _ _ _ _ ⟨A, B, D, E, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
      rw [← hc] at h0
      simp only [at4, cN] at h0
      have n1 := cr_nonneg (dist A D); have n2 := cr_nonneg (dist A B)
      have n3 := cr_nonneg (dist B D); have n4 := cr_nonneg (dist A E)
      have n5 := cr_nonneg (dist D E); have n6 := cr_nonneg (dist B E)
      intro i hi hcr
      have := cr_pos_of_crit hcr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    · rw [mul_div_cancel₀ _ h0]; simp
  exact this _ _ rfl rfl

theorem tri_crit (hG : GapBounds) :
    3 * triSum S C.free (fun A B D => cr (dist A D) * at3 pyrCharge A B D) ≤
      triSum S C.free (at3 pyrScore) := by
  rw [← triSum_three, ← sub_nonneg, sub_eq_add_neg, ← neg_one_mul, ← triSum_mul, ← triSum_add]
  refine triSum_nonneg C fun A B D h => ?_
  have h' := h.pos
  have g1 := P23 h
  have g2 : at3 pyrScore D A B = at3 pyrScore A B D := by
    rw [← g1]
    exact P12 (by rw [dist_comm D B]; exact ⟨h'.2.1, h'.1, h'.2.2⟩)
  have key : cr (dist A D) + cr (dist A B) + cr (dist D B) =
      (triCount (dist A D) (dist A B) (dist B D) : ℝ) := by
    rw [triCount_eq, dist_comm D B]
  have c1 : (triCount (dist A B) (dist A D) (dist D B) : ℝ) =
      triCount (dist A D) (dist A B) (dist B D) := by
    rw [triCount_eq, triCount_eq, dist_comm D B]; ring
  have c2 : (triCount (dist D B) (dist D A) (dist A B) : ℝ) =
      triCount (dist A D) (dist A B) (dist B D) := by
    rw [triCount_eq, triCount_eq, dist_comm D B, dist_comm D A]; ring
  have e0 : at3 pyrCharge A B D = at3 pyrScore A B D / triCount (dist A D) (dist A B) (dist B D) := rfl
  have e1 : at3 pyrCharge A D B = at3 pyrScore A B D / triCount (dist A D) (dist A B) (dist B D) := by
    rw [← g1, ← c1]; rfl
  have e2 : at3 pyrCharge D A B = at3 pyrScore A B D / triCount (dist A D) (dist A B) (dist B D) := by
    rw [← g2, ← c2]; rfl
  rw [e0, e1, e2, ← add_mul, ← add_mul, key]
  by_cases h0 : triCount (dist A D) (dist A B) (dist B D) = 0
  · rw [h0]; simpa [at3] using hG.pyr_nonneg _ _ _ h h0
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0)]; simp

theorem total_nonneg (hsep : Separated (S : Set V3)) (hA : SignA4) (hG : GapBounds) (hT : TurnSign) :
    0 ≤ total C := by
  have h1 := tet_crit (S := S) hA
  have h2 := tri_crit C hG
  have h3 : ∑ v ∈ S, ∑ w ∈ S, cr (dist v w) * (arcRate (dist v w) * C.arc v w) ≤
      ∑ v ∈ S, ∑ w ∈ S, arcRate (dist v w) * C.arc v w := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    unfold cr
    split_ifs
    · simp
    · rw [zero_mul]
      by_cases h0 : C.arc v w = 0
      · simp [h0]
      · obtain ⟨a1, a2, a3, a4⟩ := C.arc_bond v w h0
        exact mul_nonneg (hG.arc_nonneg _ (hsep a1 a2 a3) a4.le) (C.arc_nonneg v w)
  have h4 : 0 ≤ ∑ v ∈ S, sphRate * C.sph v :=
    Finset.sum_nonneg fun v _ => mul_nonneg hG.sph.le (C.sph_nonneg v)
  have h5 : 0 ≤ ∑ v ∈ S, ∑ w ∈ S, cr (dist v w) *
      ((∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 charge v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 pyrCharge v B w) + arcRate (dist v w) * C.arc v w) := by
    refine Finset.sum_nonneg fun v hv => Finset.sum_nonneg fun w hw => ?_
    unfold cr
    split_ifs with hc
    · have hne : v ≠ w := by
        rintro rfl; have := hc.1; rw [dist_self] at this; norm_num at this
      have hd : dist v w < 2 * √2 := by
        have : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith [hc.2]
      obtain ⟨T, u, -, -, hu, h0, h1, h4, h3⟩ := C.turn v hv w hw hne hd
      rw [one_mul, turn_eval C T u hu h0 h1 h4 h3 charge charge_symm hne pyrCharge]
      have := hT _ T hc
      unfold Turn.total Turn.charge at this
      exact this
    · simp
  have h6 : ∑ v ∈ S, ∑ w ∈ S, cr (dist v w) *
      ((∑ B ∈ S, ∑ D ∈ S, if IsCell4 v B w D then at4 charge v B w D else 0) / 2
      + (∑ B ∈ S, C.free v B w * at3 pyrCharge v B w) + arcRate (dist v w) * C.arc v w) =
      tetSum S (fun A B D E => cr (dist A D) * at4 charge A B D E) / 2
      + triSum S C.free (fun A B D => cr (dist A D) * at3 pyrCharge A B D)
      + ∑ v ∈ S, ∑ w ∈ S, cr (dist v w) * (arcRate (dist v w) * C.arc v w) := by
    rw [tetSum_reorder, triSum_reorder, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_add, mul_add]
    congr 2
    · rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      split_ifs <;> simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      ring
  unfold total
  linarith

end
end Vol
end KeplerHand
