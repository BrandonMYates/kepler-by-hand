module

public import KeplerHand.Defs

/-! The Prékopa-Leindler inequality, by induction on the dimension. Classical argument: superlevel sets and the
one dimensional inequality `|A| + |B| ≤ |A + B|` in dimension one, Fubini in the induction. -/

@[expose] public section

open MeasureTheory Set Pointwise
open scoped ENNReal
namespace KeplerHand.Iso

/-- one dimension, compact sets: `A + max... ` two translates that meet in one point -/
theorem add_le_compact {A B C : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (nA : A.Nonempty) (nB : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) : volume A + volume B ≤ volume C := by
  obtain ⟨a, ha, ma⟩ := hA.exists_isGreatest nA
  obtain ⟨b, hb, mb⟩ := hB.exists_isLeast nB
  have e1 : volume ((fun x => x + b) '' A) = volume A := by simp
  have e2 : volume ((fun x => a + x) '' B) = volume B := by simp
  have hi : volume (((fun x => x + b) '' A) ∩ ((fun x => a + x) '' B)) = 0 := by
    refine measure_mono_null (t := {a + b}) ?_ (by simp)
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
    have := ma hx; have := mb hy
    simp only [mem_singleton_iff] at *; linarith
  have m2 : MeasurableSet ((fun x => a + x) '' B) := (hB.image (by fun_prop)).measurableSet
  have := measure_union_add_inter (μ := volume) ((fun x => x + b) '' A) m2
  rw [hi, add_zero, e1, e2] at this
  rw [← this]
  apply measure_mono
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact hC _ hx _ hb
  · exact hC _ ha _ hy

/-- one dimension, measurable sets -/
theorem add_le_meas {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (nA : A.Nonempty) (nB : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) : volume A + volume B ≤ volume C := by
  obtain ⟨a, ha⟩ := nA
  obtain ⟨b, hb⟩ := nB
  have : Nonempty {i : Set ℝ // i ⊆ A ∧ IsCompact i} := ⟨⟨{a}, by simpa using ha, isCompact_singleton⟩⟩
  have : Nonempty {i : Set ℝ // i ⊆ B ∧ IsCompact i} := ⟨⟨{b}, by simpa using hb, isCompact_singleton⟩⟩
  have key : ∀ K, K ⊆ A → IsCompact K → ∀ L, L ⊆ B → IsCompact L → volume K + volume L ≤ volume C := by
    intro K hK cK L hL cL
    calc volume K + volume L ≤ volume (K ∪ {a}) + volume (L ∪ {b}) :=
          add_le_add (measure_mono subset_union_left) (measure_mono subset_union_left)
      _ ≤ volume C := add_le_compact (cK.union isCompact_singleton) (cL.union isCompact_singleton)
          ⟨a, by simp⟩ ⟨b, by simp⟩ (fun x hx y hy => hC x
            (union_subset hK (by simpa using ha) hx) y (union_subset hL (by simpa using hb) hy))
  have eA : volume A = ⨆ K : {i : Set ℝ // i ⊆ A ∧ IsCompact i}, volume K.1 := by
    rw [hA.measure_eq_iSup_isCompact, iSup_subtype]; simp only [iSup_and]
  have eB : volume B = ⨆ K : {i : Set ℝ // i ⊆ B ∧ IsCompact i}, volume K.1 := by
    rw [hB.measure_eq_iSup_isCompact, iSup_subtype]; simp only [iSup_and]
  rw [eA, eB]
  exact ENNReal.iSup_add_iSup_le fun K L => key K.1 K.2.1 K.2.2 L.1 L.2.1 L.2.2

/-- the superlevel sets: the arithmetic form of the one dimensional inequality, for functions with values in `[0,1]`
that come arbitrarily close to `1` -/
theorem arith {l : ℝ} (l0 : 0 < l) (l1 : l < 1) {f g h : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (mh : Measurable h) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x) (f1 : ∀ x, f x ≤ 1)
    (g1 : ∀ x, g x ≤ 1) (sf : ∀ t < 1, ∃ x, t < f x) (sg : ∀ t < 1, ∃ x, t < g x)
    (H : ∀ x y t, 0 < t → t < f x → t < g y → t < h ((1 - l) * x + l * y)) :
    ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (f x)) + ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (g x))
      ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  have L : ∀ u : ℝ → ℝ, Measurable u → (∀ x, 0 ≤ u x) →
      ∫⁻ x, ENNReal.ofReal (u x) = ∫⁻ t in Ioi (0 : ℝ), volume {x | t < u x} := fun u mu u0 =>
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall u0) mu.aemeasurable
  have anti : ∀ u : ℝ → ℝ, Measurable fun t : ℝ => volume {x | t < u x} := fun u =>
    Antitone.measurable fun s t hst => measure_mono fun x (hx : t < u x) => lt_of_le_of_lt hst hx
  rw [L f mf f0, L g mg g0, L h mh h0, ← lintegral_const_mul _ (anti f), ← lintegral_const_mul _ (anti g),
    ← lintegral_add_left ((anti f).const_mul _)]
  refine setLIntegral_mono (anti h) fun t (ht : 0 < t) => ?_
  rcases lt_or_ge t 1 with t1 | t1
  · have sc : ∀ (c : ℝ), 0 < c → ∀ A : Set ℝ, ENNReal.ofReal c * volume A = volume ((fun x => c * x) '' A) := by
      intro c hc A
      have := Measure.addHaar_smul (volume : Measure ℝ) c A
      simp only [Module.finrank_self, pow_one, abs_of_pos hc] at this
      rw [← this]; rfl
    have hs : ∀ (c : ℝ), 0 < c → ∀ A : Set ℝ, MeasurableSet A → MeasurableSet ((fun x => c * x) '' A) := by
      intro c hc A hA
      have : (fun x => c * x) '' A = (fun x => c⁻¹ * x) ⁻¹' A := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; simpa [hc.ne'] using hx
        · intro hy; exact ⟨c⁻¹ * y, hy, by field_simp⟩
      rw [this]; exact hA.preimage (by fun_prop)
    rw [sc _ (by linarith) , sc _ l0]
    refine add_le_meas (hs _ (by linarith) _ (measurableSet_lt measurable_const mf)) (hs _ l0 _ (measurableSet_lt measurable_const mg))
      (Nonempty.image _ (sf t t1)) (Nonempty.image _ (sg t t1)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact H x y t ht hx hy
  · have e1 : {x | t < f x} = ∅ := by ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [f1 x]
    have e2 : {x | t < g x} = ∅ := by ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [g1 x]
    rw [e1, e2]; simp

/-- The Prékopa-Leindler inequality on a space `β`, as a property. -/
def PL (β : Type*) [AddCommGroup β] [Module ℝ β] [MeasureSpace β] : Prop :=
  ∀ l : ℝ, 0 < l → l < 1 → ∀ f g h : β → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) →
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x

theorem amgm {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (a b : ℝ≥0∞) :
    a ^ (1 - l) * b ^ l ≤ ENNReal.ofReal (1 - l) * a + ENNReal.ofReal l * b := by
  have := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1 - l)) (Real.toNNReal l) a b (by
    rw [← Real.toNNReal_add (by linarith) l0.le]; simp)
  rw [Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 1 - l), Real.coe_toNNReal _ l0.le] at this
  exact this

/-- one dimension, bounded functions -/
theorem pl_bdd {l : ℝ} (l0 : 0 < l) (l1 : l < 1) {f g h : ℝ → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (mh : Measurable h) (bf : ⨆ x, f x ≠ ∞) (bg : ⨆ x, g x ≠ ∞)
    (H : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x := by
  have l1' : 0 < 1 - l := by linarith
  set A := ⨆ x, f x with hA
  set B := ⨆ x, g x with hB
  have fA : ∀ x, f x ≤ A := le_iSup f
  have gB : ∀ x, g x ≤ B := le_iSup g
  rcases eq_or_ne A 0 with A0 | A0
  · have : ∀ x, f x = 0 := fun x => le_antisymm ((fA x).trans A0.le) bot_le
    simp [this, ENNReal.zero_rpow_of_pos l1']
  rcases eq_or_ne B 0 with B0 | B0
  · have : ∀ x, g x = 0 := fun x => le_antisymm ((gB x).trans B0.le) bot_le
    simp [this, ENNReal.zero_rpow_of_pos l0]
  set c := A ^ (1 - l) * B ^ l with hc
  have c0 : c ≠ 0 := mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 A0) bf).ne' (ENNReal.rpow_pos (pos_iff_ne_zero.2 B0) bg).ne'
  have ct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg l1'.le bf) (ENNReal.rpow_ne_top_of_nonneg l0.le bg)
  have f1 : ∀ x, f x / A ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by simpa using fA x)
  have g1 : ∀ x, g x / B ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by simpa using gB x)
  have tt : ∀ {a : ℝ≥0∞}, a ≤ 1 → a ≠ ∞ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have mt : ∀ {a : ℝ≥0∞}, a ≤ 1 → a.toReal ≤ 1 := fun h => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have sup : ∀ (u : ℝ → ℝ≥0∞) (U : ℝ≥0∞), U = ⨆ x, u x → U ≠ 0 → U ≠ ∞ → (∀ x, u x / U ≤ 1) →
      ∀ t < 1, ∃ x, t < (u x / U).toReal := by
    intro u U hU U0 Ut u1 t ht
    rcases lt_or_ge t 0 with h | h
    · exact ⟨0, h.trans_le ENNReal.toReal_nonneg⟩
    have : ENNReal.ofReal t * U < ⨆ x, u x := by
      rw [← hU]
      calc ENNReal.ofReal t * U < 1 * U := by
            rw [ENNReal.mul_lt_mul_iff_left U0 Ut]; simpa using ht
        _ = U := one_mul _
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 this
    refine ⟨x, ?_⟩
    rw [← ENNReal.ofReal_lt_iff_lt_toReal h (tt (u1 x)), ENNReal.lt_div_iff_mul_lt (Or.inl U0) (Or.inl Ut)]
    exact hx
  have key := arith l0 l1 (f := fun x => (f x / A).toReal) (g := fun x => (g x / B).toReal)
    (h := fun x => (min (h x / c) 1).toReal) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun x => mt (f1 x)) (fun x => mt (g1 x)) (sup f A hA A0 bf f1) (sup g B hB B0 bg g1) (by
      intro x y t t0 h1 h2
      have t1 : t < 1 := h1.trans_le (mt (f1 x))
      rw [← ENNReal.ofReal_lt_iff_lt_toReal t0.le (tt (f1 x))] at h1
      rw [← ENNReal.ofReal_lt_iff_lt_toReal t0.le (tt (g1 y))] at h2
      rw [← ENNReal.ofReal_lt_iff_lt_toReal t0.le (tt (min_le_right _ _))]
      refine lt_min ?_ (by simpa using t1)
      set T := ENNReal.ofReal t
      have T0 : T ≠ 0 := by simpa [T] using t0
      calc T = T ^ (1 - l) * T ^ l := by
            rw [← ENNReal.rpow_add _ _ T0 ENNReal.ofReal_ne_top]; simp
        _ < (f x / A) ^ (1 - l) * (g y / B) ^ l :=
            ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow h1 l1') (ENNReal.rpow_lt_rpow h2 l0)
        _ = (f x ^ (1 - l) * g y ^ l) / c := by
            rw [ENNReal.div_rpow_of_nonneg _ _ l1'.le, ENNReal.div_rpow_of_nonneg _ _ l0.le, hc,
              ENNReal.mul_div_mul_comm (Or.inr (ENNReal.rpow_ne_top_of_nonneg l0.le bg)) (Or.inl (ENNReal.rpow_ne_top_of_nonneg l1'.le bf))]
        _ ≤ _ := ENNReal.div_le_div_right (H x y) _)
  simp only [ENNReal.ofReal_toReal (tt (f1 _)), ENNReal.ofReal_toReal (tt (g1 _)),
    ENNReal.ofReal_toReal (tt (min_le_right _ _))] at key
  have k2 := (amgm l0 l1 _ _).trans (key.trans (lintegral_mono fun x => min_le_left (h x / c) 1))
  simp only [div_eq_mul_inv] at k2
  rw [lintegral_mul_const _ mf, lintegral_mul_const _ mg, lintegral_mul_const _ mh] at k2
  simp only [← div_eq_mul_inv] at k2
  rw [ENNReal.div_rpow_of_nonneg _ _ l1'.le, ENNReal.div_rpow_of_nonneg _ _ l0.le,
    ← ENNReal.mul_div_mul_comm (Or.inr (ENNReal.rpow_ne_top_of_nonneg l0.le bg)) (Or.inl (ENNReal.rpow_ne_top_of_nonneg l1'.le bf)), ← hc] at k2
  exact by
    have := mul_le_mul_left k2 c
    rwa [ENNReal.div_mul_cancel c0 ct, ENNReal.div_mul_cancel c0 ct] at this

/-- the Prékopa-Leindler inequality on the line -/
theorem pl_line : PL ℝ := by
  intro l l0 l1 f g h mf mg mh H
  have l1' : 0 < 1 - l := by linarith
  rcases eq_or_ne (∫⁻ x, f x) 0 with F0 | F0
  · simp [F0, ENNReal.zero_rpow_of_pos l1']
  rcases eq_or_ne (∫⁻ x, g x) 0 with G0 | G0
  · simp [G0, ENNReal.zero_rpow_of_pos l0]
  have lim : ∀ u : ℝ → ℝ≥0∞, Measurable u →
      Filter.Tendsto (fun n : ℕ => ∫⁻ x, min (u x) n) Filter.atTop (nhds (∫⁻ x, u x)) := by
    intro u mu
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by fun_prop) (Filter.Eventually.of_forall fun x m n hmn =>
      min_le_min_left _ (by exact_mod_cast hmn)) (Filter.Eventually.of_forall fun x => ?_)
    have := (tendsto_const_nhds (x := u x)).min ENNReal.tendsto_nat_nhds_top
    simpa using this
  have r1 : ∀ {a : ℝ≥0∞} {s : ℝ}, 0 < s → a ≠ 0 → a ^ s ≠ 0 := fun hs ha => by
    simp [ENNReal.rpow_eq_zero_iff, ha, not_lt.2 hs.le]
  refine le_of_tendsto (ENNReal.Tendsto.mul ((lim f mf).ennrpow_const (1 - l)) (Or.inl (r1 l1' F0))
    ((lim g mg).ennrpow_const l) (Or.inl (r1 l0 G0))) (Filter.Eventually.of_forall fun n => ?_)
  have bd : ∀ u : ℝ → ℝ≥0∞, ⨆ x, min (u x) (n : ℝ≥0∞) ≠ ∞ := fun u =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun x => min_le_right _ _)
  exact pl_bdd l0 l1 (by fun_prop) (by fun_prop) mh (bd f) (bd g) fun x y =>
    (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) l1'.le) (ENNReal.rpow_le_rpow (min_le_left _ _) l0.le)).trans
      (by simpa using H x y)

/-- products: Fubini -/
theorem PL.prod {β γ : Type*} [AddCommGroup β] [Module ℝ β] [MeasureSpace β] [AddCommGroup γ] [Module ℝ γ]
    [MeasureSpace γ] [SFinite (volume : Measure β)] [SFinite (volume : Measure γ)] (hβ : PL β) (hγ : PL γ) : PL (β × γ) := by
  intro l l0 l1 f g h mf mg mh H
  rw [Measure.volume_eq_prod, lintegral_prod _ mf.aemeasurable, lintegral_prod _ mg.aemeasurable,
    lintegral_prod _ mh.aemeasurable]
  exact hβ l l0 l1 _ _ _ mf.lintegral_prod_right' mg.lintegral_prod_right' mh.lintegral_prod_right' fun x y =>
    hγ l l0 l1 _ _ _ (mf.comp measurable_prodMk_left) (mg.comp measurable_prodMk_left)
      (mh.comp measurable_prodMk_left) fun u v => H (x, u) (y, v)

/-- transport along a measure preserving linear bijection -/
theorem PL.map {β γ : Type*} [AddCommGroup β] [Module ℝ β] [MeasureSpace β] [AddCommGroup γ] [Module ℝ γ]
    [MeasureSpace γ] (hβ : PL β) (e : β → γ) (he : MeasurePreserving e)
    (lin : ∀ (a b : ℝ) x y, e (a • x + b • y) = a • e x + b • e y) : PL γ := by
  intro l l0 l1 f g h mf mg mh H
  rw [← he.lintegral_comp mf, ← he.lintegral_comp mg, ← he.lintegral_comp mh]
  exact hβ l l0 l1 _ _ _ (mf.comp he.measurable) (mg.comp he.measurable) (mh.comp he.measurable) fun x y => by
    simpa [lin] using H (e x) (e y)

theorem pl_pi : ∀ n : ℕ, PL (Fin n → ℝ)
  | 0 => by
    intro l l0 l1 f g h mf mg mh H
    have e : ∀ u : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, u x = u 0 := fun u => by
      rw [volume_pi, Measure.pi_of_empty _ 0]; simp
    rw [e, e, e]; simpa using H 0 0
  | n + 1 => by
    refine (pl_line.prod (pl_pi n)).map _ ((volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm _) ?_
    intro a b x y
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The Prékopa-Leindler inequality in Euclidean `n`-space -/
theorem prekopa_leindler (n : ℕ) : PL (EuclideanSpace ℝ (Fin n)) :=
  (pl_pi n).map _ (PiLp.volume_preserving_toLp (Fin n)) fun a b x y => by simp

end KeplerHand.Iso
