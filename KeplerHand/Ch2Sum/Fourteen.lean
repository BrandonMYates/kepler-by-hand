module

public import KeplerHand.Ch2Sum.Prices
public import KeplerHand.Contracts.Graph
public import KeplerHand.Contracts.Numerics

/-! Chapter 2, section 2: no fourteen points with `U ≤ .52`. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch2
open Lab
variable {n : ℕ}

theorem mstar_low {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = L) :
    Mstar T l v = 0.48 * T.deg v + 0.202 * nbrs T (l · = H) v + 0.0375 * pairs T (l · = H) v
      + 0.566 * nbrs T (l · = F) v - 0.46 * (T.deg v * Astar - 2 * Real.pi) := by
  unfold Mstar; rw [price_low hl hv, hv]; rfl
theorem mstar_high {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = H) :
    Mstar T l v = 0.38 * T.deg v + 0.330 * nbrs T (l · = H) v - 0.090 * pairs T (l · = H) v
      - 0.04 * (T.deg v * Astar - 2 * Real.pi) := by
  unfold Mstar; rw [price_high hl hv, hv]; rfl
theorem mstar_F {T : SphereTri n} {l : Fin n → Lab} (hl : GoodLab T l) {v} (hv : l v = F) :
    Mstar T l v = 0.536 * T.deg v := by
  unfold Mstar; rw [price_F hl hv, hv]; simp [sl]

theorem B14_gt (hA : AstarBounds) (hP : PiBounds) : 0.66448 < B 14 := by
  unfold B; push_cast; linarith [hA.1, hP.2]
theorem Y6_gt (hA : AstarBounds) (hP : PiBounds) : 1.10257 < Y 6 := by
  unfold Y; push_cast; linarith [hA.1, hP.2]

theorem excess_ge (T : SphereTri 14) : 2 ≤ T.excess := by
  have h := sum_deg T
  have : ∑ v, T.deg v ≤ ∑ v : Fin 14, (T.deg v - 5) + ∑ _v : Fin 14, 5 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  unfold SphereTri.excess; omega

/-- high neighbors of a high vertex -/
theorem high_nbrs (T : SphereTri n) (v : Fin n) :
    nbrs T (6 ≤ T.deg ·) v + (T.deg v - 5) ≤ T.excess := by
  classical
  unfold SphereTri.excess nbrs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm, Finset.card_eq_sum_ones]
  apply Nat.add_le_add_left
  refine le_trans (Finset.sum_le_sum (g := fun a => T.deg a - 5) ?_)
    (Finset.sum_le_sum_of_subset ?_)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [ha.1.1.symm]

theorem no_four (hA : AstarBounds) (hP : PiBounds) (h5 : Sum5) (hG : AppA14Four)
    {p : Fin 14 → V3} {T : SphereTri 14}
    (hp : IsLocal p) (hT : IsHullTri p T) (hu : U p ≤ 0.52) (hH : 4 ≤ T.excess) : False := by
  classical
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  let l : Fin 14 → Lab := fun v => if 6 ≤ T.deg v then H else L
  have lH : ∀ v, l v = H ↔ 6 ≤ T.deg v := by intro v; simp only [l]; split_ifs <;> simp_all
  have lF : ∀ v, l v ≠ F := by intro v; simp only [l]; split_ifs <;> simp
  have hl : GoodLab T l := good_of T l fun i _ _ h => absurd h (lF i)
  have hS : (l · = H) = (6 ≤ T.deg ·) := by funext v; simp [lH]
  have hSF : ∀ v, nbrs T (l · = F) v = 0 := by
    intro v
    simpa using nbrs_le_card T (l · = F) v ∅ fun x _ h => absurd h (lF x)
  have hc : 0.23 * T.excess * Y 6 ≤ ∑ v, (wt (l v) - 1) * Y (T.deg v) := by
    unfold SphereTri.excess
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : 6 ≤ T.deg v
    · rw [(lH v).2 h]
      have h' : (6 : ℝ) ≤ T.deg v := by exact_mod_cast h
      rw [Nat.cast_sub (by omega)]
      unfold wt Y; push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : (0:ℝ) ≤ 2 * Real.pi - 5 * Astar)]
    · have : l v = L := by simp [l, h]
      rw [this, show T.deg v - 5 = 0 by omega]; simp [wt]
  have hh : ∀ v, l v = H → Mstar T l v ≤ 0.08 * Real.pi + (0.38 - 0.04 * Astar) * (T.excess + 5)
      := by
    intro v hv
    rw [mstar_high hl hv, hS]
    have h1 := high_nbrs T v
    have h6 := (lH v).1 hv
    have h2 : nbrs T (6 ≤ T.deg ·) v + T.deg v ≤ T.excess + 5 := by omega
    have h2' : (nbrs T (6 ≤ T.deg ·) v : ℝ) + T.deg v ≤ T.excess + 5 := by exact_mod_cast h2
    have h3 : (0:ℝ) ≤ pairs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
    have h4 : (0:ℝ) ≤ nbrs T (6 ≤ T.deg ·) v := Nat.cast_nonneg _
    generalize (nbrs T (6 ≤ T.deg ·) v : ℝ) = k at *
    generalize (pairs T (6 ≤ T.deg ·) v : ℝ) = q at *
    generalize (T.deg v : ℝ) = d at *
    generalize (T.excess : ℝ) = E at *
    have h7 := mul_nonneg (by linarith : (0:ℝ) ≤ E + 5 - d)
      (by linarith : (0:ℝ) ≤ 0.05 - 0.04 * Astar)
    linarith
  have d3 := three_le_deg T (by norm_num)
  rcases hH.lt_or_eq with h | h
  · -- five or more
    have h' : (5 : ℝ) ≤ T.excess := by exact_mod_cast h
    refine sum5_absurd h5 hp hT hu le_rfl hl (3.66 + 0.331 * (T.excess - 5)) _ (by linarith)
      ?_ hc ?_
    · intro v
      by_cases hv : l v = H
      · refine (hh v hv).trans ?_
        have := mul_nonneg (sub_nonneg.2 h') (by linarith : (0:ℝ) ≤ 0.04 * Astar - 0.049)
        linarith
      · have h6 : ¬ 6 ≤ T.deg v := fun h => hv ((lH v).2 h)
        have hv' : l v = L := by simp [l, h6]
        have := price_low_le' hl lF hv'
        unfold Mstar
        rw [hv']
        have h7 : (T.deg v : ℝ) ≤ 5 := by exact_mod_cast (by omega : T.deg v ≤ 5)
        unfold sl Y
        have := mul_nonneg (sub_nonneg.2 h7) (by linarith : (0:ℝ) ≤ 0.7195 - 0.46 * Astar)
        linarith
    · have := B14_gt hA hP
      have := Y6_gt hA hP
      have := mul_nonneg (by linarith : (0:ℝ) ≤ T.excess) (by linarith : (0:ℝ) ≤ Y 6 - 1.10257)
      linarith
  · have hex : T.excess = 4 := h.symm
    have hex' : (T.excess : ℝ) = 4 := by exact_mod_cast hex
    refine sum5_absurd h5 hp hT hu le_rfl hl 3.2283 _ (by norm_num) ?_ hc ?_
    · intro v
      by_cases hv : l v = H
      · refine (hh v hv).trans ?_
        rw [hex']; linarith
      · have h6 : ¬ 6 ≤ T.deg v := fun h => hv ((lH v).2 h)
        have hv' : l v = L := by simp [l, h6]
        rw [mstar_low hl hv', hSF, hS]
        obtain ⟨g1, g2⟩ := hG T hex v
        have g1' : nbrs T (6 ≤ T.deg ·) v ≤ 3 := by
          unfold nbrs; convert g1 (by omega)
        have g2' : T.deg v = 3 → nbrs T (6 ≤ T.deg ·) v ≤ 2 := by
          intro h; unfold nbrs; convert g2 h
        have q1 := pairs_le T (6 ≤ T.deg ·) v
        have q2 := pairs_lt T (6 ≤ T.deg ·) v
        have d := d3 v
        have : (T.deg v = 3 ∧ nbrs T (6 ≤ T.deg ·) v ≤ 2 ∧ pairs T (6 ≤ T.deg ·) v ≤ 1) ∨
          ((T.deg v = 4 ∨ T.deg v = 5) ∧ nbrs T (6 ≤ T.deg ·) v ≤ 3 ∧
            pairs T (6 ≤ T.deg ·) v ≤ 2) := by omega
        rcases this with ⟨hd, hk, hq⟩ | ⟨hd | hd, hk, hq⟩ <;>
        · rw [hd]
          have hk' : (nbrs T (6 ≤ T.deg ·) v : ℝ) ≤ _ := Nat.cast_le.2 hk
          have hq' : (pairs T (6 ≤ T.deg ·) v : ℝ) ≤ _ := Nat.cast_le.2 hq
          push_cast at hk' hq' ⊢
          linarith
    · have := B14_gt hA hP
      have := Y6_gt hA hP
      rw [hex']; linarith

theorem no_two (hA : AstarBounds) (hP : PiBounds) (h5 : Sum5) (hG : AppA14Two)
    {p : Fin 14 → V3} {T : SphereTri 14}
    (hp : IsLocal p) (hT : IsHullTri p T) (hu : U p ≤ 0.52) (hH : T.excess = 2) : False := by
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  obtain ⟨a, b, hab, da, db, dv, nab, hn⟩ := hG T hH
  let l : Fin 14 → Lab := fun v => if v = a ∨ v = b then F else L
  have la : l a = F := by simp [l]
  have lb : l b = F := by simp [l]
  have lo : ∀ v, v ≠ a → v ≠ b → l v = L := by intro v h1 h2; simp [l, h1, h2]
  have lF : ∀ v, l v = F → v = a ∨ v = b := by
    intro v h; by_contra hc; push Not at hc; rw [lo v hc.1 hc.2] at h; cases h
  have lH : ∀ v, l v ≠ H := by intro v; simp only [l]; split_ifs <;> simp
  have hl : GoodLab T l := good_of T l fun i j h hi => by
    apply lo
    · rintro rfl
      rcases lF i hi with rfl | rfl
      · exact h.1 rfl
      · exact nab (adj_symm T h)
    · rintro rfl
      rcases lF i hi with rfl | rfl
      · exact nab h
      · exact h.1 rfl
  have hc : 0.92 * Y 6 ≤ ∑ v, (wt (l v) - 1) * Y (T.deg v) := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b})]
    · rw [Finset.sum_pair hab, la, lb, da, db]; unfold wt; linarith
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [lo x hx.1 hx.2]; simp [wt]
  refine sum5_absurd h5 hp hT hu le_rfl hl 3.228 _ (by norm_num) ?_ hc ?_
  · intro v
    by_cases hv : l v = F
    · rw [mstar_F hl hv]
      rcases lF v hv with rfl | rfl
      · rw [da]; norm_num
      · rw [db]; norm_num
    · have h1 : v ≠ a := by rintro rfl; exact hv la
      have h2 : v ≠ b := by rintro rfl; exact hv lb
      rw [mstar_low hl (lo v h1 h2), dv v h1 h2]
      have k0 : nbrs T (l · = H) v ≤ 0 :=
        nbrs_le_card T (l · = H) v ∅ fun x _ h => absurd h (lH x)
      have q0 := pairs_le T (l · = H) v
      have k1 : nbrs T (l · = F) v ≤ 1 := by
        by_cases hva : T.Adj v a
        · refine nbrs_le_card T _ v {a} fun x hx hF => ?_
          rcases lF x hF with rfl | rfl
          · simp
          · exact absurd ⟨hva, hx⟩ (hn v)
        · refine nbrs_le_card T _ v {b} fun x hx hF => ?_
          rcases lF x hF with rfl | rfl
          · exact absurd hx hva
          · simp
      have k1' : (nbrs T (l · = F) v : ℝ) ≤ 1 := by exact_mod_cast k1
      rw [show nbrs T (l · = H) v = 0 by omega, show pairs T (l · = H) v = 0 by omega]
      push_cast; linarith
  · have := B14_gt hA hP
    have := Y6_gt hA hP
    linarith

theorem no_three (hA : AstarBounds) (hP : PiBounds) (h5 : Sum5) (hG : AppA14Three)
    {p : Fin 14 → V3} {T : SphereTri 14}
    (hp : IsLocal p) (hT : IsHullTri p T) (hu : U p ≤ 0.52) (hH : T.excess = 3) : False := by
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have hB := B14_gt hA hP
  have hY := Y6_gt hA hP
  obtain ⟨a, b, c, hab, hac, hbc, da, db, dc, dv, -, nac, nbc, h5v, h4v⟩ := hG T hH
  have hsub : ∀ l : Fin 14 → Lab, (∀ v, v ≠ a → v ≠ b → v ≠ c → l v = L) →
      ∑ v, (wt (l v) - 1) * Y (T.deg v)
        = (wt (l a) - 1) * Y 6 + (wt (l b) - 1) * Y 6 + (wt (l c) - 1) * Y 6 := by
    intro l lo
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, da, db, dc]; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [lo x hx.1 hx.2.1 hx.2.2]; simp [wt]
  by_cases adj : T.Adj a b
  · let l : Fin 14 → Lab := fun v => if v = c then F else if v = a ∨ v = b then H else L
    have la : l a = H := by simp [l, hac]
    have lb : l b = H := by simp [l, hbc]
    have lc : l c = F := by simp [l]
    have lo : ∀ v, v ≠ a → v ≠ b → v ≠ c → l v = L := by
      intro v h1 h2 h3; simp [l, h1, h2, h3]
    have lF : ∀ v, l v = F → v = c := by
      intro v h; by_contra hc
      by_cases h1 : v = a
      · rw [h1, la] at h; cases h
      by_cases h2 : v = b
      · rw [h2, lb] at h; cases h
      rw [lo v h1 h2 hc] at h; cases h
    have lH : ∀ v, l v = H → v = a ∨ v = b := by
      intro v h; by_contra hcc
      push Not at hcc
      by_cases h1 : v = c
      · rw [h1, lc] at h; cases h
      rw [lo v hcc.1 hcc.2 h1] at h; cases h
    have hl : GoodLab T l := good_of T l fun i j h hi => by
      obtain rfl := lF i hi
      refine lo j ?_ ?_ ?_
      · rintro rfl; exact nac (adj_symm T h)
      · rintro rfl; exact nbc (adj_symm T h)
      · rintro rfl; exact h.1 rfl
    refine sum5_absurd h5 hp hT hu le_rfl hl 3.228 (0.92 * Y 6) (by norm_num) ?_ ?_
      (by linarith)
    swap
    · rw [hsub l lo, la, lb, lc]; unfold wt; linarith
    intro v
    by_cases h3 : v = c
    · rw [h3, mstar_F hl lc, dc]; norm_num
    have high : ∀ x y, l x = H → T.deg x = 6 → (∀ z, l z = H → z = x ∨ z = y) →
        Mstar T l x ≤ 3.228 := by
      intro x y hx hd hz
      rw [mstar_high hl hx, hd]
      have k1 : nbrs T (l · = H) x ≤ 1 := by
        refine nbrs_le_card T _ x {y} fun z hxz hzH => ?_
        rcases hz z hzH with rfl | rfl
        · exact absurd rfl hxz.1
        · simp
      have k1' : (nbrs T (l · = H) x : ℝ) ≤ 1 := by exact_mod_cast k1
      have q0 : (0:ℝ) ≤ pairs T (l · = H) x := Nat.cast_nonneg _
      push_cast; linarith
    by_cases h1 : v = a
    · subst h1; exact high v b la da lH
    by_cases h2 : v = b
    · subst h2; exact high v a lb db fun z hz => (lH z hz).symm
    rw [mstar_low hl (lo v h1 h2 h3)]
    have q1 := pairs_le T (l · = H) v
    have q2 := pairs_lt T (l · = H) v
    have k2 : nbrs T (l · = H) v ≤ 2 := by
      rw [← Finset.card_pair hab]
      exact nbrs_le_card T _ v {a, b} fun z _ hz => by simpa using lH z hz
    by_cases hvc : T.Adj v c
    · have hd : T.deg v = 5 := by
        rcases dv v h1 h2 h3 with h | h
        · exact absurd hvc (h4v adj v h).2.2
        · exact h
      have kF : nbrs T (l · = F) v ≤ 1 :=
        nbrs_le_card T _ v {c} fun z _ hz => by simpa using lF z hz
      have kH : nbrs T (l · = H) v ≤ 1 := by
        by_cases hva : T.Adj v a
        · refine nbrs_le_card T _ v {a} fun x hx hxH => ?_
          rcases lH x hxH with rfl | rfl
          · simp
          · exact absurd ⟨hva, hx, hvc⟩ (h5v v hd)
        · refine nbrs_le_card T _ v {b} fun x hx hxH => ?_
          rcases lH x hxH with rfl | rfl
          · exact absurd hx hva
          · simp
      have kF' : (nbrs T (l · = F) v : ℝ) ≤ 1 := by exact_mod_cast kF
      have kH' : (nbrs T (l · = H) v : ℝ) ≤ 1 := by exact_mod_cast kH
      rw [show pairs T (l · = H) v = 0 by omega, hd]
      push_cast; linarith
    · have kF : nbrs T (l · = F) v ≤ 0 :=
        nbrs_le_card T _ v ∅ fun z hz hzF => absurd (lF z hzF ▸ hz) hvc
      have k2' : (nbrs T (l · = H) v : ℝ) ≤ 2 := by exact_mod_cast k2
      have hd := dv v h1 h2 h3
      have q3 : pairs T (l · = H) v ≤ 1 := by omega
      have q3' : (pairs T (l · = H) v : ℝ) ≤ 1 := by exact_mod_cast q3
      rw [show nbrs T (l · = F) v = 0 by omega]
      rcases hd with hd | hd <;> rw [hd] <;> push_cast <;> linarith
  · let l : Fin 14 → Lab := fun v => if v = a ∨ v = b ∨ v = c then F else L
    have la : l a = F := by simp [l]
    have lb : l b = F := by simp [l]
    have lc : l c = F := by simp [l]
    have lo : ∀ v, v ≠ a → v ≠ b → v ≠ c → l v = L := by
      intro v h1 h2 h3; simp [l, h1, h2, h3]
    have lF : ∀ v, l v = F → v = a ∨ v = b ∨ v = c := by
      intro v h; by_contra hc; push Not at hc; rw [lo v hc.1 hc.2.1 hc.2.2] at h; cases h
    have hl : GoodLab T l := good_of T l fun i j h hi => by
      have h' := adj_symm T h
      have h0 := h.1
      refine lo j ?_ ?_ ?_ <;> rintro rfl <;> rcases lF i hi with rfl | rfl | rfl <;>
        first | exact h0 rfl | exact adj h | exact adj h' | exact nac h | exact nac h' |
          exact nbc h | exact nbc h'
    refine sum5_absurd h5 hp hT hu le_rfl hl 3.88 (1.38 * Y 6) (by norm_num) ?_ ?_ (by linarith)
    · intro v
      by_cases hv : l v = F
      · rw [mstar_F hl hv]
        rcases lF v hv with rfl | rfl | rfl
        · rw [da]; norm_num
        · rw [db]; norm_num
        · rw [dc]; norm_num
      · have h1 : v ≠ a := by rintro rfl; exact hv la
        have h2 : v ≠ b := by rintro rfl; exact hv lb
        have h3 : v ≠ c := by rintro rfl; exact hv lc
        have := price_low_le hl (lo v h1 h2 h3)
        unfold Mstar
        rw [lo v h1 h2 h3]
        unfold sl Y
        rcases dv v h1 h2 h3 with hd | hd <;> rw [hd] at this ⊢ <;> push_cast at this ⊢ <;>
          linarith
    · rw [hsub l lo, la, lb, lc]; unfold wt; linarith

/-- Fourteen points with a triangulated hull. -/
theorem fourteen_hull (hA : AstarBounds) (hP : PiBounds) (hloc : TriangleIneq)
    (h2 : AppA14Two) (h3 : AppA14Three) (h4 : AppA14Four) {p : Fin 14 → V3} {T : SphereTri 14}
    (hp : IsLocal p) (hT : IsHullTri p T) : 0.52 < U p := by
  by_contra hu
  push Not at hu
  have h5 := sum5 hloc
  have := excess_ge T
  rcases (by omega : T.excess = 2 ∨ T.excess = 3 ∨ 4 ≤ T.excess) with h | h | h
  · exact no_two hA hP h5 h2 hp hT hu h
  · exact no_three hA hP h5 h3 hp hT hu h
  · exact no_four hA hP h5 h4 hp hT hu h

end KeplerHand.Ch2

namespace KeplerHand
/-- **Theorem of Chapter 2** from the contracts of the other parts. -/
theorem fourteenBound (hA : AstarBounds) (hP : PiBounds) (hharm : HarmonicBound)
    (hcov : CoverStep) (hhull : HullTriExists) (hloc : Ch2.TriangleIneq)
    (h2 : AppA14Two) (h3 : AppA14Three) (h4 : AppA14Four) : FourteenBound := by
  intro p hp
  by_contra hu
  push Not at hu
  have hc : Covers p := hcov 14 p hp fun q hq => by
    have h := hharm 15 q le_rfl hq
    have e : U q / 0.26 * 0.26 = U q := by field_simp
    push_cast at h
    linarith
  obtain ⟨T, hT⟩ := hhull 14 p hp hc
  exact absurd (Ch2.fourteen_hull hA hP hloc h2 h3 h4 hp hT) (not_lt.2 hu)
end KeplerHand
