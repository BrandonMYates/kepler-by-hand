module

public import KeplerHand.Ch3A.NewS
public import KeplerHand.Contracts.Ch2Sum
public import KeplerHand.Contracts.Ch4A
public import KeplerHand.Contracts.Numerics

/-! Chapter 4, "Two sevens are impossible". The label `H` marks the two sevens only. -/

@[expose] public section

open Finset
namespace KeplerHand
namespace Ch4A
open Supported FaceSum

/-- The weights: `1.46 + .26u` at `H`, `1 + .46u` at `L`. -/
noncomputable def W7 : Lab → ℝ → ℝ
  | .L, u => 1 + 0.46 * u
  | .H, u => 1.46 + 0.26 * u
/-- The corner prices; the first label is the corner. -/
noncomputable def pr7 : Lab → Lab → Lab → ℝ
  | .L, .L, .L => 0.48
  | .L, .H, .L => 0.763
  | .L, .L, .H => 0.763
  | .L, .H, .H => 1.45
  | .H, .L, .L => 0.716
  | .H, .H, .L => 0.798
  | .H, .L, .H => 0.798
  | .H, .H, .H => 0

/-- one corner of the local inequality -/
noncomputable def cor7 (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  W7 l₁ u₁ * (ang t₁ t₂ t₃ - Astar) + pr7 l₁ l₂ l₃ * u₁ - Cf l₂ l₃ u₂ u₃ t₁ * sgnAng t₁ t₂ t₃
      + Tf 0.295 l₁ l₂ l₃ u₂ u₃ t₁
noncomputable def score7 (l₁ l₂ l₃ : Lab) (u₁ u₂ u₃ t₁ t₂ t₃ : ℝ) : ℝ :=
  cor7 l₁ l₂ l₃ u₁ u₂ u₃ t₁ t₂ t₃ + cor7 l₂ l₃ l₁ u₂ u₃ u₁ t₂ t₃ t₁ +
    cor7 l₃ l₁ l₂ u₃ u₁ u₂ t₃ t₁ t₂

theorem adm_rot {a b c x y z : ℝ} (h : Adm a b c x y z) : Adm b c a y z x where
  h₁ := h.h₂
  h₂ := h.h₃
  h₃ := h.h₁
  sum := by linarith [h.sum]
  lo₁ := h.lo₂
  lo₂ := h.lo₃
  lo₃ := h.lo₁
  le₁ := h.le₂
  le₂ := h.le₃
  le₃ := h.le₁
  height := by
    obtain ⟨h1, h2⟩ := h.height
    have e : gramD y z x = gramD x y z := by unfold gramD; ring
    refine ⟨by rw [e]; exact h1, ?_⟩
    rw [e]; calc _ = _ := by ring
      _ ≤ _ := h2

theorem lifts2 {a b c x y z : ℝ} (h : Adm a b c x y z) : Ch2.Lifts a b c := by
  have := h.h₁; have := h.h₂; have := h.h₃; have := h.sum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem cLL (b c t : ℝ) : Ch2.Cedge .L .L b c t = Cf .L .L b c t := by
  simp only [Ch2.Cedge, Cf, Ch2.W, Ch2.wt, Ch2.sl, Ch2.lam, lamLL]
  congr 1; ring
theorem cFL (b c t : ℝ) : Ch2.Cedge .F .L b c t = Cf .H .L b c t := by
  simp only [Ch2.Cedge, Cf, CHL, lamHL, Ch2.W, Ch2.wt, Ch2.sl, Ch2.lam]
  congr 1; ring
theorem cLF (b c t : ℝ) : Ch2.Cedge .L .F b c t = Cf .L .H b c t := by
  simp only [Ch2.Cedge, Cf, CHL, lamHL, Ch2.W, Ch2.wt, Ch2.sl, Ch2.lam, add_comm c b]
  congr 1; ring

section
variable (hA : AstarBounds) (hP : PiBounds) (hT : Ch2.TriangleIneq) (hS : S1) (hG : SuppAngle)

include hT in
theorem s_LLL {a b c x y z : ℝ} (h : Adm a b c x y z) : 0 ≤ score7 .L .L .L a b c x y z := by
  have := hT .L .L .L a b c x y z (by decide) (lifts2 h) h.lo₁ h.lo₂ h.lo₃ h.le₁ h.le₂ h.le₃
    h.height
  simp only [Ch2.R, Ch2.term, cLL, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at this
  simp only [score7, cor7, W7, pr7, Tf]
  linarith

include hA hT hG in
theorem s_HLL {a b c x y z : ℝ} (h : Adm a b c x y z) : 0 ≤ score7 .H .L .L a b c x y z := by
  have h1 := hT .F .L .L a b c x y z (by decide) (lifts2 h) h.lo₁ h.lo₂ h.lo₃ h.le₁ h.le₂ h.le₃
    h.height
  have h2 := hG a b c x y z h
  have h3 := mul_nonneg h.h₁ (by linarith [hA.2] : (0:ℝ) ≤ 0.18 + 0.26 * (ang x y z - Astar))
  simp only [Ch2.R, Ch2.term, cLL, cFL, cLF, Ch2.W, Ch2.wt, Ch2.sl, Ch2.price] at h1
  simp only [score7, cor7, W7, pr7, Tf]
  linarith

include hA hP hS in
theorem s_LHH {a b c x y z : ℝ} (h : Adm a b c x y z) : 0 ≤ score7 .L .H .H a b c x y z := by
  have h1 := hS .L .H .H a b c x y z h
  have h2 : ang x y z ≤ Real.pi := Real.arccos_le_pi _
  have h3 := mul_nonneg h.h₁
    (by linarith [hA.1, hP.2] : (0:ℝ) ≤ 1.45 - 0.943 - 0.26 * (ang x y z - Astar))
  simp only [score, Wt, pr3] at h1
  simp only [score7, cor7, W7, pr7]
  linarith

theorem score7_rot (l₁ l₂ l₃ : Lab) (a b c x y z : ℝ) :
    score7 l₂ l₃ l₁ b c a y z x = score7 l₁ l₂ l₃ a b c x y z := by unfold score7; ring

include hA hP hT hS hG in
/-- The local inequality, on every face that is not `HHH`. -/
theorem s7 {l₁ l₂ l₃ : Lab} (hl : ¬ (l₁ = .H ∧ l₂ = .H ∧ l₃ = .H)) {a b c x y z : ℝ}
    (h : Adm a b c x y z) : 0 ≤ score7 l₁ l₂ l₃ a b c x y z := by
  have h' := adm_rot h
  have h'' := adm_rot h'
  cases l₁ <;> cases l₂ <;> cases l₃
  · exact s_LLL hT h
  · rw [← score7_rot, ← score7_rot]; exact s_HLL hA hT hG h''
  · rw [← score7_rot]; exact s_HLL hA hT hG h'
  · exact s_LHH hA hP hS h
  · exact s_HLL hA hT hG h
  · rw [← score7_rot]; exact s_LHH hA hP hS h'
  · rw [← score7_rot, ← score7_rot]; exact s_LHH hA hP hS h''
  · exact absurd ⟨rfl, rfl, rfl⟩ hl
end

/-! ### The two transfers -/

theorem contact_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 0.26) :
    contact (1 + a) (1 + b) ≤ 0.63 := by
  unfold contact
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) (sub_nonneg.2 h)]

theorem dot_ge {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p) (hT : IsHullTri p T)
    {f} (hf : f ∈ T.faces) {i j : Fin n} (hi : i ∈ f) (hj : j ∈ f) : -0.2062 ≤ dot p i j := by
  obtain ⟨m, h, hm, hh, he, -⟩ := hT.support f hf
  have h1 : inner ℝ m (dir p i + dir p j) = 2 * h := by rw [inner_add_right, he i hi, he j hj]; ring
  have h2 := real_inner_le_norm m (dir p i + dir p j)
  rw [h1, hm, one_mul] at h2
  have h3 := norm_add_sq_real (dir p i) (dir p j)
  rw [norm_dir hp, norm_dir hp] at h3
  unfold dot
  nlinarith

/-- One transfer costs at most `.295 (.63 + .2062)`. -/
theorem transfer_le {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {i j k : Fin n} (h : IsF T i j k) (l₁ l₂ l₃ : Lab) :
    Tf 0.295 l₁ l₂ l₃ (lift p j) (lift p k) (dot p j k) ≤ 0.295 * 0.8362 := by
  have a := adm_of_face hp hT hU h
  have h1 := contact_le a.h₂ a.h₃ (by linarith [a.sum, a.h₁])
  have h2 := dot_ge hp hT h.2.2.2 (i := j) (j := k) (by simp) (by simp)
  have h3 := a.le₁
  cases l₁ <;> cases l₂ <;> cases l₃ <;> simp only [Tf] <;> linarith

theorem sum_third {n : ℕ} (T : SphereTri n) (j k : Fin n) {g : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, IsF T i j k → g i ≤ c) : (∑ i, if IsF T i j k then g i else 0) ≤ 2 * c := by
  by_cases hjk : j = k
  · rw [sum_eq_zero fun i _ => ite_eq_right fun hf => hf.2.1 hjk]; linarith
  rcases apex T hjk with h0 | ⟨x, y, -, hx, hy, hs⟩
  · rw [sum_eq_zero fun i _ => ite_eq_right (h0 i)]; linarith
  · rw [hs]; linarith [h x hx, h y hy]

theorem isF_swap {n : ℕ} {T : SphereTri n} {i j k : Fin n} : IsF T i k j ↔ IsF T i j k := by
  have : ∀ a b, IsF T i a b → IsF T i b a := fun a b h =>
    ⟨h.2.2.1, h.2.1.symm, h.1, by rw [Finset.pair_comm]; exact h.2.2.2⟩
  exact ⟨this _ _, this _ _⟩

/-- Ordered faces at `i` whose next corner is in `S`. -/
theorem count_next {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then (if j ∈ S then (1:ℝ) else 0) else 0)
      ≤ 2 * (S.erase i).card := by
  have : ∀ j, (∑ k, if IsF T i j k then (if j ∈ S then (1:ℝ) else 0) else 0) ≤
      if j ∈ S.erase i then 2 else 0 := by
    intro j
    by_cases hj : j ∈ S.erase i
    · rw [ite_eq_left hj]
      have := sum_third T i j (g := fun _ => if j ∈ S then (1:ℝ) else 0) (c := 1) (by norm_num)
        (fun _ _ => by split_ifs <;> norm_num)
      simp only [← isF_rot (i := i)] at this ⊢
      simpa only [isF_rot, mul_one] using this
    · rw [ite_eq_right hj]
      refine le_of_eq (sum_eq_zero fun k _ => ?_)
      by_cases hf : IsF T i j k
      · rw [ite_eq_left hf, ite_eq_right]
        exact fun h => hj (mem_erase.2 ⟨hf.1.symm, h⟩)
      · rw [ite_eq_right hf]
  refine (sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem count_prev {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then (if k ∈ S then (1:ℝ) else 0) else 0)
      ≤ 2 * (S.erase i).card := by
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (count_next T S i)
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by simp only [isF_swap]

theorem count_both {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then (if j ∈ S ∧ k ∈ S then (1:ℝ) else 0) else 0)
      ≤ S.offDiag.card := by
  rw [← sum_product' univ univ (fun j k => if IsF T i j k then
    (if j ∈ S ∧ k ∈ S then (1:ℝ) else 0) else 0), card_eq_sum_ones, Nat.cast_sum]
  rw [← sum_filter_add_sum_filter_not _ (fun x : Fin n × Fin n => x ∈ S.offDiag)]
  rw [sum_eq_zero (s := filter (fun x => ¬ x ∈ S.offDiag) _), add_zero]
  · refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans (le_of_eq ?_)
    · split_ifs <;> norm_num
    · simp only [Nat.cast_one]
      congr 1; ext x; simp
  · intro x hx
    simp only [mem_filter, mem_offDiag, not_and] at hx
    by_cases hf : IsF T i x.1 x.2
    · rw [ite_eq_left hf, ite_eq_right]
      exact fun h => hx.2 h.1 h.2 hf.2.1
    · rw [ite_eq_right hf]

/-- Sum of the prices at a vertex, over both orders. -/
theorem price_sum {n : ℕ} (T : SphereTri n) {S : Finset (Fin n)} (hS : S.card = 2) (i : Fin n) :
    (∑ j, ∑ k, if IsF T i j k then pr7 (labS S i) (labS S j) (labS S k) else 0) ≤
      if i ∈ S then 2 * (0.716 * (T.deg i : ℝ)) + 0.328 else 2 * (0.48 * (T.deg i : ℝ)) + 3.072 := by
  have h0 := count_at T i
  have h1 := count_next T S i
  have h2 := count_prev T S i
  have h3 := count_both T S i
  rw [offDiag_card, hS] at h3
  have lin : ∀ a b c : ℝ, (∑ j, ∑ k, if IsF T i j k then a + b * ((if j ∈ S then (1:ℝ) else 0) +
      (if k ∈ S then (1:ℝ) else 0)) + c * (if j ∈ S ∧ k ∈ S then (1:ℝ) else 0) else 0) =
      a * (∑ j, ∑ k, if IsF T i j k then (1 : ℝ) else 0) +
      b * ((∑ j, ∑ k, if IsF T i j k then (if j ∈ S then (1:ℝ) else 0) else 0) +
        (∑ j, ∑ k, if IsF T i j k then (if k ∈ S then (1:ℝ) else 0) else 0)) +
      c * (∑ j, ∑ k, if IsF T i j k then (if j ∈ S ∧ k ∈ S then (1:ℝ) else 0) else 0) := by
    intro a b c
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases hf : IsF T i j k <;> simp only [hf, ite_true, ite_false] <;> ring
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    rw [card_erase_of_mem hi, hS] at h1 h2
    refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
      ((lin 0.716 0.082 0).trans_le ?_)
    · by_cases hf : IsF T i j k
      · simp only [hf, ite_true, labS, hi]
        by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
          simp only [hj, hk, ite_true, ite_false, pr7, and_true, and_false] <;> norm_num
      · simp only [hf, ite_false]; exact le_rfl
    · rw [h0]; norm_num at h1 h2 ⊢; linarith
  · rw [ite_eq_right hi]
    rw [erase_eq_of_notMem hi, hS] at h1 h2
    refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
      ((lin 0.48 0.283 0.404).trans_le ?_)
    · by_cases hf : IsF T i j k
      · simp only [hf, ite_true, labS, hi, ite_false]
        by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
          simp only [hj, hk, ite_true, ite_false, pr7, and_true, and_false] <;> norm_num
      · simp only [hf, ite_false]; exact le_rfl
    · rw [h0]; norm_num at h1 h2 h3 ⊢; linarith

/-- The transfers, over both orders of both sides of the single edge `v w`. -/
theorem transfer_sum {n : ℕ} {p : Fin n → V3} {T : SphereTri n} (hp : IsLocal p)
    (hT : IsHullTri p T) (hU : U p ≤ 0.26) {S : Finset (Fin n)} (hS : S.card = 2) :
    osum T (fun i j k => Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) ≤ 4 * (0.295 * 0.8362) := by
  have e : osum T (fun i j k => Tf 0.295 (labS S i) (labS S j) (labS S k)
      (lift p j) (lift p k) (dot p j k)) = ∑ j, ∑ k, ∑ i, if IsF T i j k then
        Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) else 0 := by
    unfold osum
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e, ← sum_product' univ univ (fun j k => ∑ i, if IsF T i j k then
        Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) else 0)]
  rw [← sum_filter_add_sum_filter_not _ (fun x : Fin n × Fin n => x ∈ S.offDiag)]
  rw [sum_eq_zero (s := filter (fun x => ¬ x ∈ S.offDiag) _), add_zero]
  · refine (sum_le_sum (g := fun _ => 2 * (0.295 * 0.8362 : ℝ)) fun x _ => ?_).trans ?_
    · exact sum_third T x.1 x.2 (by norm_num) fun i hi => transfer_le hp hT hU hi _ _ _
    · have : (filter (fun x : Fin n × Fin n => x ∈ S.offDiag) (univ ×ˢ univ)) = S.offDiag := by
        ext x; simp
      rw [this, sum_const, offDiag_card, hS]; norm_num
  · intro x hx
    simp only [mem_filter, mem_offDiag, not_and] at hx
    refine sum_eq_zero fun i _ => ?_
    by_cases hf : IsF T i x.1 x.2
    · rw [ite_eq_left hf]
      by_cases h1 : x.1 ∈ S
      · have h2 : x.2 ∉ S := fun h2 => hx.2 h1 h2 hf.2.1
        simp only [labS, h1, h2, ite_true, ite_false]; split_ifs <;> simp [Tf]
      · simp only [labS, h1, ite_false]; split_ifs <;> simp [Tf]
    · rw [ite_eq_right hf]

theorem noTwoSevens (hA : AstarBounds) (hP : PiBounds) (hTI : Ch2.TriangleIneq) (hS1 : S1)
    (hG : SuppAngle) : ∀ (p : Fin 13 → V3) (T : SphereTri 13), IsLocal p → IsHullTri p T →
    U p ≤ 0.26 → ∀ v w, T.deg v = 7 → T.deg w = 7 → v = w := by
  intro p T hp hT hU v w dv dw
  by_contra hvw
  set S : Finset (Fin 13) := {v, w} with hSdef
  have hS : S.card = 2 := card_pair hvw
  have hl : ∀ v, 0 ≤ lift p v := fun v => by have := hp.one_le v; unfold lift; linarith
  obtain ⟨A1, A2⟩ := id hA
  obtain ⟨P1, P2⟩ := id hP
  have h1 := osum_nonneg_of_cyc T (fun i j k =>
    (W7 (labS S i) (lift p i) * (angAt p i j k - Astar) + 0)
      + (pr7 (labS S i) (labS S j) (labS S k) * lift p i
      + (-(Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k) * sgnAt p i j k)
      + Tf 0.295 (labS S i) (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))))
    (fun i j k hf => by
      have hn : ¬ (labS S i = .H ∧ labS S j = .H ∧ labS S k = .H) := by
        have key : ∀ x, labS S x = .H → x ∈ S := by
          intro x hx; by_contra hc; simp [labS, hc] at hx
        rintro ⟨a, b, c⟩
        have : ({i, j, k} : Finset (Fin 13)) ⊆ S := by
          intro x; simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl | rfl)
          exacts [key _ a, key _ b, key _ c]
        have := card_le_card this
        rw [T.card_face _ hf.2.2.2, hS] at this; omega
      have := s7 hA hP hTI hS1 hG hn (adm_of_face hp hT hU hf)
      unfold score7 cor7 at this
      unfold angAt sgnAt
      linarith)
  rw [osum_add, osum_vertex hT, osum_add, osum_add] at h1
  have h2 := edge_sum_nonneg hT
    (fun j k => Cf (labS S j) (labS S k) (lift p j) (lift p k) (dot p j k))
    (fun j k => Cf_nonneg _ _ _ _ _)
  have h3 := transfer_sum hp hT hU hS
  have hneg : ∀ g : Fin 13 → Fin 13 → Fin 13 → ℝ,
      osum T (fun i j k => -g i j k) = -osum T g := by
    intro g
    unfold osum
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp
  rw [hneg] at h1
  have h4 : osum T (fun i j k => pr7 (labS S i) (labS S j) (labS S k) * lift p i) ≤
      ∑ i, (if i ∈ S then 2 * (0.716 * (T.deg i : ℝ)) + 0.328 else 2 * (0.48 * (T.deg i : ℝ)) + 3.072)
        * lift p i := by
    unfold osum
    refine sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (price_sum T hS i) (hl i))
    simp only [sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have h5 : ∑ i, (2 * -(W7 (labS S i) (lift p i) * Y (T.deg i)) +
      (if i ∈ S then 2 * (0.716 * (T.deg i : ℝ)) + 0.328 else 2 * (0.48 * (T.deg i : ℝ)) + 3.072) * lift p i)
      ≤ ∑ i, (9.14 * lift p i - 2 * Y (T.deg i) - 0.92 * (if i ∈ S then Y (T.deg i) else 0)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hd : T.deg i = 7 := by
        simp only [hSdef, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      simp only [labS, hi, ite_true, W7, hd]
      unfold Y; push_cast
      have := mul_nonneg (hl i) (by linarith :
        (0:ℝ) ≤ 9.14 - (2 * (0.716 * 7) + 0.328) + 0.52 * (7 * Astar - 2 * Real.pi))
      linarith
    · simp only [labS, hi, ite_false, W7]
      unfold Y
      have hd : (0:ℝ) ≤ T.deg i := Nat.cast_nonneg _
      have := mul_nonneg hd (by linarith : (0:ℝ) ≤ 0.92 * Astar - 0.96)
      have := mul_nonneg (hl i) (by linarith :
        (0:ℝ) ≤ 9.14 - (2 * (0.48 * (T.deg i : ℝ)) + 3.072) + 0.92 * (T.deg i * Astar - 2 * Real.pi))
      linarith
  have hY : ∑ i, Y (T.deg i) = 66 * Astar - 26 * Real.pi := by
    have := sum_deg T
    have hf := T.card_faces
    have hf' : (T.faces.card : ℝ) = 22 := by
      have : T.faces.card = 22 := by omega
      exact_mod_cast this
    unfold Y
    rw [sum_sub_distrib, ← sum_mul, this, hf']
    simp; ring
  have hZ : (∑ i, if i ∈ S then Y (T.deg i) else 0) = 2 * Y 7 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, hSdef, sum_pair hvw, dv, dw]; ring
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hY, hZ] at h5
  have hu : ∑ i, lift p i ≤ 0.26 := hU
  simp only [mul_zero, add_zero] at h1
  unfold Y at h5 h1; push_cast at h5
  linarith

end Ch4A
end KeplerHand
