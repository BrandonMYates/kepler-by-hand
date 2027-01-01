module

public import KeplerHand.Statements
public import KeplerHand.Contracts.Legendre

/-! Chapter 1 (Cover.tex), the harmonic bound: `S < 11.991` for fifteen or more neighbors.
The long rational numbers are the exact Legendre coefficients of the paper's polynomials. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand
namespace Harmonic

noncomputable def Q (t : ℝ) : ℝ :=
  (t + 0.854) ^ 2 * (t + 0.42) ^ 2 * (t + 0.164) ^ 2 * ((t - 1.142) ^ 2 + 0.259)
noncomputable def V (t : ℝ) : ℝ :=
  ((t + 0.865) ^ 2 + 0.002) * ((t + 0.44) ^ 2 + 0.13) * (t + 0.12) ^ 2 * ((t - 1.063) ^ 2 + 0.263)
noncomputable def pA (t : ℝ) : ℝ := (t - 0.5) * Q t
noncomputable def pG (t : ℝ) : ℝ := (t - 0.63) * Q t
noncomputable def pH (t : ℝ) : ℝ := (t - 0.707) * V t

lemma Q_nonneg (t : ℝ) : 0 ≤ Q t := by unfold Q; positivity
lemma V_nonneg (t : ℝ) : 0 ≤ V t := by unfold V; positivity

lemma l0 (t : ℝ) : legP 0 t = 1 := by simp [legP]
lemma l1 (t : ℝ) : legP 1 t = t := by simp [legP]
lemma l2 (t : ℝ) : legP 2 t = (-1/2)*t^0 + (3/2)*t^2 := by
  have h : legP 2 t = ((2 * ((0 : ℕ) : ℝ) + 3) * t * legP 1 t - (((0 : ℕ) : ℝ) + 1) * legP 0 t)
      / (((0 : ℕ) : ℝ) + 2) := rfl
  rw [h, l1, l0]; push_cast; ring
lemma l3 (t : ℝ) : legP 3 t = (-3/2)*t^1 + (5/2)*t^3 := by
  have h : legP 3 t = ((2 * ((1 : ℕ) : ℝ) + 3) * t * legP 2 t - (((1 : ℕ) : ℝ) + 1) * legP 1 t)
      / (((1 : ℕ) : ℝ) + 2) := rfl
  rw [h, l2, l1]; push_cast; ring
lemma l4 (t : ℝ) : legP 4 t = (3/8)*t^0 + (-15/4)*t^2 + (35/8)*t^4 := by
  have h : legP 4 t = ((2 * ((2 : ℕ) : ℝ) + 3) * t * legP 3 t - (((2 : ℕ) : ℝ) + 1) * legP 2 t)
      / (((2 : ℕ) : ℝ) + 2) := rfl
  rw [h, l3, l2]; push_cast; ring
lemma l5 (t : ℝ) : legP 5 t = (15/8)*t^1 + (-35/4)*t^3 + (63/8)*t^5 := by
  have h : legP 5 t = ((2 * ((3 : ℕ) : ℝ) + 3) * t * legP 4 t - (((3 : ℕ) : ℝ) + 1) * legP 3 t)
      / (((3 : ℕ) : ℝ) + 2) := rfl
  rw [h, l4, l3]; push_cast; ring
lemma l6 (t : ℝ) : legP 6 t = (-5/16)*t^0 + (105/16)*t^2 + (-315/16)*t^4 + (231/16)*t^6 := by
  have h : legP 6 t = ((2 * ((4 : ℕ) : ℝ) + 3) * t * legP 5 t - (((4 : ℕ) : ℝ) + 1) * legP 4 t)
      / (((4 : ℕ) : ℝ) + 2) := rfl
  rw [h, l5, l4]; push_cast; ring
lemma l7 (t : ℝ) : legP 7 t = (-35/16)*t^1 + (315/16)*t^3 + (-693/16)*t^5 + (429/16)*t^7 := by
  have h : legP 7 t = ((2 * ((5 : ℕ) : ℝ) + 3) * t * legP 6 t - (((5 : ℕ) : ℝ) + 1) * legP 5 t)
      / (((5 : ℕ) : ℝ) + 2) := rfl
  rw [h, l6, l5]; push_cast; ring
lemma l8 (t : ℝ) : legP 8 t = (35/128)*t^0 + (-315/32)*t^2 + (3465/64)*t^4 + (-3003/32)*t^6 + (6435/128)*t^8 := by
  have h : legP 8 t = ((2 * ((6 : ℕ) : ℝ) + 3) * t * legP 7 t - (((6 : ℕ) : ℝ) + 1) * legP 6 t)
      / (((6 : ℕ) : ℝ) + 2) := rfl
  rw [h, l7, l6]; push_cast; ring
lemma l9 (t : ℝ) : legP 9 t = (315/128)*t^1 + (-1155/32)*t^3 + (9009/64)*t^5 + (-6435/32)*t^7 + (12155/128)*t^9 := by
  have h : legP 9 t = ((2 * ((7 : ℕ) : ℝ) + 3) * t * legP 8 t - (((7 : ℕ) : ℝ) + 1) * legP 7 t)
      / (((7 : ℕ) : ℝ) + 2) := rfl
  rw [h, l8, l7]; push_cast; ring
lemma expA (t : ℝ) : pA t = (120997377210813677503/1230468750000000000000) * legP 0 t + (609831034543444677389/2255859375000000000000) * legP 1 t + (11708962067838932359/33837890625000000000) * legP 2 t + (1997139000182508629/6284179687500000000) * legP 3 t + (372977801505371/1955078125000000) * legP 4 t + (474969786923/6398437500000) * legP 5 t + (276569/1353515625) * legP 6 t + (81188/113953125) * legP 7 t + (1472/804375) * legP 8 t + (128/12155) * legP 9 t := by
  rw [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]; unfold pA Q; ring
lemma expG (t : ℝ) : pG t = (3126077566482786738289/61523437500000000000000) * legP 0 t + (120836462888176185149/751953125000000000000) * legP 1 t + (16237935887079141667/67675781250000000000) * legP 2 t + (12745540694567893/49095153808593750) * legP 3 t + (686518534473753/3910156250000000) * legP 4 t + (486984374183/6398437500000) * legP 5 t + (-504926/1353515625) * legP 6 t + (-81964/37984375) * legP 7 t + (-608/804375) * legP 8 t + (128/12155) * legP 9 t := by
  rw [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]; unfold pG Q; ring
lemma expH (t : ℝ) : pH t = (19237774158042435371/984375000000000000000) * legP 0 t + (3942085343294389811/41250000000000000000) * legP 1 t + (5787539359193607943/34650000000000000000) * legP 2 t + (37924177881867597/178750000000000000) * legP 3 t + (4048770663345491/25025000000000000) * legP 4 t + (390983403/5000000000) * legP 5 t + (16292663/21656250000) * legP 6 t + (115517/17531250) * legP 7 t + (272/804375) * legP 8 t + (128/12155) * legP 9 t := by
  rw [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]; unfold pH V; ring

lemma pH_le {t : ℝ} (h1 : 0.5 ≤ t) (h2 : t ≤ 0.686) : pH t ≤ (t - 0.686) * Q t := by
  obtain ⟨y, rfl⟩ : ∃ y, t = 0.5 + y := ⟨t - 0.5, by ring⟩
  have hy : 0 ≤ y := by linarith
  have hy2 : y ≤ 1/5 := by linarith
  have e : (0.5 + y - 0.686) * Q (0.5 + y) - pH (0.5 + y) =
      (143883433415916730653/78125000000000000000000) + (52479938621269721851/1562500000000000000000) * y + (13772871242873903901/62500000000000000000) * y^2 + y^3 * ((15418206745561727/31250000000000000)*y^0 + (40908427111319/1000000000000000)*y^1 + (-239580058697/200000000000)*y^2 + (-763262761/500000000)*y^3 + (-355841/500000)*y^4 + (-111/1000)*y^5) := by
    unfold pH Q V; ring
  have p2 : y^2 ≤ (1/5)^2 := pow_le_pow_left₀ hy hy2 2
  have p3 : y^3 ≤ (1/5)^3 := pow_le_pow_left₀ hy hy2 3
  have p4 : y^4 ≤ (1/5)^4 := pow_le_pow_left₀ hy hy2 4
  have p5 : y^5 ≤ (1/5)^5 := pow_le_pow_left₀ hy hy2 5
  have hb : 0 ≤ (15418206745561727/31250000000000000)*y^0 + (40908427111319/1000000000000000)*y^1 + (-239580058697/200000000000)*y^2 + (-763262761/500000000)*y^3 + (-355841/500000)*y^4 + (-111/1000)*y^5 := by norm_num at p2 p3 p4 p5 ⊢; linarith
  have : 0 ≤ (0.5 + y - 0.686) * Q (0.5 + y) - pH (0.5 + y) := by rw [e]; positivity
  linarith

/-- `K_{ij} ≤ 0` for distinct indices. -/
lemma K_nonpos {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : t ≤ 0.5 + 0.13 * (a + b) - 0.074 * a * b) :
    (1 - a) * (1 - b) * pA t + ((1 - a) * b + a * (1 - b)) * pG t + a * b * pH t ≤ 0 := by
  have ca : 0 ≤ 1 - a := by linarith
  have cb : 0 ≤ 1 - b := by linarith
  have c1 := mul_nonneg ca cb
  have c2 := mul_nonneg ca hb
  have c3 := mul_nonneg ha cb
  have c4 := mul_nonneg ha hb
  rcases le_total t 0.5 with h | h
  · have hA : pA t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Q_nonneg t)
    have hG : pG t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Q_nonneg t)
    have hH : pH t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (V_nonneg t)
    have := mul_nonpos_of_nonneg_of_nonpos c1 hA
    have := mul_nonpos_of_nonneg_of_nonpos (add_nonneg c2 c3) hG
    have := mul_nonpos_of_nonneg_of_nonpos c4 hH
    linarith
  · have h6 : t ≤ 0.686 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left (pH_le h h6) c4
    have h8 : (t - (0.5 + 0.13 * (a + b) - 0.074 * a * b)) * Q t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Q_nonneg t)
    have e : (1 - a) * (1 - b) * pA t + ((1 - a) * b + a * (1 - b)) * pG t
        + a * b * ((t - 0.686) * Q t) = (t - (0.5 + 0.13 * (a + b) - 0.074 * a * b)) * Q t := by
      unfold pA pG; ring
    linarith

/-- The contact formula with `x = 1 + .26 a`, `y = 1 + .26 b`. -/
lemma dot_le {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : 1 ≤ (1 + 0.26 * a) ^ 2 + (1 + 0.26 * b) ^ 2 - 2 * ((1 + 0.26 * a) * (1 + 0.26 * b) * t)) :
    t ≤ 0.5 + 0.13 * (a + b) - 0.074 * a * b := by
  have hx : 0 < (1 + 0.26 * a) * (1 + 0.26 * b) := by positivity
  have hab := mul_nonneg ha hb
  have k : 0 ≤ 0.26 ^ 2 * (3 + 0.26 * a + 0.26 * b)
      - 2 * 0.074 * ((1 + 0.26 * a) * (1 + 0.26 * b)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb')]
  have k2 := mul_nonneg hab k
  refine le_of_mul_le_mul_left ?_ hx
  nlinarith

variable {n : ℕ}

/-- One mode `j ≥ 1` is nonnegative, by completing the square in the two weight vectors. -/
lemma mode (hL : LegendrePSD) {j : ℕ} (hj : j ≤ 9) (v : Fin n → V3) (hv : ∀ i, ‖v i‖ = 1)
    (l a : Fin n → ℝ) (α γ η : ℝ) (hα : 0 < α) (hη : γ ^ 2 / α ≤ η) :
    0 ≤ ∑ i, ∑ k, (l i * l k * α + (l i * a k + a i * l k) * γ + a i * a k * η)
      * legP j (inner ℝ (v i) (v k)) := by
  have h1 := mul_nonneg hα.le (hL j n v (fun i => l i + γ / α * a i) hj hv)
  have h2 := mul_nonneg (sub_nonneg.2 hη) (hL j n v a hj hv)
  refine (add_nonneg h1 h2).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-- The paper's `K_{ij}`. -/
noncomputable def K (l a : Fin n → ℝ) (v : Fin n → V3) (i k : Fin n) : ℝ :=
  l i * l k * pA (inner ℝ (v i) (v k)) + (l i * a k + a i * l k) * pG (inner ℝ (v i) (v k))
    + a i * a k * pH (inner ℝ (v i) (v k))

lemma sum_K_ge (hL : LegendrePSD) (v : Fin n → V3) (hv : ∀ i, ‖v i‖ = 1) (l a : Fin n → ℝ) :
    (120997377210813677503/1230468750000000000000) * (∑ i, l i) ^ 2 + 2 * (3126077566482786738289/61523437500000000000000) * ((∑ i, l i) * ∑ i, a i)
      + (19237774158042435371/984375000000000000000) * (∑ i, a i) ^ 2 ≤ ∑ i, ∑ k, K l a v i k := by
  have m1 := mode hL (show 1 ≤ 9 by norm_num) v hv l a (609831034543444677389/2255859375000000000000) (120836462888176185149/751953125000000000000) (3942085343294389811/41250000000000000000)
    (by norm_num) (by norm_num)
  have m2 := mode hL (show 2 ≤ 9 by norm_num) v hv l a (11708962067838932359/33837890625000000000) (16237935887079141667/67675781250000000000) (5787539359193607943/34650000000000000000)
    (by norm_num) (by norm_num)
  have m3 := mode hL (show 3 ≤ 9 by norm_num) v hv l a (1997139000182508629/6284179687500000000) (12745540694567893/49095153808593750) (37924177881867597/178750000000000000)
    (by norm_num) (by norm_num)
  have m4 := mode hL (show 4 ≤ 9 by norm_num) v hv l a (372977801505371/1955078125000000) (686518534473753/3910156250000000) (4048770663345491/25025000000000000)
    (by norm_num) (by norm_num)
  have m5 := mode hL (show 5 ≤ 9 by norm_num) v hv l a (474969786923/6398437500000) (486984374183/6398437500000) (390983403/5000000000)
    (by norm_num) (by norm_num)
  have m6 := mode hL (show 6 ≤ 9 by norm_num) v hv l a (276569/1353515625) (-504926/1353515625) (16292663/21656250000)
    (by norm_num) (by norm_num)
  have m7 := mode hL (show 7 ≤ 9 by norm_num) v hv l a (81188/113953125) (-81964/37984375) (115517/17531250)
    (by norm_num) (by norm_num)
  have m8 := mode hL (show 8 ≤ 9 by norm_num) v hv l a (1472/804375) (-608/804375) (272/804375)
    (by norm_num) (by norm_num)
  have m9 := mode hL (show 9 ≤ 9 by norm_num) v hv l a (128/12155) (128/12155) (128/12155)
    (by norm_num) (by norm_num)
  have m0 : ∑ i, ∑ k, (l i * l k * (120997377210813677503/1230468750000000000000) + (l i * a k + a i * l k) * (3126077566482786738289/61523437500000000000000)
      + a i * a k * (19237774158042435371/984375000000000000000)) = (120997377210813677503/1230468750000000000000) * (∑ i, l i) ^ 2 + 2 * (3126077566482786738289/61523437500000000000000) * ((∑ i, l i) * ∑ i, a i)
      + (19237774158042435371/984375000000000000000) * (∑ i, a i) ^ 2 := by
    have e1 : ∑ i, ∑ k, l i * l k = (∑ i, l i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ k, l i * a k = (∑ i, l i) * ∑ i, a i := by rw [Finset.sum_mul_sum]
    have e3 : ∑ i, ∑ k, a i * l k = (∑ i, l i) * ∑ i, a i := by rw [mul_comm, Finset.sum_mul_sum]
    have e4 : ∑ i, ∑ k, a i * a k = (∑ i, a i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, e1, e2, e3, e4]
    ring
  rw [← m0]
  have s := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (m1) m2) m3) m4) m5) m6) m7) m8) m9
  rw [← sub_nonneg]
  refine s.trans_eq ?_
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [K, expA, expG, expH, l0]
  ring

lemma A1 : pA 1 = (25601273242232614119/19531250000000000000) := by unfold pA Q; norm_num
lemma G1 : pG 1 = (947247109962606722403/976562500000000000000) := by unfold pG Q; norm_num
lemma H1 : pH 1 = (2939440145290534473/3906250000000000000) := by unfold pH V; norm_num

lemma final {S N M : ℝ} (hS : 11.991 ≤ S) (hN : 15 ≤ N) (hM : 0 ≤ M)
    (h : (120997377210813677503/1230468750000000000000) * S ^ 2 + 2 * (3126077566482786738289/61523437500000000000000) * (S * (N - S)) + (19237774158042435371/984375000000000000000) * (N - S) ^ 2
      ≤ pA 1 * (S - M) + pG 1 * (2 * M) + pH 1 * (N - S - M)) : False := by
  rw [A1, G1, H1] at h
  obtain ⟨s, rfl⟩ : ∃ s, S = 11.991 + s := ⟨S - 11.991, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = 15 + m := ⟨N - 15, by ring⟩
  have hs : 0 ≤ s := by linarith
  have hm : 0 ≤ m := by linarith
  have h1 := mul_nonneg hs hs
  have h2 := mul_nonneg hs hm
  have h3 := mul_nonneg hm hm
  ring_nf at h h1 h2 h3
  linarith

end Harmonic

open Harmonic in
/-- Chapter 1: `S = n - U / .26 < 11.991` for `n ≥ 15`. -/
theorem harmonicBound (hL : LegendrePSD) : HarmonicBound := by
  intro n p hn hp
  by_contra hcon
  rw [not_lt] at hcon
  set a : Fin n → ℝ := fun i => lift p i / 0.26 with ha
  set l : Fin n → ℝ := fun i => 1 - a i with hl
  have a0 : ∀ i, 0 ≤ a i := fun i => by
    have := hp.one_le i
    simp only [ha, lift]; exact div_nonneg (by linarith) (by norm_num)
  have a1 : ∀ i, a i ≤ 1 := fun i => by
    have := hp.le i
    simp only [ha, lift]; rw [div_le_one (by norm_num)]; linarith
  have hnorm : ∀ i, ‖p i‖ = 1 + 0.26 * a i := fun i => by simp only [ha, lift]; ring
  have hpos : ∀ i, 0 < ‖p i‖ := fun i => by linarith [hp.one_le i]
  have hv : ∀ i, ‖dir p i‖ = 1 := fun i => by
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have hT : ∑ i, a i = U p / 0.26 := by rw [U, Finset.sum_div]
  have hS : ∑ i, l i = n - U p / 0.26 := by simp [hl, Finset.sum_sub_distrib, hT]
  have hoff : ∀ i k, i ≠ k → K l a (dir p) i k ≤ 0 := fun i k hik => by
    refine K_nonpos (a0 i) (a1 i) (a0 k) (a1 k) (dot_le (a0 i) (a1 i) (a0 k) (a1 k) ?_)
    have hd := hp.sep i k hik
    have e1 := norm_sub_sq_real (p i) (p k)
    rw [← dist_eq_norm] at e1
    have e2 : inner ℝ (dir p i) (dir p k) = ‖p i‖⁻¹ * (‖p k‖⁻¹ * inner ℝ (p i) (p k)) := by
      rw [dir, dir, real_inner_smul_left, real_inner_smul_right]
    have e3 : ‖p i‖ * ‖p k‖ * inner ℝ (dir p i) (dir p k) = inner ℝ (p i) (p k) := by
      rw [e2]; have := (hpos i).ne'; have := (hpos k).ne'; field_simp
    rw [← hnorm, ← hnorm, e3]
    nlinarith
  have hdiag : ∀ i, K l a (dir p) i i =
      pA 1 * (l i - a i * l i) + pG 1 * (2 * (a i * l i)) + pH 1 * (a i - a i * l i) := fun i => by
    rw [K, real_inner_self_eq_norm_sq, hv]; simp only [hl]; ring_nf
  have hup : ∑ i, ∑ k, K l a (dir p) i k ≤ ∑ i, K l a (dir p) i i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have := Finset.sum_nonpos (s := Finset.univ.erase i) (f := fun k => K l a (dir p) i k)
      fun k hk => hoff i k (Finset.ne_of_mem_erase hk).symm
    linarith
  have hlow := sum_K_ge hL (dir p) hv l a
  have hM : 0 ≤ ∑ i, a i * l i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (a0 i) (by simp only [hl]; linarith [a1 i])
  have key := hlow.trans hup
  simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at key
  have hTS : ∑ i, a i = n - ∑ i, l i := by rw [hS, hT]; ring
  rw [hTS] at key
  exact final (S := ∑ i, l i) (N := n) (by rw [hS]; exact hcon) (by exact_mod_cast hn) hM key

end KeplerHand
