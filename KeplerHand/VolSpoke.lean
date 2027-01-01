module

public import KeplerHand.Contracts.VolSpoke
public import KeplerHand.VolSpoke.Move
public import KeplerHand.VolSpoke.Flat
public import KeplerHand.VolSpoke.Chord
public import KeplerHand.VolSpoke.Slope
public import KeplerHand.VolSpoke.Ends

/-! Lemma "Shortening the spokes" of Chapter 23, assembled from the pieces in `VolSpoke/`. -/

@[expose] public section

namespace KeplerHand
namespace VolSpoke
open Vol

theorem force : Force := force_of wPos tetWEq

/-- `Φ` with the actual constants and marks -/
noncomputable abbrev Ph (ηx x p q a b z : ℝ) : ℝ :=
  Phi al ph₁ ph₂ (10/13) (13/10) x p q a b z (mm * max (x - 2.52) 0 + ηx) (mm * max (q - 2.52) 0)
    (mm * max (a - 2.52) 0) (mm * max (z - 2.52) 0)

lemma mm_pos : 0 < mm := by have := constants.2.1; linarith

lemma sq8 {y : ℝ} (h2 : 2 ≤ y) (h : y ^ 2 ≤ 8) : y < 2.8285 := by nlinarith

lemma mark_nonneg (y : ℝ) : 0 ≤ mm * max (y - 2.52) 0 :=
  mul_nonneg mm_pos.le (le_max_right _ _)

lemma mark_le {y t : ℝ} (h : y ≤ t) (ht : 2.52 ≤ t) :
    mm * max (y - 2.52) 0 ≤ 0.124457 * (t - 2.52) := by
  have h1 : max (y - 2.52) 0 ≤ t - 2.52 := max_le (by linarith) (by linarith)
  exact mul_le_mul constants.2.2.le h1 (le_max_right _ _) (by norm_num)

lemma mark_le' (y : ℝ) : mm * max (y - 2.52) 0 ≤ 0.124457 * max (y - 2.52) 0 :=
  mul_le_mul_of_nonneg_right constants.2.2.le (le_max_right _ _)

lemma mark_zero {y : ℝ} (h : y ≤ 2.52) : mm * max (y - 2.52) 0 = 0 := by
  rw [max_eq_right (by linarith), mul_zero]

/-- One spoke, from the two ends of `Φ`. -/
theorem core {ηx ηb x p q a b z p₁ : ℝ} (hok : Ok x q a b z) (h1 : 2.4 < p₁) (h1' : p₁ < 2.47)
    (hp : 2 ≤ p) (hpp : p ≤ p₁) (hηx : 0 ≤ ηx) (hηb : 0 ≤ ηb)
    (hm : mm * max (x - 2.52) 0 + ηx ≤ 0.0664) (hr : p ^ 2 + b ^ 2 ≤ x ^ 2 + 8)
    (h2 : 0 ≤ Ph ηx x 2 q a b z)
    (hK : 0 ≤ 4 * (p₁ - p) * Ph ηx x 2 q a b z
      + (p - 2) * (2 * Ph ηx x 2 q a b z + p₁ * Ph ηx x p₁ q a b z)) :
    FF ηx ηb x 2 q a b z ≤ FF ηx ηb x p q a b z := by
  have hx0 : 0 < x := by linarith [hok.1.1]
  have hd : 0 < p₁ - 2 := by linarith
  have mle : ∀ y : ℝ, 2 ≤ y ∧ y ^ 2 < 8 → mm * max (y - 2.52) 0 ≤ 0.0664 := fun y hy =>
    (mark_le (sq8 hy.1 hy.2.le).le (by norm_num)).trans (by norm_num)
  set A := Ph ηx x 2 q a b z with hA
  set B := Ph ηx x p₁ q a b z with hB
  refine stretch (F := fun s => FF ηx ηb x s q a b z) (W := fun s => tetW x s q a b z)
    (k₀ := 2 * A) (k₁ := (p₁ * B - 2 * A) / (p₁ - 2)) hp ?_ ?_ (by linarith) ?_
  · intro s hs hs'
    have s8 : s ^ 2 < 8 := by nlinarith
    refine ⟨?_, ?_⟩
    · show 0 < tetW x s q a b z
      rw [tetWEq _ _ _ _ _ _ hx0]
      exact Real.sqrt_pos.2 (wPos _ _ _ _ _ _ hok hs s8)
    · obtain ⟨F', h, h'⟩ := force constants.1 mm_pos ηx ηb x s q a b z hok hs (by linarith) hηx hηb
      refine ⟨F', h, le_trans ?_ h'⟩
      have hc := chord al ph₁ ph₂ constants.1 p₁ x s q a b z (mm * max (x - 2.52) 0 + ηx)
        (mm * max (q - 2.52) 0) (mm * max (a - 2.52) 0) (mm * max (z - 2.52) 0) h1 h1' hs
        (hs'.trans hpp) hok.1.1 hok.2.1.1 hok.2.2.1.1 hok.2.2.2.1.1 hok.2.2.2.2.1
        hok.1.2.le hok.2.1.2.le hok.2.2.1.2.le hok.2.2.2.1.2.le hok.2.2.2.2.2.le
        (add_nonneg (mark_nonneg _) hηx) (mark_nonneg _) (mark_nonneg _) (mark_nonneg _)
        hm (mle _ hok.2.1) (mle _ hok.2.2.1) (mle _ hok.2.2.2.2)
      have e : 2 * A + (p₁ * B - 2 * A) / (p₁ - 2) * (s - 2)
          = ((p₁ - s) * (2 * A) + (s - 2) * (p₁ * B)) / (p₁ - 2) := by
        field_simp; ring
      rw [e, div_le_iff₀ hd, mul_comm _ (p₁ - 2)]
      exact hc
  · intro s hs hs'
    show tetW x _ q a b z ≤ tetW x _ q a b z
    rw [tetWEq _ _ _ _ _ _ hx0, tetWEq _ _ _ _ _ _ hx0]
    exact Real.sqrt_le_sqrt (reflect x q a b z p (1 + p / 2) s hok rfl hs (by linarith)
      (by nlinarith) hr)
  · have e : 2 * A + (2 * A + (p₁ * B - 2 * A) / (p₁ - 2) * (p - 2))
        = (4 * (p₁ - p) * A + (p - 2) * (2 * A + p₁ * B)) / (p₁ - 2) := by
      field_simp; ring
    rw [e]
    exact div_nonneg hK hd.le

/-- The general range. -/
theorem moveGeneral {ηx ηb x p q a b z : ℝ} (hηx : 0 ≤ ηx) (hηx' : ηx ≤ 0.05)
    (hmk : 0 < ηx → x ≤ 2.651) (hηb : 0 ≤ ηb) (hx : 2.463 ≤ x) (hx8 : x ^ 2 < 8)
    (hp : 2 ≤ p) (hp' : p ≤ 2.464) (hq : 2 ≤ q) (hq' : q ≤ 2.464) (ha : 2 ≤ a) (ha' : a ≤ 2.726)
    (hb : 2 ≤ b) (hb' : b ≤ 2.726) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8) :
    FF ηx ηb x 2 q a b z ≤ FF ηx ηb x p q a b z := by
  have hok : Ok x q a b z := ⟨⟨by linarith, hx8⟩, ⟨hq, by nlinarith⟩, ⟨ha, by nlinarith⟩,
    ⟨hb, by nlinarith⟩, ⟨hz, hz8⟩⟩
  have hx3 := sq8 (by linarith) hx8.le
  have hz3 := sq8 hz hz8.le
  have hm1 : mm * max (x - 2.52) 0 + ηx ≤ 0.0664 := by
    rcases hηx.eq_or_lt with h | h
    · have := mark_le hx3.le (by norm_num); rw [← h]; norm_num at this ⊢; linarith
    · have := mark_le (hmk h) (by norm_num); norm_num at this ⊢; linarith
  have hm2 : 2.651 < x → mm * max (x - 2.52) 0 + ηx ≤ 0.0385 := by
    intro h
    have h0 : ηx = 0 := by
      rcases hηx.eq_or_lt with h' | h'
      · exact h'.symm
      · linarith [hmk h']
    have := mark_le hx3.le (by norm_num); rw [h0]; norm_num at this ⊢; linarith
  have hma : mm * max (a - 2.52) 0 ≤ 0.026 :=
    (mark_le ha' (by norm_num)).trans (by norm_num)
  have hmz : mm * max (z - 2.52) 0 ≤ 0.0385 :=
    (mark_le hz3.le (by norm_num)).trans (by norm_num)
  have hq0 : mm * max (q - 2.52) 0 = 0 := mark_zero (by linarith)
  have hx0 := add_nonneg (mark_nonneg x) hηx
  obtain ⟨s1, s2⟩ := slopeGeneral al ph₁ ph₂ constants.1 x q a b z _ _ _ hx hx8.le hq hq' ha ha'
    hb hb' hz hz8.le hx0 hm1 (mark_nonneg a) hma (mark_nonneg z) hmz
  obtain ⟨e1, e2⟩ := endsGeneral al ph₁ ph₂ constants.1 x q a z _ _ _ hx hx8.le hq hq' ha ha'
    hz hz8.le hx0 hm1 hm2 (mark_nonneg a) (mark_le' a) (mark_nonneg z) (mark_le' z)
  have hb0 : 0 ≤ b ^ 2 - 4 := by nlinarith
  have k1 : 0 ≤ Ph ηx x 2 q a b z := by unfold Ph; rw [hq0]; linarith
  have k2 : 0 ≤ 2 * Ph ηx x 2 q a b z + 2.464 * Ph ηx x 2.464 q a b z := by
    unfold Ph; rw [hq0]; linarith
  exact core hok (by norm_num) (by norm_num) hp hp' hηx hηb hm1 (by nlinarith) k1
    (add_nonneg (mul_nonneg (by linarith) k1) (mul_nonneg (by linarith) k2))

/-- The last range. -/
theorem moveLast {ηx x p q : ℝ} (hηx : 0 ≤ ηx) (hηx' : ηx ≤ 0.05)
    (hx : 2.463 ≤ x) (hx' : x ≤ 2.651) (hp : 2 ≤ p) (hp' : p ≤ 2.422)
    (hq : 2.463 ≤ q) (hq' : q ≤ 2.726) :
    FF ηx 0 x 2 q 2 2 2 ≤ FF ηx 0 x p q 2 2 2 := by
  have hok : Ok x q 2 2 2 := ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩,
    by norm_num, by norm_num, by norm_num⟩
  have hm1 : mm * max (x - 2.52) 0 + ηx ≤ 0.0664 := by
    have := mark_le hx' (by norm_num); norm_num at this ⊢; linarith
  have hmq : mm * max (q - 2.52) 0 ≤ 0.026 :=
    (mark_le hq' (by norm_num)).trans (by norm_num)
  have h20 : mm * max ((2 : ℝ) - 2.52) 0 = 0 := mark_zero (by norm_num)
  obtain ⟨e1, e2⟩ := endsLast al ph₁ ph₂ constants.1 x q _ _ hx hx' hq hq'
    (add_nonneg (mark_nonneg x) hηx) hm1 (mark_nonneg q) hmq
  have k1 : 0 ≤ Ph ηx x 2 q 2 2 2 := by unfold Ph; rw [h20]; exact e1.le
  have k2 : 0 ≤ 2 * Ph ηx x 2 q 2 2 2 + 2.422 * Ph ηx x 2.422 q 2 2 2 := by
    unfold Ph; rw [h20]; exact e2
  exact core hok (by norm_num) (by norm_num) hp hp' hηx le_rfl hm1 (by nlinarith) k1
    (add_nonneg (mul_nonneg (by linarith) k1) (mul_nonneg (by linarith) k2))

/-- The short range. -/
theorem moveShort {x p q a b z : ℝ} (hx' : x ≤ 2.464) (hp : 2 ≤ p) (hp' : p ≤ x)
    (hq : 2 ≤ q) (hq' : q ≤ 2.464) (ha : 2 ≤ a) (ha' : a ≤ 2.464)
    (hb : 2 ≤ b) (hb' : b ≤ 2.464) (hz : 2 ≤ z) (hz' : z ≤ 2.464) :
    FF 0 0 x 2 q a b z ≤ FF 0 0 x p q a b z := by
  have hx : 2 ≤ x := hp.trans hp'
  have hok : Ok x q a b z := ⟨⟨hx, by nlinarith⟩, ⟨hq, by nlinarith⟩, ⟨ha, by nlinarith⟩,
    ⟨hb, by nlinarith⟩, ⟨hz, by nlinarith⟩⟩
  have m0 : ∀ y : ℝ, y ≤ 2.464 → mm * max (y - 2.52) 0 = 0 := fun y h => mark_zero (by linarith)
  obtain ⟨s1, s2⟩ := slopeShort al ph₁ ph₂ constants.1 x q a b z hx hx' hq hq' ha ha' hb hb' hz hz'
  obtain ⟨e1, e2⟩ := endsShort al ph₁ ph₂ constants.1 x q a z hx hx' hq hq' ha ha' hz hz'
  have hb0 : 0 ≤ b ^ 2 - 4 := by nlinarith
  have k1 : 0.15 ≤ Ph 0 x 2 q a b z := by
    unfold Ph; rw [m0 x hx', m0 q hq', m0 a ha', m0 z hz', add_zero]; linarith
  have k2 : 4.464 * (-0.10 + 0.136 * (x ^ 2 - 4) / (2.464 ^ 2 - 4)) ≤
      2 * Ph 0 x 2 q a b z + 2.464 * Ph 0 x 2.464 q a b z := by
    unfold Ph; rw [m0 x hx', m0 q hq', m0 a ha', m0 z hz', add_zero]; linarith
  have k3 : -0.4464 + 1.17 * (p - 2) ≤
      2 * Ph 0 x 2 q a b z + 2.464 * Ph 0 x 2.464 q a b z := by
    refine le_trans ?_ k2
    have : 4 * (p - 2) ≤ x ^ 2 - 4 := by nlinarith
    norm_num
    linarith
  refine core hok (by norm_num) (by norm_num) hp (hp'.trans hx') le_rfl le_rfl
    (by rw [m0 x hx']; norm_num) (by nlinarith) (by linarith) ?_
  have t1 : 4 * (2.464 - p) * 0.15 ≤ 4 * (2.464 - p) * Ph 0 x 2 q a b z :=
    mul_le_mul_of_nonneg_left k1 (by linarith)
  have t2 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ p - 2)
  nlinarith [sq_nonneg (p - 2 - 0.447)]

lemma FF_zero (ηx x p q a b z : ℝ) : FF ηx 0 x p q a b z = tetG x p q a b z + ηx * dih x p q a b z := by
  unfold FF; ring

/-- `B ↔ D` -/
lemma FF_swap {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (ηx p q a b : ℝ) :
    FF ηx 0 x p q a b z = FF ηx 0 x a b p q z := by
  rw [FF_zero, FF_zero, tetG_swap hx hz, dih_swap x p q a b z]
/-- `A ↔ C` -/
lemma FF_flip {x p q a b z : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (ηx : ℝ) : FF ηx 0 x p q a b z = FF ηx 0 x q p b a z := by
  rw [FF_zero, FF_zero, tetG_flip hx hp hq ha hb, dih_flip x p q a b z hx.ne']

/-- All four spokes, given a move that shortens the first one in a range symmetric in the spokes. -/
theorem fourSpokes {ηx x z t : ℝ} (hx : 2 ≤ x) (hz : 2 ≤ z) (ht : 2 ≤ t)
    (mv : ∀ p q a b : ℝ, 2 ≤ p → p ≤ t → 2 ≤ q → q ≤ t → 2 ≤ a → a ≤ t → 2 ≤ b → b ≤ t →
      FF ηx 0 x 2 q a b z ≤ FF ηx 0 x p q a b z)
    {p q a b : ℝ} (hp : 2 ≤ p) (hp' : p ≤ t) (hq : 2 ≤ q) (hq' : q ≤ t) (ha : 2 ≤ a) (ha' : a ≤ t)
    (hb : 2 ≤ b) (hb' : b ≤ t) : FF ηx 0 x 2 2 2 2 z ≤ FF ηx 0 x p q a b z := by
  have x0 : 0 < x := by linarith
  have z0 : 0 < z := by linarith
  have q0 : 0 < q := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have two : (0 : ℝ) < 2 := by norm_num
  have h1 := mv p q a b hp hp' hq hq' ha ha' hb hb'
  have h2 := mv q 2 b a hq hq' le_rfl ht hb hb' ha ha'
  rw [← FF_flip x0 two two a0 b0, ← FF_flip x0 two q0 a0 b0] at h2
  have h3 := mv a b 2 2 ha ha' hb hb' le_rfl ht le_rfl ht
  rw [← FF_swap x0 z0 ηx 2 2 2 b, ← FF_swap x0 z0 ηx 2 2 a b] at h3
  have h4 := mv b 2 2 2 hb hb' le_rfl ht le_rfl ht le_rfl ht
  rw [← FF_swap x0 z0 ηx 2 2 b 2, ← FF_flip x0 two two two b0] at h4
  exact h4.trans (h3.trans (h2.trans h1))

/-! ### Which edges can be long -/

/-- Cauchy-Schwarz for the components of `v`, `w` perpendicular to `u`. -/
lemma perp_cs {u v w : V3} {s α β γ : ℝ} (hs : 0 < s) (huu : inner ℝ u u = s) (hvv : inner ℝ v v = s)
    (hww : inner ℝ w w = s) (huv : inner ℝ u v = -α) (huw : inner ℝ u w = -β)
    (hvw : inner ℝ v w = -γ) : (s * γ + α * β) ^ 2 ≤ (s ^ 2 - α ^ 2) * (s ^ 2 - β ^ 2) := by
  have hvu : inner ℝ v u = -α := by rw [real_inner_comm, huv]
  have hwu : inner ℝ w u = -β := by rw [real_inner_comm, huw]
  have cs := real_inner_mul_inner_self_le (s • v + α • u) (s • w + β • u)
  have e1 : (inner ℝ (s • v + α • u) (s • w + β • u) : ℝ) = -s * (s * γ + α * β) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvu, huw, hvw]
    ring
  have e2 : (inner ℝ (s • v + α • u) (s • v + α • u) : ℝ) = s * (s ^ 2 - α ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, hvu, huv]
    ring
  have e3 : (inner ℝ (s • w + β • u) (s • w + β • u) : ℝ) = s * (s ^ 2 - β ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hww, hwu, huw]
    ring
  rw [e1, e2, e3] at cs
  have : 0 < s ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ this
  linarith

lemma face_scalar {s α β γ : ℝ} (hs : 0 < s) (hs2 : s < 2) (a0 : 0 < α) (b0 : 0 < β) (g0 : 0 < γ)
    (cs : (s * γ + α * β) ^ 2 ≤ (s ^ 2 - α ^ 2) * (s ^ 2 - β ^ 2))
    (na : 0 ≤ (α + s) / 2 - 1) (nb : 0 ≤ (β + s) / 2 - 1) :
    ((α + s) / 2 - 1) ^ 2 + ((β + s) / 2 - 1) ^ 2 ≤ 1 := by
  have h2 : 0 < s ^ 2 := by positivity
  have key : α ^ 2 + β ^ 2 ≤ s ^ 2 := by
    have h1 : 0 ≤ s ^ 2 * γ ^ 2 + 2 * (s * γ * (α * β)) := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    linarith
  have ha : ((α + s) / 2 - 1) * s ≤ α := by
    linarith [mul_pos (sub_pos.2 hs2) a0, mul_pos (sub_pos.2 hs2) hs]
  have hb : ((β + s) / 2 - 1) * s ≤ β := by
    linarith [mul_pos (sub_pos.2 hs2) b0, mul_pos (sub_pos.2 hs2) hs]
  have q1 := pow_le_pow_left₀ (mul_nonneg na hs.le) ha 2
  have q2 := pow_le_pow_left₀ (mul_nonneg nb hs.le) hb 2
  refine le_of_mul_le_mul_right ?_ h2
  linarith

/-- Two edges of a face with circumradius below `√2`. -/
lemma face_two {o A B C : V3} {c : ℝ} (hc : c < Real.sqrt 2) (hA : dist A o = c) (hB : dist B o = c)
    (hC : dist C o = c) (hAB : 2 ≤ dist A B) (hAC : 2 ≤ dist A C) (hBC : 2 ≤ dist B C) :
    (dist A B ^ 2 / 4 - 1) ^ 2 + (dist A C ^ 2 / 4 - 1) ^ 2 ≤ 1 ∧ dist A B ^ 2 < 8 := by
  have hc0 : 0 ≤ c := hA ▸ dist_nonneg
  have hc2 : c ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := pow_lt_pow_left₀ hc hc0 (two_ne_zero)
    linarith
  have tri : dist A B ≤ 2 * c := by
    have := dist_triangle A o B
    rw [dist_comm o B, hA, hB] at this; linarith
  have s1 : 1 ≤ c := by linarith
  have self : ∀ X : V3, dist X o = c → inner ℝ (X - o) (X - o) = c ^ 2 := fun X h => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h]
  have cross : ∀ X Y : V3, dist X o = c → dist Y o = c →
      inner ℝ (X - o) (Y - o) = -(dist X Y ^ 2 / 2 - c ^ 2) := fun X Y hX hY => by
    have h := norm_sub_sq_real (X - o) (Y - o)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hX, hY] at h
    linarith
  have sq4 : ∀ t : ℝ, 2 ≤ t → 4 ≤ t ^ 2 := fun t ht => by nlinarith
  have f1 := sq4 _ hAB
  have f2 := sq4 _ hAC
  have f3 := sq4 _ hBC
  have hs : 0 < c ^ 2 := by positivity
  have cs := perp_cs hs (self A hA) (self B hB) (self C hC) (cross A B hA hB) (cross A C hA hC)
    (cross B C hB hC)
  have h := face_scalar hs hc2 (by linarith) (by linarith) (by linarith) cs (by linarith)
    (by linarith)
  refine ⟨?_, ?_⟩
  · rw [show dist A B ^ 2 / 4 - 1 = (dist A B ^ 2 / 2 - c ^ 2 + c ^ 2) / 2 - 1 by ring,
      show dist A C ^ 2 / 4 - 1 = (dist A C ^ 2 / 2 - c ^ 2 + c ^ 2) / 2 - 1 by ring]
    exact h
  · have := pow_le_pow_left₀ dist_nonneg tri 2
    linarith

/-- What the lemma uses of a type 4 cell: bounds, and a long `x` next to a spoke not longer than it. -/
lemma tetLen_facts {x p q a b z : ℝ} (h : TetLen x p q a b z) :
    (2 ≤ x ∧ x ^ 2 < 8) ∧ (2 ≤ z ∧ z ^ 2 < 8) ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ a ∧ 2 ≤ b ∧
    ∀ i ∈ [p, q, a, b], (x ^ 2 / 4 - 1) ^ 2 + (i ^ 2 / 4 - 1) ^ 2 ≤ 1 := by
  obtain ⟨A, B, C, D, ⟨-, ⟨h1, h2, h3, h4, h5, h6⟩, o, c, hc, hA, hB, hC, hD⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have k1 := face_two hc hA hC hB h2 h1 (by rwa [dist_comm])
  have k2 := face_two hc hC hA hB (by rwa [dist_comm]) (by rwa [dist_comm]) h1
  have k3 := face_two hc hA hC hD h2 h3 h6
  have k4 := face_two hc hC hA hD (by rwa [dist_comm]) h6 h3
  have k5 := face_two hc hB hD hA h5 (by rwa [dist_comm]) (by rwa [dist_comm])
  rw [dist_comm C A, dist_comm C B] at k2
  rw [dist_comm C A] at k4
  refine ⟨⟨h2, k1.2⟩, ⟨h5, k5.2⟩, h1, h4, h3, h6, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  exacts [k1.1, k2.1, k3.1, k4.1]

/-- Lemma (spokes)(b), and (a) if `x > u₋`. -/
theorem longX {η x p q a b z : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 0.05) (hm : 0 < η → x ≤ 2.651)
    (hx : 2.463 ≤ x) (hx8 : x ^ 2 < 8) (hz : 2 ≤ z) (hz8 : z ^ 2 < 8)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hp' : p ≤ 2.464) (hq' : q ≤ 2.464) (ha' : a ≤ 2.464) (hb' : b ≤ 2.464) :
    G₀ x z + η * tt x z ≤ tetG x p q a b z + η * dih x p q a b z := by
  have hx2 : 2 ≤ x := by linarith
  have h := fourSpokes (ηx := η) (t := 2.464) hx2 hz (by norm_num)
    (fun p q a b p1 p2 q1 q2 a1 a2 b1 b2 => moveGeneral h0 h1 hm le_rfl hx hx8 p1 p2 q1 q2 a1
      (by linarith) b1 (by linarith) hz hz8) hp hp' hq hq' ha ha' hb hb'
  rwa [FF_zero, FF_zero, tetG_flat hx2 hx8 hz hz8, dih_axis hx2 hx8 hz hz8] at h

end VolSpoke

open VolSpoke Vol

/-- Lemma (spokes)(a). -/
theorem spokesA : SpokesA := by
  intro x p q a b z ht hi
  obtain ⟨⟨x2, x8⟩, ⟨z2, z8⟩, p2, q2, a2, b2, hf⟩ := tetLen_facts ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hi hf
  obtain ⟨⟨cx, -⟩, ⟨cp, px⟩, ⟨cq, qx⟩, ⟨ca, ax⟩, ⟨cb, bx⟩, ⟨-, zx⟩⟩ := hi
  obtain ⟨fp, fq, fa, fb⟩ := hf
  by_cases hs : x < 2.4635
  · have h := fourSpokes (ηx := 0) (t := x) x2 z2 x2
      (fun p q a b p1 p2 q1 q2 a1 a2 b1 b2 => moveShort (by linarith) p1 p2 q1 (by linarith) a1
        (by linarith) b1 (by linarith) z2 (by linarith)) p2 px q2 qx a2 ax b2 bx
    rw [FF_zero, FF_zero, tetG_flat x2 x8 z2 z8] at h
    linarith
  · have hx : 2.6508 < x := by
      by_contra h
      exact cx ⟨not_lt.1 hs, not_lt.1 h⟩
    have hd : 0.756 < x ^ 2 / 4 - 1 := by nlinarith
    have short : ∀ i : ℝ, 2 ≤ i → ¬ Crit i → (x ^ 2 / 4 - 1) ^ 2 + (i ^ 2 / 4 - 1) ^ 2 ≤ 1 →
        i ≤ 2.464 := by
      intro i i2 ci fi
      by_contra h
      have : 2.6508 < i := by
        by_contra h'
        exact ci ⟨by linarith, not_lt.1 h'⟩
      have : 0.756 < i ^ 2 / 4 - 1 := by nlinarith
      nlinarith
    have h := longX (η := 0) le_rfl (by norm_num) (fun h => absurd h (lt_irrefl _)) (by linarith)
      x8 z2 z8 p2 q2 a2 b2 (short p p2 cp fp) (short q q2 cq fq) (short a a2 ca fa)
      (short b b2 cb fb)
    linarith

/-- Lemma (spokes)(b). -/
theorem spokesB : SpokesB := by
  intro x p q a b z ht hx hs
  obtain ⟨⟨x2, x8⟩, ⟨z2, z8⟩, p2, q2, a2, b2, -⟩ := tetLen_facts ht
  obtain ⟨sp, sq, sa, sb⟩ := hs
  unfold Short at sp sq sa sb
  have h := longX (η := 0.05) (by norm_num) le_rfl (fun _ => by linarith [hx.2])
    (by linarith [hx.1]) x8 z2 z8 p2 q2 a2 b2 (by linarith) (by linarith) (by linarith)
    (by linarith)
  linarith

/-- Lemma (spokes)(c). -/
theorem spokesC : SpokesC := by
  intro η x p q a b z h0 h1 hx hx' hq hq' hp hp' ha hb hz ha' hb' hz'
  have x0 : 0 < x := by linarith
  have q0 : 0 < q := by linarith
  have p0 : 0 < p := by linarith
  have b0 : 0 < b := by linarith
  have a0 : 0 < a := by linarith
  have z0 : 0 < z := by linarith
  have two : (0 : ℝ) < 2 := by norm_num
  have x8 : x ^ 2 < 8 := by nlinarith
  have q8 : q ^ 2 < 8 := by nlinarith
  -- the spoke `a = AD`, opposite to the long edge `q`
  have s1 : FF η 0 x p q 2 b z ≤ FF η 0 x p q a b z := by
    rw [FF_swap x0 z0 η p q a b, FF_swap x0 z0 η p q 2 b]
    exact moveGeneral h0 h1 (fun _ => hx') le_rfl hx x8 ha ha' hb hb' hp (by linarith) (by linarith)
      hq' hz (by nlinarith)
  -- `z = BD`, opposite to the critical edge `x`
  have s2 : FF η 0 x p q 2 b 2 ≤ FF η 0 x p q 2 b z := by
    have h := moveGeneral (ηx := 0) (ηb := η) (x := q) (p := z) (q := b) (a := p) (b := x) (z := 2)
      le_rfl (by norm_num) (fun h => absurd h (lt_irrefl _)) h0 hq q8 hz hz' hb hb' hp (by linarith)
      (by linarith) (by linarith) le_rfl (by norm_num)
    have e : ∀ t : ℝ, dih x b 2 q p t = dih x p q 2 b t := fun t => by
      rw [dih_flip _ _ _ _ _ _ x0.ne', dih_swap]
    unfold FF at h
    rw [← tetG_opp x0 p0 q0 two b0 two, ← tetG_opp x0 p0 q0 two b0 z0, e, e] at h
    rw [FF_zero, FF_zero]
    linarith
  -- `b = CD`
  have s3 : FF η 0 x p q 2 2 2 ≤ FF η 0 x p q 2 b 2 := by
    have h := moveGeneral (ηx := η) (ηb := 0) (x := x) (p := b) (q := 2) (a := q) (b := p) (z := 2)
      h0 h1 (fun _ => hx') le_rfl hx x8 hb hb' le_rfl (by norm_num) (by linarith) hq' hp
      (by linarith) le_rfl (by norm_num)
    rwa [← FF_flip x0 two two p0 q0, ← FF_swap x0 two η p q 2 2, ← FF_flip x0 two b0 p0 q0,
      ← FF_swap x0 two η p q 2 b] at h
  -- `p = AB`
  have s4 := moveLast h0 h1 hx hx' hp hp' hq hq'
  have h := s4.trans (s3.trans (s2.trans s1))
  rwa [FF_zero, FF_zero] at h

end KeplerHand
