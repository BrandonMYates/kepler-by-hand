module

public import KeplerHand.Tri.Flag

/-! The link of a vertex as a cycle indexed by `ZMod d`. -/

@[expose] public section

namespace KeplerHand
namespace SphereTri
variable {n : ℕ} {T : SphereTri n}

/-- `r 0, …, r (d-1)` is the link of `v` in cyclic order. -/
structure Cyc (T : SphereTri n) (v : Fin n) {d : ℕ} (r : ZMod d → Fin n) : Prop where
  inj : Function.Injective r
  face : ∀ i, T.Tri v (r i) (r (i + 1))
  all : ∀ x y, T.Tri v x y → ∃ i, (x = r i ∧ y = r (i + 1)) ∨ (x = r (i + 1) ∧ y = r i)

theorem Tri.three_ne {v x p q s : Fin n} (hp : T.Tri v x p) (hq : T.Tri v x q) (hs : T.Tri v x s) :
    p = q ∨ p = s ∨ q = s := by
  by_cases h : p = q
  · exact .inl h
  · have := hp.two hq h hs; tauto

/-- a path in the link that cannot be prolonged closes up -/
theorem exists_closed_path {v a b : Fin n} (h : T.Tri v a b) : ∃ (m : ℕ) (r : ℕ → Fin n), 2 ≤ m ∧
    r 0 = a ∧ r 1 = b ∧ (∀ i ≤ m, ∀ j ≤ m, r i = r j → i = j) ∧
    (∀ i < m, T.Tri v (r i) (r (i + 1))) ∧ T.Tri v (r m) (r 0) := by
  have key : ∀ (k m : ℕ) (r : ℕ → Fin n), n - m = k → 1 ≤ m → r 0 = a → r 1 = b →
      (∀ i ≤ m, ∀ j ≤ m, r i = r j → i = j) → (∀ i < m, T.Tri v (r i) (r (i + 1))) →
      ∃ (m : ℕ) (r : ℕ → Fin n), 2 ≤ m ∧
        r 0 = a ∧ r 1 = b ∧ (∀ i ≤ m, ∀ j ≤ m, r i = r j → i = j) ∧
        (∀ i < m, T.Tri v (r i) (r (i + 1))) ∧ T.Tri v (r m) (r 0) := by
    intro k
    induction k with
    | zero =>
      intro m r hk _ _ _ hinj _
      exfalso
      have : (Finset.range (m + 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn r (fun _ _ => Finset.mem_univ _) (by
          intro i hi j hj e
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          exact hinj i (by omega) j (by omega) e)
      simp at this; omega
    | succ k ih =>
      intro m r hk hm h0 h1 hinj hf
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hl := hf m (by omega)
      obtain ⟨c, hc, hcf, -⟩ := hl.swap.other
      have hcn := hcf.ne
      by_cases hex : ∃ j ≤ m + 1, r j = c
      · obtain ⟨j, hj, rfl⟩ := hex
        have hj1 : j ≠ m + 1 := by rintro rfl; exact hcn.2.1 rfl
        have hj2 : j ≠ m := by rintro rfl; exact hc rfl
        by_cases hj0 : j = 0
        · subst hj0
          exact ⟨m + 1, r, by omega, h0, h1, hinj, hf, hcf⟩
        exfalso
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rcases Tri.three_ne (hf i (by omega)).swap (hf (i + 1) (by omega)) hcf.swap with e | e | e
        · have := hinj _ (by omega) _ (by omega) e; omega
        · have := hinj _ (by omega) _ (by omega) e; omega
        · have := hinj _ (by omega) _ (by omega) e; omega
      · push Not at hex
        refine ih (m + 2) (fun i => if i ≤ m + 1 then r i else c) (by omega) (by omega) (by simpa) (by simpa) ?_ ?_
        · intro i hi j hj e
          split_ifs at e with h1 h2 h2
          · exact hinj i h1 j h2 e
          · exact absurd e (hex i h1)
          · exact absurd e.symm (hex j h2)
          · omega
        · intro i hi
          by_cases h2 : i = m + 1
          · subst h2; simpa using hcf
          · have : i + 1 ≤ m + 1 := by omega
            simpa [this, show i ≤ m + 1 by omega] using hf i (by omega)
  exact key _ 1 (fun i => if i = 0 then a else b) rfl le_rfl rfl rfl
    (by
      intro i hi j hj e
      have := h.ne.2.1
      interval_cases i <;> interval_cases j <;> simp_all)
    (by intro i hi; interval_cases i; simpa using h)

theorem Cyc.deg {v : Fin n} {d : ℕ} [NeZero d] (hd : 3 ≤ d) {r : ZMod d → Fin n} (h : T.Cyc v r) : T.deg v = d := by
  have e : T.faces.filter (v ∈ ·) = Finset.univ.image fun i : ZMod d => ({v, r i, r (i + 1)} : Finset (Fin n)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hf, hv⟩
      obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (by rw [T.card_face f hf]; norm_num) v
      obtain ⟨b, -, -, rfl⟩ := T.face_eq_of_mem hf hv ha hav
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.all a b hf
      · exact ⟨i, rfl⟩
      · exact ⟨i, by rw [Finset.pair_comm]⟩
    · rintro ⟨i, rfl⟩; exact ⟨h.face i, by simp⟩
  have h2 : ∀ i : ZMod d, i + 1 + 1 ≠ i := by
    intro i e
    have : ((2 : ℕ) : ZMod d) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  rw [SphereTri.deg, e, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro i j hij
  replace hij : ({v, r i, r (i + 1)} : Finset (Fin n)) = {v, r j, r (j + 1)} := hij
  have hi := h.face i
  have hj := h.face j
  have m1 : r i ∈ ({v, r j, r (j + 1)} : Finset (Fin n)) := by rw [← hij]; simp
  have m2 : r (i + 1) ∈ ({v, r j, r (j + 1)} : Finset (Fin n)) := by rw [← hij]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, h.inj.eq_iff] at m1 m2
  rcases m1 with m1 | m1 | m1
  · exact absurd m1.symm hi.ne.1
  · exact m1
  · rcases m2 with m2 | m2 | m2
    · exact absurd m2.symm hi.ne.2.2
    · subst m1; exact absurd m2 (h2 j)
    · exact add_right_cancel m2

theorem exists_cyc' {v a b : Fin n} (h : T.Tri v a b) : ∃ m : ℕ, 2 ≤ m ∧ ∃ r : ZMod (m + 1) → Fin n,
    T.Cyc v r ∧ r 0 = a ∧ r 1 = b := by
  obtain ⟨m, r, hm, h0, h1, hinj, hf, hc⟩ := exists_closed_path h
  have hv : ∀ i : ZMod (m + 1), i.val ≤ m := fun i => Nat.lt_succ_iff.1 (ZMod.val_lt i)
  have hs : ∀ i : ZMod (m + 1), (i.val < m ∧ (i + 1).val = i.val + 1) ∨ (i.val = m ∧ (i + 1).val = 0) := by
    intro i
    have h1' : (1 : ZMod (m + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    have e := ZMod.val_add i 1
    rw [h1'] at e
    rcases (hv i).lt_or_eq with h | h
    · left; exact ⟨h, by rw [e, Nat.mod_eq_of_lt (by omega)]⟩
    · right; exact ⟨h, by rw [e, h, Nat.mod_self]⟩
  have face : ∀ i : ZMod (m + 1), T.Tri v (r i.val) (r (i + 1).val) := by
    intro i
    rcases hs i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact hf _ h1
    · rw [h2, h1]; exact hc
  have inj : Function.Injective fun i : ZMod (m + 1) => r i.val := fun i j e =>
    ZMod.val_injective _ (hinj _ (hv i) _ (hv j) e)
  have h2 : ∀ i : ZMod (m + 1), i + 1 + 1 ≠ i := by
    intro i e
    have : ((2 : ℕ) : ZMod (m + 1)) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have nb : ∀ (i : ZMod (m + 1)) y, T.Tri v (r (i + 1).val) y → y = r i.val ∨ y = r (i + 1 + 1).val := by
    intro i y hy
    exact (face i).swap.two (face (i + 1)) (fun e => h2 i (inj e).symm) hy
  refine ⟨m, hm, fun i => r i.val, ⟨inj, face, ?_⟩, by simpa using h0, ?_⟩
  · intro x y hxy
    have hx := link_closed4A (Finset.univ.image fun i : ZMod (m + 1) => r i.val) (p := r (0 : ZMod (m + 1)).val)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (face 0) (by
        intro a b hab ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
        rcases nb j b hab with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) x y hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rcases nb j y hxy with rfl | rfl
    · exact ⟨j, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨j + 1, .inl ⟨rfl, rfl⟩⟩
  · have h1' : (1 : ZMod (m + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [h1', h1]

/-- The link of `v`, starting at any of its edges. -/
theorem exists_cyc {v a b : Fin n} {d : ℕ} (hd : T.deg v = d) (h : T.Tri v a b) :
    ∃ r : ZMod d → Fin n, T.Cyc v r ∧ r 0 = a ∧ r 1 = b := by
  obtain ⟨m, hm, r, hr, h0, h1⟩ := exists_cyc' h
  have := hr.deg (by omega)
  obtain rfl : d = m + 1 := by omega
  exact ⟨r, hr, h0, h1⟩

namespace Cyc
variable {v : Fin n} {d : ℕ} {r : ZMod d → Fin n}

theorem adj (h : T.Cyc v r) (i : ZMod d) : T.Adj v (r i) := (h.face i).adj

theorem of_adj (h : T.Cyc v r) {x : Fin n} (hx : T.Adj v x) : ∃ i, x = r i := by
  obtain ⟨y, hy⟩ := hx.tri
  obtain ⟨i, ⟨h, -⟩ | ⟨h, -⟩⟩ := h.all x y hy
  exacts [⟨_, h⟩, ⟨_, h⟩]

theorem rot (h : T.Cyc v r) (k : ZMod d) : T.Cyc v fun i => r (i + k) where
  inj i j e := add_right_cancel (h.inj e)
  face i := by have := h.face (i + k); rwa [show i + k + 1 = i + 1 + k by ring] at this
  all x y hxy := by
    obtain ⟨i, hi⟩ := h.all x y hxy
    refine ⟨i - k, ?_⟩
    rwa [show i - k + k = i by ring, show i - k + 1 + k = i + 1 by ring]

theorem refl (h : T.Cyc v r) : T.Cyc v fun i => r (-i) where
  inj i j e := neg_injective (h.inj e)
  face i := by
    have := (h.face (-i - 1)).swap
    rwa [show -i - 1 + 1 = -i by ring, show -i - 1 = -(i + 1) by ring] at this
  all x y hxy := by
    obtain ⟨i, hi⟩ := h.all x y hxy
    refine ⟨-i - 1, ?_⟩
    rw [show -(-i - 1) = i + 1 by ring, show -(-i - 1 + 1) = i by ring]
    tauto

/-- Neighbors on the link are consecutive when there is no separating triangle. -/
theorem chord (h : T.Cyc v r) (hF : T.Flag) {i j : ZMod d} (ha : T.Adj (r i) (r j)) :
    j = i + 1 ∨ i = j + 1 := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.all _ _ (hF _ _ _ (h.adj i) ha (h.adj j))
  · left; rw [h.inj h1, h.inj h2]
  · right; rw [h.inj h1, h.inj h2]

end Cyc
end SphereTri
end KeplerHand
