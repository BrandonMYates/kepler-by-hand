module

public import KeplerHand.Ch4B.Three

/-! Chapter 4, "One degree-three vertex `T` and one degree-four `X`": the deletion, the count `r`
of low vertices on `ABC`, and the four cases. -/

@[expose] public section

namespace KeplerHand
namespace Ch4B
open Finset SphereTri

theorem pair_le {n : ℕ} {f : Fin n → ℕ} {a b : Fin n} (hab : a ≠ b) : f a + f b ≤ ∑ v, f v := by
  calc _ = ∑ v ∈ {a, b}, f v := by rw [sum_pair hab]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- `T'` arises from `T` by deleting `t`, which has degree three and the neighbors `a, b, c`; `X` is
the other low vertex of `T`. Vertices of `T'` go to `T` by `t.succAbove`. -/
structure Del (T : SphereTri 13) (T' : SphereTri 12) (t : Fin 13) (a b c X : Fin 12) : Prop where
  ab : T.Tri t (t.succAbove a) (t.succAbove b)
  bc : T.Tri t (t.succAbove b) (t.succAbove c)
  ca : T.Tri t (t.succAbove c) (t.succAbove a)
  face : ∀ x y z, T'.Tri x y z ↔ T.Tri (t.succAbove x) (t.succAbove y) (t.succAbove z) ∨
    ({x, y, z} : Finset (Fin 12)) = {a, b, c}
  dg : ∀ x, T'.deg x + (if x = a ∨ x = b ∨ x = c then 1 else 0) = T.deg (t.succAbove x)
  adj : ∀ x y, T'.Adj x y ↔ T.Adj (t.succAbove x) (t.succAbove y)
  dt : T.deg t = 3
  dX : T.deg (t.succAbove X) = 4
  d5 : ∀ x, x ≠ X → 5 ≤ T.deg (t.succAbove x)
  flag : T'.Flag
  four : ∀ x, 4 ≤ T'.deg x

namespace Del
variable {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}

theorem rot (h : Del T T' t a b c X) : Del T T' t b c a X where
  ab := h.bc
  bc := h.ca
  ca := h.ab
  face x y z := by
    rw [h.face, show ({b, c, a} : Finset (Fin 12)) = {a, b, c} by ext; simp; tauto]
  dg x := by
    rw [← h.dg]; congr 1; exact if_congr (by tauto) rfl rfl
  adj := h.adj
  dt := h.dt
  dX := h.dX
  d5 := h.d5
  flag := h.flag
  four := h.four

theorem ne (h : Del T T' t a b c X) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  exacts [h.ab.ne.2.1 rfl, h.bc.ne.2.1 rfl, h.ca.ne.2.1 rfl]

theorem abc (h : Del T T' t a b c X) : T'.Tri a b c := (h.face a b c).2 (.inr rfl)

/-- `T` and `X` are not adjacent. -/
theorem aX (h : Del T T' t a b c X) : a ≠ X := by
  rintro rfl
  have h1 := h.dg a; have h2 := h.four a; have h3 := h.dX
  rw [ite_eq_left (.inl rfl)] at h1
  omega

/-- faces at `t` -/
theorem two (h : Del T T' t a b c X) {x y : Fin 12} (hxy : x ≠ y) (hx : x = a ∨ x = b ∨ x = c)
    (hy : y = a ∨ y = b ∨ y = c) : T.Tri t (t.succAbove x) (t.succAbove y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  exacts [absurd rfl hxy, h.ab, h.ca.swap, h.ab.swap, absurd rfl hxy, h.bc, h.ca, h.bc.swap,
    absurd rfl hxy]

theorem low_iff (h : Del T T' t a b c X) (x : Fin 12) (hx : x ≠ a) (hx' : x ≠ b) (hc : x ≠ c) :
    T'.deg x = T.deg (t.succAbove x) := by
  have := h.dg x
  rwa [ite_eq_right (by tauto)] at this

end Del

theorem nbr3 {n : ℕ} {T : SphereTri n} {v a b c x : Fin n} (f0 : T.Tri v a b) (f1 : T.Tri v b c)
    (f2 : T.Tri v c a) (hx : T.Adj v x) : x = a ∨ x = b ∨ x = c := by
  obtain ⟨y, hy⟩ := hx.tri
  have n1 := f0.ne; have n2 := f1.ne; have n3 := f2.ne
  have := link_closed4A ({a, b, c} : Finset (Fin n)) (p := a) (by simp) f0 (by
    intro x y hxy hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with e | e | e <;> rw [e] at hxy
    · rcases f0.two f2.swap n2.2.1 hxy with k | k <;> simp [k]
    · rcases f0.swap.two f1 n3.2.1.symm hxy with k | k <;> simp [k]
    · rcases f1.swap.two f2 n1.2.1.symm hxy with k | k <;> simp [k]) _ _ hy
  simpa only [mem_insert, mem_singleton] using this

/-- After the deletion no degree-three vertex is left: its neighbors would have degree three too. -/
theorem min_four {n : ℕ} {T' : SphereTri n} (hflag : T'.Flag) (small : ∑ x, (5 - T'.deg x) ≤ 4) :
    ∀ v, 4 ≤ T'.deg v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ := hcon
  have hv3 : T'.deg v = 3 := by have := T'.three_le_deg v; omega
  obtain ⟨p, q, hp, hq, hpq, hf⟩ := T'.exists_face v
  obtain ⟨r, hr, -, -⟩ := exists_cyc hv3 (show T'.Tri v p q from hf)
  have g0 := hr.face 0; have g1 := hr.face 1; have g2 := hr.face 2
  rw [show (0 + 1 : ZMod 3) = 1 from rfl] at g0
  rw [show (1 + 1 : ZMod 3) = 2 from rfl] at g1
  rw [show (2 + 1 : ZMod 3) = 0 from rfl] at g2
  generalize r 0 = A at *; generalize r 1 = B at *; generalize r 2 = C at *
  have g := hflag A B C g0.rot.adj g1.rot.adj g2.rot.adj.symm
  have d1 : T'.deg A ≤ 3 := deg_le_threeB g0.rot.swap g g2.rot.swap.rot.rot
  have d2 : T'.deg B ≤ 3 := deg_le_threeB g1.rot.swap g.rot g0.rot.swap.rot.rot
  have d3 : T'.deg C ≤ 3 := deg_le_threeB g2.rot.swap g.rot.rot g1.rot.swap.rot.rot
  have big : 8 ≤ ∑ x, (5 - T'.deg x) := by
    calc 8 ≤ ∑ x ∈ {v, A, B, C}, (5 - T'.deg x) := by
          rw [sum_insert (by simp [g0.ne.1, g1.ne.1, g2.ne.1]),
            sum_insert (by simp [g.ne.1, g.ne.2.2]), sum_pair g.ne.2.1]
          omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  omega

theorem exists_del {T : SphereTri 13} (hs : T.SepThree) (he : T.excess = 4) {t : Fin 13}
    (ht : T.deg t = 3) : ∃ T' a b c X, Del T T' t a b c X := by
  have hdef : ∑ v, (5 - T.deg v) = 3 := by have := T.excess_add; omega
  obtain ⟨p, q, hp, hq, hpq, hf⟩ := T.exists_face t
  obtain ⟨r, hr, -, -⟩ := exists_cyc ht (show T.Tri t p q from hf)
  have f0 := hr.face 0; have f1 := hr.face 1; have f2 := hr.face 2
  rw [show (0 + 1 : ZMod 3) = 1 from rfl] at f0
  rw [show (1 + 1 : ZMod 3) = 2 from rfl] at f1
  rw [show (2 + 1 : ZMod 3) = 0 from rfl] at f2
  generalize r 0 = A at *; generalize r 1 = B at *; generalize r 2 = C at *
  have hno : ¬ T.Tri A B C := fun h => by
    have h1 : T.deg A ≤ 3 := deg_le_threeB f0.rot.swap h f2.rot.swap.rot.rot
    have := pair_le (f := fun v => 5 - T.deg v) f0.ne.1
    omega
  obtain ⟨T', hface, hdeg, hadj⟩ := T.exists_delete ht f0 f1 f2 hno
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq f0.ne.1.symm
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq f1.ne.1.symm
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq f2.ne.1.symm
  have inj := Fin.succAbove_right_injective (p := t)
  have hface' : ∀ x y z, T'.Tri x y z ↔ T.Tri (t.succAbove x) (t.succAbove y) (t.succAbove z) ∨
      ({x, y, z} : Finset (Fin 12)) = {a, b, c} := by
    intro x y z
    refine (hface x y z).trans (or_congr Iff.rfl ?_)
    rw [← (Finset.image_injective inj).eq_iff]
    simp only [image_insert, image_singleton]
  have hdeg' : ∀ x, T'.deg x + (if x = a ∨ x = b ∨ x = c then 1 else 0) = T.deg (t.succAbove x) := by
    intro x
    rw [← hdeg x]
    simp only [inj.eq_iff]
  have hsum : ∑ x, (5 - T.deg (t.succAbove x)) = 1 := by
    rw [Fin.sum_univ_succAbove _ t, ht] at hdef
    omega
  obtain ⟨X, -, hX⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum]; decide :
    ∑ x, (5 - T.deg (t.succAbove x)) ≠ 0)
  have hX1 := single_le_sum (f := fun x => 5 - T.deg (t.succAbove x)) (fun _ _ => Nat.zero_le _) (mem_univ X)
  have h5 : ∀ x, x ≠ X → 5 ≤ T.deg (t.succAbove x) := fun x hx => by
    have := pair_le (f := fun x => 5 - T.deg (t.succAbove x)) hx
    omega
  have hflag : T'.Flag := by
    intro x y z h1 h2 h3
    rw [hadj] at h1 h2 h3
    rcases hs _ _ _ h1 h2 h3 with h | ⟨u, hu, u1, u2, u3⟩
    · exact (hface' _ _ _).2 (.inl h)
    obtain rfl : u = t := by
      by_contra hut
      have := pair_le (f := fun v => 5 - T.deg v) hut
      omega
    have key : ∀ x, T.Adj u (u.succAbove x) → x ∈ ({a, b, c} : Finset (Fin 12)) := by
      intro x hx
      have := nbr3 f0 f1 f2 hx
      simpa only [inj.eq_iff, mem_insert, mem_singleton] using this
    refine (hface' _ _ _).2 (.inr ?_)
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [key _ u1, key _ u2, key _ u3]
    · rw [card_eq_three.2 ⟨x, y, z, fun e => h1.1 (e ▸ rfl), fun e => h3.1 (e ▸ rfl), fun e => h2.1 (e ▸ rfl), rfl⟩]
      exact card_le_three
  refine ⟨T', a, b, c, X, f0, f1, f2, hface', hdeg', hadj, ht, by have := T.three_le_deg; omega, h5, hflag, ?_⟩
  refine min_four hflag ?_
  calc _ ≤ ∑ x, ((5 - T.deg (t.succAbove x)) + if x = a ∨ x = b ∨ x = c then 1 else 0) :=
          sum_le_sum fun x _ => by have := hdeg' x; omega
      _ = 1 + (univ.filter fun x => x = a ∨ x = b ∨ x = c).card := by
          rw [sum_add_distrib, hsum, card_filter]
      _ ≤ 1 + ({a, b, c} : Finset (Fin 12)).card := by
          gcongr; intro x hx; simpa using hx
      _ ≤ 4 := by have := card_le_three (a := a) (b := b) (c := c); omega

/-- Case `r = 3` is impossible: the six vertices beyond the outside thirds of `ABC` would have
deficit at most one (`Flag.no_three_lows`). -/
theorem Del.not_three {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}
    (h : Del T T' t a b c X) (ha : T'.deg a = 4) (hb : T'.deg b = 4) (hc : T'.deg c = 4) : False :=
  h.flag.no_three_lows h.abc ha hb hc (h.four X) fun v h1 h2 h3 hX => by
    rw [h.low_iff v h1 h2 h3]; exact h.d5 v hX

/-- "The set `S` will be the complement of `T, X` and two originally ordinary vertices" `p, q`. -/
structure Marked (T : SphereTri 13) (t X p q : Fin 13) : Prop where
  card : ({t, X, p, q} : Finset (Fin 13)).card = 4
  dp : T.deg p = 5
  dq : T.deg q = 5
  supp : IsSupported T ({t, X, p, q} : Finset (Fin 13))ᶜ

/-- Four marks of this kind give a supported set of nine vertices with a large sum. -/
theorem Del.good {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12} {p q : Fin 13}
    (h : Del T T' t a b c X) (he : T.excess = 4) (m : Marked T t (t.succAbove X) p q) :
    ∃ S, IsSupported T S ∧ T.GoodSum S := by
  have h1 := h.dt; have h2 := h.dX; have h3 := m.dp; have h4 := m.dq
  refine ⟨_, m.supp, good_nine he (fun v hv => ?_) (fun v hv => ?_) ?_⟩
  · simp only [mem_compl, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
  · simp only [mem_compl, mem_insert, mem_singleton, not_or] at hv
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hv.1
    exact h.d5 x fun e => hv.2.1 (by rw [e])
  · rw [card_compl, m.card]; decide

/-- Case `r = 2`: mark `T, X, B, C`. -/
theorem Del.two_case {T : SphereTri 13} {T' : SphereTri 12} {t : Fin 13} {a b c X : Fin 12}
    (h : Del T T' t a b c X) (ha : T'.deg a ≠ 4) (hb : T'.deg b = 4)
    (hc : T'.deg c = 4) : Marked T t (t.succAbove X) (t.succAbove b) (t.succAbove c) := by
  have aX := h.aX; have bX := h.rot.aX; have cX := h.rot.rot.aX
  have inj := Fin.succAbove_right_injective (p := t)
  have Xl : T'.deg X = 4 := by rw [h.low_iff X aX.symm bX.symm cX.symm, h.dX]
  have h5 : ∀ v, v ≠ b → v ≠ c → v ≠ X → 5 ≤ T'.deg v := by
    intro v h1 h2 h3
    by_cases hv : v = a
    · subst hv; have := h.four v; omega
    · rw [h.low_iff v hv h1 h2]; exact h.d5 v h3
  have nt : ∀ x, t ≠ t.succAbove x := fun x => (Fin.succAbove_ne t x).symm
  refine ⟨?_, by rw [← h.dg, ite_eq_left (.inr (.inl rfl)), hb],
    by rw [← h.dg, ite_eq_left (.inr (.inr rfl)), hc], ?_⟩
  · rw [card_insert_of_notMem (by simp [nt]), card_eq_three.2 ⟨_, _, _, inj.ne bX.symm, inj.ne cX.symm, inj.ne h.ne.2.1, rfl⟩]
  have memS : ∀ x, t.succAbove x ∈ ({t, t.succAbove X, t.succAbove b, t.succAbove c} : Finset (Fin 13))ᶜ ↔
      x ≠ b ∧ x ≠ c ∧ x ≠ X := by
    intro x; simp [inj.eq_iff, Fin.succAbove_ne]; tauto
  have hS : ∀ v ∈ ({t, t.succAbove X, t.succAbove b, t.succAbove c} : Finset (Fin 13))ᶜ,
      ∃ x, v = t.succAbove x ∧ x ≠ b ∧ x ≠ c ∧ x ≠ X := by
    intro v hv
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (x := v) (y := t) (by rintro rfl; simp at hv)
    exact ⟨x, rfl, (memS x).1 hv⟩
  intro u hu v hv huv
  obtain ⟨x, rfl, hx⟩ := hS u hu
  obtain ⟨y, rfl, hy⟩ := hS v hv
  obtain ⟨z, hz, hz'⟩ := h.flag.off_lows h.abc.rot.adj hb hc bX.symm cX.symm Xl h5
    ((h.adj x y).2 huv) hx hy
  rcases (h.face x y z).1 hz with k | k
  · refine ⟨_, k, by simp, by simp, ?_⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hu, hv, (memS z).2 hz']
  · have : b ∈ ({x, y, z} : Finset (Fin 12)) := by rw [k]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e
    exacts [absurd e.symm hx.1, absurd e.symm hy.1, absurd e.symm hz'.1]

end Ch4B
end KeplerHand
