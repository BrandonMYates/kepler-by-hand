module

public import KeplerHand.Contracts.Ch5Steps
public import KeplerHand.Graph.Ears
public import KeplerHand.Graph.Euler
public import KeplerHand.Iso

/-! Chapter 5, "Positions in the ring" (`Ring13.tex`).

The labels are `A = 0`, `R i = i + 1`, `S i = i + 7`. The two rings give eighteen faces; the other
four triangulate the hexagon `S`. Its ears are `M` and `Y` (Appendix A of Chapter 2). Two ears two
steps apart have the insertion `I` between them, which is then the center of a fan; opposite ears
leave a quadrilateral whose diagonal touches `I`. -/

@[expose] public section

namespace KeplerHand
open SphereTri
namespace Ch5Pos

def R (i : Fin 6) : Fin 13 := ⟨i.1 + 1, by omega⟩
def S (i : Fin 6) : Fin 13 := ⟨i.1 + 7, by omega⟩
/-- labels of `A` and `R` -/
def Dl : Finset (Fin 13) := {0, 1, 2, 3, 4, 5, 6}
/-- labels of the hexagon -/
def El : Finset (Fin 13) := {7, 8, 9, 10, 11, 12}

/-- the eighteen faces outside the hexagon -/
def ringK (x : Fin 6) : Finset (Finset (Fin 13)) :=
  (Finset.univ.image fun i => {0, R i, R (i + 1)}) ∪
  (Finset.univ.image fun i => {R i, R (i + 1), S (i + if i < x then 1 else 0)}) ∪
  {{R 0, S 5, S 0}, {R 0, S 0, S 1}} ∪
  ((Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ x).image fun i =>
    {R i, S (i - 1 + if i - 1 < x then 1 else 0), S (i + if i < x then 1 else 0)})

theorem im3 (σ : Fin 13 → Fin 13) (a b c : Fin 13) :
    ({a, b, c} : Finset (Fin 13)).image σ = {σ a, σ b, σ c} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]

variable {T : SphereTri 13} {x : Fin 6} {A : Fin 13} {r s : Fin 6 → Fin 13}

theorem exists_perm (h : IsRing T x A r s) : ∃ σ : Equiv.Perm (Fin 13), σ 0 = A ∧
    (∀ i, σ (R i) = r i) ∧ ∀ i, σ (S i) = s i := by
  let g : Fin 13 → Fin 13 := ![A, r 0, r 1, r 2, r 3, r 4, r 5, s 0, s 1, s 2, s 3, s 4, s 5]
  have gR : ∀ i, g (R i) = r i := fun i => by fin_cases i <;> rfl
  have gS : ∀ i, g (S i) = s i := fun i => by fin_cases i <;> rfl
  have all : ∀ v : Fin 13, v = 0 ∨ (∃ i, v = R i) ∨ ∃ i, v = S i := by decide
  have inj : Function.Injective g := by
    intro u v e
    rcases all u with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases all v with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [gR, gS] at e
    · rfl
    · exact absurd e.symm (h.A_r j)
    · exact absurd e.symm (h.A_s j)
    · exact absurd e (h.A_r i)
    · rw [h.r_inj e]
    · exact absurd e (h.r_s i j)
    · exact absurd e (h.A_s i)
    · exact absurd e.symm (h.r_s j i)
    · rw [h.s_inj e]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 inj), rfl, gR, gS⟩

/-- What the rings give, in labels. -/
structure Lab (T : SphereTri 13) (K : Finset (Finset (Fin 13))) (σ : Equiv.Perm (Fin 13)) :
    Prop where
  sub : ∀ f ∈ K, f.image σ ∈ T.faces
  deg : ∀ i ∈ Dl, T.deg (σ i) = degF K i

theorem lab (h : IsRing T x A r s) (hx : x = 1 ∨ x = 2 ∨ x = 3) {σ : Equiv.Perm (Fin 13)}
    (h0 : σ 0 = A) (hr : ∀ i, σ (R i) = r i) (hs : ∀ i, σ (S i) = s i) : Lab T (ringK x) σ := by
  constructor
  · intro f hf
    simp only [ringK, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩ <;>
      rw [im3] <;> simp only [h0, hr, hs]
    · exact (h.wheel i).4
    · exact (h.out i).4
    · exact h.fanB₁.4
    · exact h.fanB₂.4
    · exact (h.fan i hi.1 hi.2).4
  · have e0 : degF (ringK x) 0 = 6 := by rcases hx with rfl | rfl | rfl <;> decide +kernel
    have eR : ∀ i, degF (ringK x) (R i) = if i = 0 then 6 else if i = x then 4 else 5 := by
      rcases hx with rfl | rfl | rfl <;> decide +kernel
    have all : ∀ v ∈ Dl, v = 0 ∨ ∃ i, v = R i := by decide
    intro v hv
    rcases all v hv with rfl | ⟨i, rfl⟩
    · rw [h0, e0, h.degA]
    · rw [hr, eR]
      split_ifs with h1 h2
      · rw [h1, h.degB]
      · rw [h2, h.degX]
      · exact h.degR i h1 h2

section
variable {K : Finset (Finset (Fin 13))} {σ : Equiv.Perm (Fin 13)}

theorem pre (σ : Equiv.Perm (Fin 13)) (f : Finset (Fin 13)) :
    (f.image σ.symm).image σ = f := by
  rw [Finset.image_image]; simp

/-- All faces at `A` and `R` are known. -/
theorem Lab.known (h : Lab T K σ) {f : Finset (Fin 13)} (hf : f.image σ ∈ T.faces) {i : Fin 13}
    (hi : i ∈ Dl) (hif : i ∈ f) : f ∈ K := by
  have e : (K.filter (i ∈ ·)).image (·.image σ) = T.faces.filter (σ i ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg'
      exact Finset.mem_filter.2 ⟨h.sub g h1, (mem_image_perm σ g i).2 h2⟩
    · rw [Finset.card_image_of_injective _ (Finset.image_injective σ.injective)]
      exact (h.deg i hi).le
  have : f.image σ ∈ T.faces.filter (σ i ∈ ·) :=
    Finset.mem_filter.2 ⟨hf, (mem_image_perm σ f i).2 hif⟩
  rw [← e] at this
  obtain ⟨g, hg, e⟩ := Finset.mem_image.1 this
  rw [← Finset.image_injective σ.injective e]
  exact (Finset.mem_filter.1 hg).1

theorem Lab.adj (h : Lab T K σ) {i j : Fin 13} (hij : adjF K i j) : T.Adj (σ i) (σ j) := by
  obtain ⟨h1, f, hf, h2, h3⟩ := hij
  exact ⟨fun e => h1 (σ.injective e), _, h.sub f hf, (mem_image_perm σ f i).2 h2,
    (mem_image_perm σ f j).2 h3⟩

theorem Lab.adj_iff (h : Lab T K σ) {i j : Fin 13} (hj : j ∈ Dl) :
    T.Adj (σ i) (σ j) ↔ adjF K i j := by
  refine ⟨fun ⟨h1, f, hf, h2, h3⟩ => ?_, h.adj⟩
  rw [← pre σ f] at hf h2 h3
  rw [mem_image_perm] at h2 h3
  exact ⟨fun e => h1 (by rw [e]), _, h.known hf hj h3, h2, h3⟩

theorem compl_img : (El.image σ)ᶜ = Dl.image σ := by
  have : El = Dlᶜ := by decide
  rw [this]; ext v
  obtain ⟨v, rfl⟩ := σ.surjective v
  simp

/-- the combinatorics of the eighteen faces -/
def Good (K : Finset (Finset (Fin 13))) : Prop :=
  (adjF K 0 1 ∧ adjF K 1 2 ∧ adjF K 2 3 ∧ adjF K 3 4 ∧ adjF K 4 5 ∧ adjF K 5 6 ∧ adjF K 6 0) ∧
  (adjF K 7 8 ∧ adjF K 8 9 ∧ adjF K 9 10 ∧ adjF K 10 11 ∧ adjF K 11 12 ∧ adjF K 12 7) ∧
  (∀ j ∈ El, (Dl.filter (adjF K j)).card =
    (K.filter fun f => j ∈ f ∧ ∀ a ∈ f, a ≠ j → a ∈ Dl).card + 1) ∧
  ∀ j ∈ El, 2 ≤ (El.filter (adjF K j)).card

theorem Lab.side (h : Lab T K σ) (hK : Good K) : T.Side (El.image σ) := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6⟩, ⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := hK
  refine ⟨⟨by simp [El], fun C hC ⟨c, hc⟩ hcl => Finset.Subset.antisymm hC ?_⟩, ?_⟩
  · have st : ∀ i j, j ∈ El → adjF K i j → σ i ∈ C → σ j ∈ C := fun i j hj hij hi =>
      hcl _ hi _ (Finset.mem_image_of_mem σ hj) (h.adj hij)
    have c0 := st _ _ (by decide) b0
    have c1 := st _ _ (by decide) b1
    have c2 := st _ _ (by decide) b2
    have c3 := st _ _ (by decide) b3
    have c4 := st _ _ (by decide) b4
    have c5 := st _ _ (by decide) b5
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hC hc)
    have h7 : σ 7 ∈ C := by
      simp only [El, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hc, c5 (c4 (c3 (c2 (c1 hc)))), c5 (c4 (c3 (c2 hc))), c5 (c4 (c3 hc)), c5 (c4 hc),
        c5 hc]
    have h8 := c0 h7
    have h9 := c1 h8
    have h10 := c2 h9
    have h11 := c3 h10
    have h12 := c4 h11
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    simp only [El, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [compl_img]
    refine ⟨by simp [Dl], fun C hC ⟨c, hc⟩ hcl => Finset.Subset.antisymm hC ?_⟩
    have st : ∀ i j, j ∈ Dl → adjF K i j → σ i ∈ C → σ j ∈ C := fun i j hj hij hi =>
      hcl _ hi _ (Finset.mem_image_of_mem σ hj) (h.adj hij)
    have c0 := st _ _ (by decide) a0
    have c1 := st _ _ (by decide) a1
    have c2 := st _ _ (by decide) a2
    have c3 := st _ _ (by decide) a3
    have c4 := st _ _ (by decide) a4
    have c5 := st _ _ (by decide) a5
    have c6 := st _ _ (by decide) a6
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hC hc)
    have h7 : σ 0 ∈ C := by
      simp only [Dl, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hc, c6 (c5 (c4 (c3 (c2 (c1 hc))))), c6 (c5 (c4 (c3 (c2 hc)))), c6 (c5 (c4 (c3 hc))),
        c6 (c5 (c4 hc)), c6 (c5 hc), c6 hc]
    have h8 := c0 h7
    have h9 := c1 h8
    have h10 := c2 h9
    have h11 := c3 h10
    have h12 := c4 h11
    have h13 := c5 h12
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    simp only [Dl, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- neighbors on the ring `R` -/
theorem Lab.k_ring (h : Lab T K σ) (j : Fin 13) :
    T.k (El.image σ)ᶜ (σ j) = (Dl.filter (adjF K j)).card := by
  classical
  rw [compl_img, k_eq_card, Finset.filter_image, Finset.card_image_of_injective _ σ.injective]
  congr 1
  exact Finset.filter_congr fun i hi => h.adj_iff hi

theorem Lab.q_ring (h : Lab T K σ) (j : Fin 13) (_hj : j ∈ El) : T.q (El.image σ)ᶜ (σ j) =
    (K.filter fun f => j ∈ f ∧ ∀ a ∈ f, a ≠ j → a ∈ Dl).card := by
  classical
  rw [compl_img, q_def, ← Finset.card_image_of_injective (K.filter _)
    (Finset.image_injective σ.injective)]
  congr 1; ext f
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [← pre σ f] at h1 h2 h3
    rw [mem_image_perm] at h2
    have h5 : ∀ a ∈ f.image σ.symm, a ≠ j → a ∈ Dl := fun a ha hne => by
      have := h3 (σ a) (Finset.mem_image_of_mem σ ha) (fun e => hne (σ.injective e))
      rwa [mem_image_perm] at this
    refine ⟨f.image σ.symm, Finset.mem_filter.2 ⟨?_, h2, h5⟩, pre σ f⟩
    obtain ⟨a, ha, hne⟩ : ∃ a ∈ f.image σ.symm, a ≠ j := by
      by_contra hcon
      push Not at hcon
      have h5 := T.card_face _ h1
      rw [Finset.card_image_of_injective _ σ.injective] at h5
      have := Finset.card_le_one.2 fun a ha b hb => (hcon a ha).trans (hcon b hb).symm
      omega
    exact h.known h1 (h5 a ha hne) ha
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hg
    refine ⟨h.sub g h1, (mem_image_perm σ g j).2 h2, fun a ha hne => ?_⟩
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_image_of_mem σ (h3 a ha' fun e => hne (by rw [e]))

theorem Lab.w_hex (h : Lab T K σ) (hK : Good K) : ∀ u ∈ El.image σ, T.w (El.image σ) u = 1 := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
  have h1 := T.k_eq (El.image σ)ᶜ (σ j)
  rw [h.k_ring, h.q_ring j hj, hK.2.2.1 j hj, w_compl] at h1
  omega

theorem Lab.k_hex (h : Lab T K σ) (hK : Good K) : ∀ u ∈ El.image σ, 2 ≤ T.k (El.image σ) u := by
  classical
  intro u hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
  refine (hK.2.2.2 j hj).trans ?_
  rw [k_eq_card, ← Finset.card_image_of_injective (El.filter _) σ.injective]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ h1, h.adj h2⟩

/-- **The ears** in labels: two of them, not adjacent; an ear has two neighbors on the polygon. -/
theorem Lab.ears (h : Lab T K σ) (hK : Good K) : ∃ u ∈ El, ∃ v ∈ El, u ≠ v ∧ ¬ adjF K u v ∧
    T.k (El.image σ) (σ u) = 2 ∧ T.k (El.image σ) (σ v) = 2 := by
  have hs := h.side hK
  obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := two_ears (hs.chi eulerSides) (h.w_hex hK) (h.k_hex hK)
  have ha := ears_apart hs.1 (by
    rw [Finset.card_image_of_injective _ σ.injective]; decide) (h.w_hex hK) hu hv h1 h2
  obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv
  exact ⟨u, hu', v, hv', fun e => huv (by rw [e]), fun e => ha (h.adj e), h1, h2⟩

/-- the only polygon face at an ear -/
theorem Lab.ear_face (h : Lab T K σ) (hK : Good K) {u a b : Fin 13} (hu : u ∈ El) (ha : a ∈ El)
    (hb : b ∈ El) (hab : a ≠ b) (h1 : adjF K u a) (h2 : adjF K u b)
    (hk : T.k (El.image σ) (σ u) = 2) : ({u, a, b} : Finset (Fin 13)).image σ ∈ T.faces ∧
    ∀ f : Finset (Fin 13), f.image σ ∈ T.faces → u ∈ f → f ∈ K ∨ f = {u, a, b} := by
  classical
  have nb : ∀ c ∈ El, T.Adj (σ u) (σ c) → c = a ∨ c = b := by
    intro c hc hadj
    rw [k_eq_card] at hk
    have := Finset.eq_of_subset_of_card_le (s := {σ a, σ b})
      (t := (El.image σ).filter (T.Adj (σ u))) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ ha, h.adj h1⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ hb, h.adj h2⟩)
      (by rw [hk, Finset.card_pair fun e => hab (σ.injective e)])
    have hd' : σ c ∈ (El.image σ).filter (T.Adj (σ u)) :=
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ hc, hadj⟩
    rw [← this] at hd'
    simpa using hd'
  have form : ∀ f : Finset (Fin 13), f.image σ ∈ T.faces → u ∈ f → (∀ c ∈ f, c ∈ El) → f = {u, a, b} := by
    intro f hf huf hE
    have h3 := T.card_face _ hf
    rw [Finset.card_image_of_injective _ σ.injective] at h3
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [h3]; exact Finset.card_le_three)
    by_cases e : c = u
    · simp [e]
    · have := nb c (hE c hc) ⟨fun e' => e (σ.injective e').symm, _, hf,
        (mem_image_perm σ f u).2 huf, (mem_image_perm σ f c).2 hc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hDE : ∀ c : Fin 13, c ∉ El → c ∈ Dl := by decide
  constructor
  · have hq := T.k_eq (El.image σ) (σ u)
    rw [hk, h.w_hex hK _ (Finset.mem_image_of_mem σ hu)] at hq
    have : 0 < T.q (El.image σ) (σ u) := by omega
    rw [q_def, Finset.card_pos] at this
    obtain ⟨f, hf⟩ := this
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hf
    rw [← pre σ f] at h1 h2 h3
    rw [mem_image_perm] at h2
    rw [← form _ h1 h2 fun c hc => ?_]
    · exact h1
    · by_cases e : c = u
      · rwa [e]
      · have := h3 (σ c) (Finset.mem_image_of_mem σ hc) fun e' => e (σ.injective e')
        rwa [mem_image_perm] at this
  · intro f hf huf
    by_cases hE : ∀ c ∈ f, c ∈ El
    · exact .inr (form f hf huf hE)
    · push Not at hE
      obtain ⟨c, hc, hcE⟩ := hE
      exact .inl (h.known hf (hDE c hcE) hc)

/-- the face on the other side of an edge -/
theorem across {a b c : Fin 13} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hf : ({a, b, c} : Finset (Fin 13)).image σ ∈ T.faces) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ ({a, b, z} : Finset (Fin 13)).image σ ∈ T.faces := by
  rw [im3] at hf
  obtain ⟨z, h1, h2, h3, h5, -⟩ := T.exists_other (v := σ a) (a := σ b) (b := σ c)
    (fun e => hab (σ.injective e).symm) (fun e => hca (σ.injective e))
    (fun e => hcb (σ.injective e).symm) hf
  obtain ⟨z, rfl⟩ := σ.surjective z
  exact ⟨z, fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e]),
    by rw [im3]; exact h5⟩

/-- twenty-two faces are all of them -/
theorem complete {L : Finset (Finset (Fin 13))} (hL : L.card = 22)
    (h : ∀ f ∈ L, f.image σ ∈ T.faces) : T.faces = L.image (·.image σ) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro g hg
    obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
    exact h g hg'
  · rw [Finset.card_image_of_injective _ (Finset.image_injective σ.injective), hL]
    have := T.card_faces; omega

/-- a face that the eighteen faces and the two ears `M`, `Y` allow -/
def Poss (K : Finset (Finset (Fin 13))) (M a b Y c d : Fin 13) (f : Finset (Fin 13)) : Prop :=
  f ∈ K ∨ ((∀ i ∈ f, i ∈ El) ∧ (M ∈ f → f = {M, a, b}) ∧ (Y ∈ f → f = {Y, c, d}))
instance (K M a b Y c d f) : Decidable (Poss K M a b Y c d f) := by unfold Poss; infer_instance

/-- After cutting off the ears, the quadrilateral `p q q' p'` has one of its two diagonals. Here
`p q` is the edge under the ear `M`. -/
theorem quad (h : Lab T K σ) (hK : Good K) {M p q Y c d q' p' : Fin 13}
    (hM : M ∈ El ∧ p ∈ El ∧ q ∈ El ∧ p ≠ q ∧ adjF K M p ∧ adjF K M q)
    (hY : Y ∈ El ∧ c ∈ El ∧ d ∈ El ∧ c ≠ d ∧ adjF K Y c ∧ adjF K Y d)
    (kM : T.k (El.image σ) (σ M) = 2) (kY : T.k (El.image σ) (σ Y) = 2)
    (ne : p ≠ q' ∧ p ≠ p' ∧ q ≠ p' ∧ q ≠ q' ∧ q' ≠ p')
    (h1 : ∀ z, z ≠ p → z ≠ q → z ≠ M → Poss K M p q Y c d {p, q, z} → z = q' ∨ z = p')
    (h2 : ∀ z, z ≠ p → z ≠ q' → z ≠ q → Poss K M p q Y c d {p, q', z} → z = p')
    (h3 : ∀ z, z ≠ q → z ≠ p' → z ≠ p → Poss K M p q Y c d {q, p', z} → z = q') :
    (∀ f ∈ K ∪ {{M, p, q}, {Y, c, d}, {p, q, q'}, {p, q', p'}}, f.image σ ∈ T.faces) ∨
    (∀ f ∈ K ∪ {{M, p, q}, {Y, c, d}, {p, q, p'}, {q, p', q'}}, f.image σ ∈ T.faces) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY
  obtain ⟨n1, n2, n3, n4, n5⟩ := ne
  obtain ⟨eM, eM'⟩ := h.ear_face hK m1 m2 m3 m4 m5 m6 kM
  obtain ⟨eY, eY'⟩ := h.ear_face hK y1 y2 y3 y4 y5 y6 kY
  have hDE : ∀ c : Fin 13, c ∉ El → c ∈ Dl := by decide
  have H : ∀ f : Finset (Fin 13), f.image σ ∈ T.faces → Poss K M p q Y c d f := by
    intro f hf
    by_cases hfK : f ∈ K
    · exact .inl hfK
    · exact .inr ⟨fun i hi => by_contra fun hE => hfK (h.known hf (hDE i hE) hi),
        fun hm => (eM' f hf hm).resolve_left hfK, fun hy => (eY' f hf hy).resolve_left hfK⟩
  have e0 : ({p, q, M} : Finset (Fin 13)) = {M, p, q} := by ext; simp; tauto
  obtain ⟨z, z1, z2, z3, hz⟩ := across m4 m5.1 m6.1 (by rw [e0]; exact eM)
  have fin : ∀ f g : Finset (Fin 13), f.image σ ∈ T.faces → g.image σ ∈ T.faces →
      ∀ f' ∈ K ∪ {{M, p, q}, {Y, c, d}, f, g}, f'.image σ ∈ T.faces := by
    intro f g hf hg f' hf'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with hf' | rfl | rfl | rfl | rfl
    exacts [h.sub _ hf', eM, eY, hf, hg]
  rcases h1 z z1 z2 z3 (H _ hz) with rfl | rfl
  · left
    obtain ⟨w, w1, w2, w3, hw⟩ := across (a := p) (b := z) (c := q) n1 m4.symm n4 (by
      rw [Finset.pair_comm]; exact hz)
    obtain rfl := h2 w w1 w2 w3 (H _ hw)
    exact fin _ _ hz hw
  · right
    have e1 : ({q, z, p} : Finset (Fin 13)) = {p, q, z} := by ext; simp; tauto
    obtain ⟨w, w1, w2, w3, hw⟩ := across (a := q) (b := z) (c := p) n3 m4 n2 (by
      rw [e1]; exact hz)
    obtain rfl := h3 w w1 w2 w3 (H _ hw)
    exact fin _ _ hz hw

theorem good {x : Fin 6} (hx : x = 1 ∨ x = 2 ∨ x = 3) : Good (ringK x) := by
  unfold Good
  rcases hx with rfl | rfl | rfl <;> decide +kernel

/-- `M` and `Y` are the ears, and are not adjacent. -/
theorem Lab.exact (h : Lab T (ringK x) σ) (hx : x = 1 ∨ x = 2 ∨ x = 3)
    (hlow : ∃ y ∈ El, T.deg (σ y) = 4 ∧ ∀ i ∈ El, i ≠ y → 5 ≤ T.deg (σ i)) :
    ∃ y ∈ El, y ≠ 7 ∧ y ≠ S x ∧ ¬ adjF (ringK x) (S x) y ∧ T.k (El.image σ) (σ (S x)) = 2 ∧
      T.k (El.image σ) (σ y) = 2 ∧ ∀ i ∈ El, i ≠ y → 5 ≤ T.deg (σ i) := by
  obtain ⟨y, hy, dy, h5⟩ := hlow
  have c : ∀ j ∈ El, (Dl.filter (adjF (ringK x) j)).card =
      if j = 7 then 1 else if j = S x then 3 else 2 := by
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  have key : ∀ u ∈ El, T.k (El.image σ) (σ u) = 2 → u ≠ 7 ∧ (u = S x ∨ u = y) ∧
      (u = S x → u ≠ y) := by
    intro u hu hk
    have h1 := T.k_compl (El.image σ) (σ u)
    rw [h.k_ring, hk, c u hu] at h1
    have h2 := h5 u hu
    by_cases e : u = y
    · subst e
      rw [dy] at h1
      split_ifs at h1 with a b
      · omega
      · omega
      · exact ⟨a, .inr rfl, fun e => absurd e b⟩
    · have := h2 e
      split_ifs at h1 with a b
      · omega
      · exact ⟨a, .inl b, fun _ => e⟩
      · omega
  have sym : ∀ a b, adjF (ringK x) a b → adjF (ringK x) b a := fun a b ⟨h1, f, hf, h2, h3⟩ =>
    ⟨h1.symm, f, hf, h3, h2⟩
  obtain ⟨u, hu, v, hv, huv, hadj, k1, k2⟩ := h.ears (good hx)
  obtain ⟨u7, u1, u2⟩ := key u hu k1
  obtain ⟨v7, v1, v2⟩ := key v hv k2
  rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨v, hv, v7, huv.symm, hadj, k1, k2, h5⟩
  · exact ⟨u, hu, u7, huv, fun e => hadj (sym _ _ e), k2, k1, h5⟩
  · exact absurd rfl huv

/-- a drawing in which a vertex other than `Y` has degree at most four -/
theorem third_ear {L : Finset (Finset (Fin 13))} (hL : L.card = 22)
    (h : ∀ f ∈ L, f.image σ ∈ T.faces) (b : Fin 13) (hb : degF L b ≤ 4)
    (hd : 5 ≤ T.deg (σ b)) : False := by
  have := deg_iso (complete hL h) b; omega
theorem drawn {L L' : Finset (Finset (Fin 13))} (hL : L.card = 22)
    (h : ∀ f ∈ L, f.image σ ∈ T.faces) (e : L = L') : T.IsoTo L' := by
  subst e; exact ⟨σ, complete hL h⟩
end
end Ch5Pos

open Ch5Pos in
/-- **Chapter 5, "Positions in the ring".** -/
theorem ringPositions : RingPositions := by
  intro T x A r s _ hR hx
  obtain ⟨σ, h0, hr, hs⟩ := exists_perm hR
  have h := lab hR hx h0 hr hs
  have allE : ∀ v ∈ El, ∃ i, v = S i := by decide
  have hSE : ∀ i, S i ∈ El := by decide
  obtain ⟨y, hy, y7, yM, hadj, kM, kY, h5⟩ := h.exact hx (by
    obtain ⟨y, hy, h5⟩ := hR.low
    refine ⟨S y, hSE y, by rw [hs]; exact hy, fun v hv hne => ?_⟩
    obtain ⟨i, rfl⟩ := allE v hv
    rw [hs]; exact h5 i fun e => hne (by rw [e]))
  have hK := good hx
  rcases hx with rfl | rfl | rfl
  · -- `M = 8`
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 1 → ¬ adjF (ringK 1) (S 1) y → y = 12 ∨ y = 10 ∨ y = 11 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl | rfl
    · -- the middle vertex is `I`
      rcases quad h hK (M := 8) (p := 7) (q := 9) (Y := 12) (c := 11) (d := 7) (q' := 10)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact .inl (drawn (by decide +kernel) H (by decide +kernel))
      · exact (third_ear (by decide +kernel) H 10 (by decide +kernel)
          (h5 10 (by decide) (by decide))).elim
    · rcases quad h hK (M := 8) (p := 9) (q := 7) (Y := 10) (c := 9) (d := 11) (q' := 12)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 12 (by decide +kernel)
          (h5 12 (by decide) (by decide))).elim
    · -- opposite ears
      rcases quad h hK (M := 8) (p := 7) (q := 9) (Y := 11) (c := 10) (d := 12) (q' := 10)
        (p' := 12) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact .inr (.inl (drawn (by decide +kernel) H (by decide +kernel)))
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
  · -- `M = 9`
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 2 → ¬ adjF (ringK 2) (S 2) y → y = 11 ∨ y = 12 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl
    · rcases quad h hK (M := 9) (p := 10) (q := 8) (Y := 11) (c := 10) (d := 12) (q' := 7)
        (p' := 12) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
    · rcases quad h hK (M := 9) (p := 10) (q := 8) (Y := 12) (c := 11) (d := 7) (q' := 7)
        (p' := 11) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact .inr (.inr (drawn (by decide +kernel) H (by decide +kernel)))
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
  · -- `M = 10`: `I` would be opposite
    have : ∀ y ∈ El, y ≠ 7 → y ≠ S 3 → ¬ adjF (ringK 3) (S 3) y → y = 12 ∨ y = 8 := by
      decide +kernel
    rcases this y hy y7 yM hadj with rfl | rfl
    · rcases quad h hK (M := 10) (p := 11) (q := 9) (Y := 12) (c := 11) (d := 7) (q' := 8)
        (p' := 7) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 8 (by decide +kernel)
          (h5 8 (by decide) (by decide))).elim
    · rcases quad h hK (M := 10) (p := 9) (q := 11) (Y := 8) (c := 7) (d := 9) (q' := 12)
        (p' := 7) (by decide +kernel) (by decide +kernel) kM kY (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with H | H
      · exact (third_ear (by decide +kernel) H 7 (by decide +kernel)
          (h5 7 (by decide) (by decide))).elim
      · exact (third_ear (by decide +kernel) H 12 (by decide +kernel)
          (h5 12 (by decide) (by decide))).elim

end KeplerHand
