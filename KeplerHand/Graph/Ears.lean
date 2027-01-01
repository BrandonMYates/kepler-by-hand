module

public import KeplerHand.Graph.Count

/-! Chapter 2, Appendix A: ears of a triangulated polygon.

`s S u v` is the number of faces on the edge `uv` whose corners other than `u` lie in `S`. The
paper reads the ears off the leaves of the dual tree; here the same count of triangles against
diagonals is made directly. -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.SphereTri
variable {n : ℕ} (T : SphereTri n) (S : Finset (Fin n)) (u v : Fin n)

noncomputable def s (S : Finset (Fin n)) (u v : Fin n) : ℕ :=
  (T.faces.filter fun f => u ∈ f ∧ v ∈ f ∧ ∀ a ∈ f, a ≠ u → a ∈ S).card

theorem q_def : T.q S u = (T.faces.filter fun f => u ∈ f ∧ ∀ a ∈ f, a ≠ u → a ∈ S).card := by
  unfold q Ch2.pairs; congr 1; ext f; simp

variable {T S u v}

theorem two_at (h : T.Adj u v) : (T.faces.filter fun f => u ∈ f ∧ v ∈ f).card = 2 := by
  obtain ⟨hne, f, hf, hu, hv⟩ := h
  rw [← T.edge_two f hf {u, v} (by simp [Finset.insert_subset_iff, hu, hv]) (Finset.card_pair hne)]
  congr 1; ext g; simp [Finset.insert_subset_iff]

theorem s_le_two (h : T.Adj u v) : T.s S u v ≤ 2 := by
  rw [← two_at h]
  refine Finset.card_le_card fun f hf => ?_
  simp only [Finset.mem_filter] at hf ⊢; tauto

theorem s_symm (hu : u ∈ S) (hv : v ∈ S) : T.s S u v = T.s S v u := by
  unfold s; congr 1; ext f
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h, h1, h2, h3⟩ <;> refine ⟨h, h2, h1, fun a ha _ => ?_⟩
  · by_cases e : a = u
    · rwa [e]
    · exact h3 a ha e
  · by_cases e : a = v
    · rwa [e]
    · exact h3 a ha e

/-- the two faces on an edge -/
theorem thirds (h : T.Adj u v) : ∃ p r, p ≠ r ∧ p ≠ u ∧ p ≠ v ∧ r ≠ u ∧ r ≠ v ∧
    {u, v, p} ∈ T.faces ∧ {u, v, r} ∈ T.faces ∧
    (∀ f ∈ T.faces, u ∈ f → v ∈ f → f = {u, v, p} ∨ f = {u, v, r}) ∧
    ∀ z, ({u, v, z} : Finset (Fin n)) ∈ T.faces → z = p ∨ z = r := by
  obtain ⟨f, g, hfg, hS⟩ := Finset.card_eq_two.1 (two_at h)
  have hf : f ∈ T.faces.filter fun f => u ∈ f ∧ v ∈ f := by rw [hS]; simp
  have hg : g ∈ T.faces.filter fun f => u ∈ f ∧ v ∈ f := by rw [hS]; simp
  simp only [Finset.mem_filter] at hf hg
  have form : ∀ f ∈ T.faces, u ∈ f → v ∈ f → ∃ p, p ≠ u ∧ p ≠ v ∧ f = {u, v, p} := by
    intro f hf hu hv
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact absurd rfl h.1
    · exact ⟨b, h2.symm, h3.symm, rfl⟩
    · exact ⟨a, h1.symm, h3, by rw [Finset.pair_comm]⟩
  obtain ⟨p, p1, p2, rfl⟩ := form f hf.1 hf.2.1 hf.2.2
  obtain ⟨r, r1, r2, rfl⟩ := form g hg.1 hg.2.1 hg.2.2
  have hpr : p ≠ r := by rintro rfl; exact hfg rfl
  have all : ∀ f ∈ T.faces, u ∈ f → v ∈ f → f = {u, v, p} ∨ f = {u, v, r} := by
    intro f hf hu hv
    have : f ∈ T.faces.filter fun f => u ∈ f ∧ v ∈ f := Finset.mem_filter.2 ⟨hf, hu, hv⟩
    rw [hS] at this; simpa using this
  refine ⟨p, r, hpr, p1, p2, r1, r2, hf.1, hg.1, all, fun z hz => ?_⟩
  have hz' : z ≠ u ∧ z ≠ v := by
    have := T.card_face _ hz
    constructor <;> rintro rfl
    · have e : ({z, v, z} : Finset (Fin n)) = {z, v} := by ext; simp; tauto
      rw [e] at this; have := Finset.card_le_two (a := z) (b := v); omega
    · have e : ({u, z, z} : Finset (Fin n)) = {u, z} := by ext; simp
      rw [e] at this; have := Finset.card_le_two (a := u) (b := z); omega
  rcases all _ hz (by simp) (by simp) with e | e
  · left
    have : z ∈ ({u, v, p} : Finset (Fin n)) := by rw [← e]; simp
    simpa [hz'.1, hz'.2] using this
  · right
    have : z ∈ ({u, v, r} : Finset (Fin n)) := by rw [← e]; simp
    simpa [hz'.1, hz'.2] using this

theorem s_pos (hv : v ∈ S) {p : Fin n} (hp : p ∈ S) (hf : {u, v, p} ∈ T.faces) : 1 ≤ T.s S u v := by
  apply Finset.card_pos.2
  exact ⟨_, Finset.mem_filter.2 ⟨hf, by simp, by simp, by
    intro a ha hau; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact absurd rfl hau
    · exact hv
    · exact hp⟩⟩

theorem sum_s [DecidablePred (T.Adj u)] : ∑ v ∈ S.filter (T.Adj u), T.s S u v = 2 * T.q S u := by
  classical
  rw [q_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  unfold s
  simp_rw [Finset.card_filter _ T.faces]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  by_cases h : u ∈ f ∧ ∀ a ∈ f, a ≠ u → a ∈ S
  · rw [ite_eq_left h, ← Finset.card_filter]
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := Ch2.face_form T hf h.1
    rw [← Finset.card_pair h3]; congr 1; ext z
    have ha := h.2 a (by simp) h1.symm
    have hb := h.2 b (by simp) h2.symm
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hz⟩, _, h', _⟩
      rcases h' with rfl | h'
      · exact absurd rfl hz.1
      · exact h'
    · rintro (rfl | rfl)
      · exact ⟨⟨ha, h1, _, hf, by simp, by simp⟩, by simp, by simp, by simpa using h.2⟩
      · exact ⟨⟨hb, h2, _, hf, by simp, by simp⟩, by simp, by simp, by simpa using h.2⟩
  · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩

theorem q_erase (hne : v ≠ u) : T.q S u = T.q (S.erase v) u + T.s S u v := by
  classical
  rw [q_def, q_def, s, ← Finset.card_union_of_disjoint]
  · congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h, h1, h2⟩
      by_cases hv : v ∈ f
      · exact .inr ⟨h, h1, hv, h2⟩
      · exact .inl ⟨h, h1, fun a ha hau => ⟨fun e => hv (e ▸ ha), h2 a ha hau⟩⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, h1, _, h2⟩)
      · exact ⟨h, h1, fun a ha hau => (h2 a ha hau).2⟩
      · exact ⟨h, h1, h2⟩
  · rw [Finset.disjoint_left]
    intro f h h'
    simp only [Finset.mem_filter, Finset.mem_erase] at h h'
    exact (h.2.2 v h'.2.2.1 hne).1 rfl

theorem k_erase (h : T.Adj u v) (hv : v ∈ S) : T.k S u = T.k (S.erase v) u + 1 := by
  classical
  rw [k_eq_card, k_eq_card, Finset.filter_erase, Finset.card_erase_add_one]
  exact Finset.mem_filter.2 ⟨hv, h⟩

theorem k_lt_of_out (h : T.Adj u v) (hv : v ∉ S) : T.k S u < T.deg u := by
  have := T.k_compl S u
  have : 0 < T.k Sᶜ u := T.k_pos.2 ⟨v, by simpa using hv, h⟩
  omega

/-- If neither face on `uv` stays in `S`, then `v` is alone in its arc. -/
theorem k_of_s_zero (hw : T.w S u = 1) (h : T.Adj u v) (hv : v ∈ S) (hs : T.s S u v = 0) :
    T.k S u = 1 := by
  have a := k_erase h hv
  have b := T.q_erase (S := S) h.1.symm
  have c := T.k_eq S u
  by_contra hk
  have := T.one_le_w (S.erase v) u (by omega) (k_lt_of_out h (Finset.notMem_erase v S))
  have := T.k_eq (S.erase v) u
  omega

/-- If a face `uvp` in `S` has both edges at `u` on the boundary, then `u` is an ear. -/
theorem k_of_s_one {p : Fin n} (hw : T.w S u = 1) (hv : v ∈ S) (hp : p ∈ S)
    (hf : {u, v, p} ∈ T.faces) (hvp : v ≠ p) (h1 : T.Adj u v) (h2 : T.Adj u p)
    (hs : T.s S u v = 1) (hs' : T.s S u p = 1) : T.k S u = 2 := by
  have a := k_erase h1 hv
  have b := T.q_erase (S := S) h1.1.symm
  have c := T.k_eq S u
  have hp' : p ∈ S.erase v := Finset.mem_erase.2 ⟨hvp.symm, hp⟩
  have a' := k_erase h2 hp'
  have b' := T.q_erase (S := S.erase v) h2.1.symm
  have z : T.s (S.erase v) u p = 0 := by
    -- the face `uvp` is lost
    have : T.s (S.erase v) u p < T.s S u p := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨{u, v, p}, Finset.mem_filter.2 ⟨hf, by simp, by simp, ?_⟩, ?_⟩
        · intro a ha hau; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact absurd rfl hau
          · exact hv
          · exact hp
        · intro h
          exact Finset.notMem_erase v S ((Finset.mem_filter.1 h).2.2.2 v (by simp) h1.1.symm)
      · intro f hf
        simp only [Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, hf.2.1, hf.2.2.1, fun a ha hau => Finset.mem_of_mem_erase (hf.2.2.2 a ha hau)⟩
    omega
  by_contra hk
  have := T.one_le_w ((S.erase v).erase p) u (by omega) (k_lt_of_out h2 (Finset.notMem_erase _ _))
  have := T.k_eq ((S.erase v).erase p) u
  omega

/-- **Ears.** A triangulated polygon on the vertex set `S` has two vertices of degree two. -/
theorem two_ears (hχ : T.chi S = 2) (hw : ∀ u ∈ S, T.w S u = 1) (hk : ∀ u ∈ S, 2 ≤ T.k S u) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ T.k S u = 2 ∧ T.k S v = 2 := by
  classical
  by_contra hcon
  push Not at hcon
  set F := T.faces.filter fun f => (f ∩ S).card = 3 with hF
  have hFφ : F.card = T.facesMeet S 3 := rfl
  have hx := T.x_eq S
  rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one] at hx
  have hsum := T.sum_k S
  unfold chi at hχ
  have hFS : ∀ f ∈ F, f ∈ T.faces ∧ f ⊆ S := by
    intro f hf
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    refine ⟨h1, ?_⟩
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := f) (s₂ := S))
      (by rw [h2, T.card_face f h1])
    rw [← this]; exact Finset.inter_subset_right
  -- ordered boundary edges
  let P := (S ×ˢ S).filter fun e => T.Adj e.1 e.2 ∧ T.s S e.1 e.2 = 1
  have hs1 : ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → T.s S u v = 1 ∨ T.s S u v = 2 := by
    intro u hu v hv h
    have := s_le_two (S := S) h
    have : T.s S u v ≠ 0 := fun h0 => by
      have := k_of_s_zero (hw u hu) h hv h0; have := hk u hu; omega
    omega
  have hP : ∀ u ∈ S, ((S.filter (T.Adj u)).filter fun v => T.s S u v = 1).card = 2 := by
    intro u hu
    have h1 := T.sum_s (S := S) (u := u)
    have h2 := T.k_eq_card S u
    have h3 := T.k_eq S u
    rw [hw u hu] at h3
    have h4 : ∑ v ∈ S.filter (T.Adj u), (T.s S u v + if T.s S u v = 1 then 1 else 0)
        = ∑ v ∈ S.filter (T.Adj u), 2 := Finset.sum_congr rfl fun v hv => by
      rw [Finset.mem_filter] at hv
      rcases hs1 u hu v hv.1 hv.2 with h | h <;> simp [h]
    rw [Finset.sum_add_distrib, h1, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, ← h2] at h4
    omega
  have hPc : P.card = 2 * S.card := by
    have : P.card = ∑ u ∈ S, ((S.filter (T.Adj u)).filter fun v => T.s S u v = 1).card := by
      simp only [P, Finset.card_filter, Finset.sum_product, Finset.sum_filter, ite_and]
    rw [this, Finset.sum_congr rfl hP, Finset.sum_const, smul_eq_mul, mul_comm]
  have hPf : ∑ f ∈ F, (P.filter fun e => e.1 ∈ f ∧ e.2 ∈ f).card = P.card := by
    simp_rw [Finset.card_filter _ P]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter]
    obtain ⟨he, h1, h2⟩ := Finset.mem_filter.1 he
    rw [← h2]; unfold s; congr 1; ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, h3, h4⟩; exact ⟨(hFS f h).1, h3, h4, fun a ha _ => (hFS f h).2 ha⟩
    · rintro ⟨h, h3, h4, h5⟩
      refine ⟨Finset.mem_filter.2 ⟨h, ?_⟩, h3, h4⟩
      have : f ⊆ S := fun a ha => by
        by_cases hu : a = e.1
        · rw [hu]; exact (Finset.mem_product.1 he).1
        · exact h5 a ha hu
      rw [Finset.inter_eq_left.2 this, T.card_face f h]
  -- boundary edges in one face
  have hbd : ∀ f ∈ F, (P.filter fun e => e.1 ∈ f ∧ e.2 ∈ f).card ≤
      2 + 2 * (f.filter fun u => T.k S u = 2).card := by
    intro f hf
    obtain ⟨hfT, hfS⟩ := hFS f hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (T.card_face f hfT)
    have ha : a ∈ S := hfS (by simp)
    have hb : b ∈ S := hfS (by simp)
    have hc : c ∈ S := hfS (by simp)
    have ab : T.Adj a b := ⟨hab, _, hfT, by simp, by simp⟩
    have ac : T.Adj a c := ⟨hac, _, hfT, by simp, by simp⟩
    have bc : T.Adj b c := ⟨hbc, _, hfT, by simp, by simp⟩
    have e : (P.filter fun e => e.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ e.2 ∈ ({a, b, c} : Finset (Fin n))).card
        ≤ 2 * ((if T.s S a b = 1 then 1 else 0) + (if T.s S a c = 1 then 1 else 0)
          + if T.s S b c = 1 then 1 else 0) := by
      have : (P.filter fun e => e.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ e.2 ∈ ({a, b, c} : Finset (Fin n)))
          ⊆ ((if T.s S a b = 1 then {(a, b), (b, a)} else ∅) ∪
            (if T.s S a c = 1 then {(a, c), (c, a)} else ∅)) ∪
            (if T.s S b c = 1 then {(b, c), (c, b)} else ∅) := by
        rintro ⟨x, y⟩ h
        simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_product] at h
        obtain ⟨⟨⟨hx, hy⟩, hxy, h1⟩, h2, h3⟩ := h
        have sab := T.s_symm ha hb
        have sac := T.s_symm ha hc
        have sbc := T.s_symm hb hc
        simp only [Finset.mem_union]
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy.1
          | (left; left; rw [ite_eq_left (by omega)]; simp)
          | (left; right; rw [ite_eq_left (by omega)]; simp)
          | (right; rw [ite_eq_left (by omega)]; simp)
      refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
      have key : ∀ (p : Prop) [Decidable p] (x y : Fin n × Fin n),
          (if p then ({x, y} : Finset (Fin n × Fin n)) else ∅).card ≤ 2 * if p then 1 else 0 := by
        intro p _ x y; split_ifs
        · exact Finset.card_le_two
        · simp
      have h1 := Finset.card_union_le (if T.s S a b = 1 then {(a, b), (b, a)} else ∅)
        (if T.s S a c = 1 then ({(a, c), (c, a)} : Finset (Fin n × Fin n)) else ∅)
      have h2 := key (T.s S a b = 1) (a, b) (b, a)
      have h3 := key (T.s S a c = 1) (a, c) (c, a)
      have h4 := key (T.s S b c = 1) (b, c) (c, b)
      omega
    refine e.trans ?_
    have hbac : ({b, a, c} : Finset (Fin n)) ∈ T.faces := by
      convert hfT using 1; ext; simp; tauto
    have hcab : ({c, a, b} : Finset (Fin n)) ∈ T.faces := by
      convert hfT using 1; ext; simp; tauto
    have e1 : T.s S a b = 1 → T.s S a c = 1 → T.k S a = 2 :=
      k_of_s_one (hw a ha) hb hc hfT hbc ab ac
    have e2 : T.s S a b = 1 → T.s S b c = 1 → T.k S b = 2 := fun h h' =>
      k_of_s_one (hw b hb) ha hc hbac hac ab.symm bc (by rw [← s_symm ha hb]; exact h) h'
    have e3 : T.s S a c = 1 → T.s S b c = 1 → T.k S c = 2 := fun h h' =>
      k_of_s_one (hw c hc) ha hb hcab hab ac.symm bc.symm (by rw [← s_symm ha hc]; exact h)
        (by rw [← s_symm hb hc]; exact h')
    rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    by_cases h1 : T.s S a b = 1 <;> by_cases h2 : T.s S a c = 1 <;> by_cases h3 : T.s S b c = 1 <;>
      simp [h1, h2, h3, e1, e2, e3] <;> simp_all <;> omega
  -- at most one ear, in one face
  have hears : ∑ f ∈ F, (f.filter fun u => T.k S u = 2).card ≤ 1 := by
    have : ∑ f ∈ F, (f.filter fun u => T.k S u = 2).card
        = ∑ u ∈ S.filter (fun u => T.k S u = 2), T.q S u := by
      have h1 : ∀ f ∈ F, (f.filter fun u => T.k S u = 2).card
          = ∑ u ∈ S.filter (fun u => T.k S u = 2), if u ∈ f then 1 else 0 := by
        intro f hf
        rw [← Finset.card_filter]; congr 1; ext z
        have := @(hFS f hf).2 z
        simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← T.cnt_three S u (Finset.mem_filter.1 hu).1, ← Finset.card_filter, hF,
        Finset.filter_filter]
      unfold cnt; congr 1; ext f; simp only [Finset.mem_filter]; tauto
    rw [this]
    have hq : ∀ u ∈ S.filter (fun u => T.k S u = 2), T.q S u = 1 := by
      intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      have := T.k_eq S u; rw [hw u h1] at this; omega
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
    exact hcon a h1 b h3 hne h2 h4
  have := Finset.sum_le_sum hbd
  rw [hPf, hPc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at this
  omega

/-- Two ears of a connected polygon with at least four vertices are not adjacent. -/
theorem ears_apart (hc : T.Conn S) (h4 : 4 ≤ S.card) (hw : ∀ u ∈ S, T.w S u = 1)
    (hu : u ∈ S) (hv : v ∈ S) (h2 : T.k S u = 2) (h3 : T.k S v = 2) :
    ¬ T.Adj u v := by
  classical
  intro huv
  have ear : ∀ a ∈ S, T.k S a = 2 → ∀ b ∈ S, T.Adj a b → 1 ≤ T.s S a b ∧ T.s S a b ≤ 1 := by
    intro a ha h b hb hab
    have h1 : T.s S a b ≠ 0 := fun h0 => by
      have := k_of_s_zero (hw a ha) hab hb h0; omega
    have := T.q_erase (S := S) (u := a) (v := b) hab.1.symm
    have := T.k_eq S a; rw [hw a ha] at this
    omega
  obtain ⟨p, r, hpr, p1, p2, r1, r2, f1, f2, hall, -⟩ := thirds huv
  have : ∃ z ∈ S, z ≠ u ∧ z ≠ v ∧ {u, v, z} ∈ T.faces := by
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (ear u hu h2 v hv huv).1
    obtain ⟨h1, hf1, hf2, h5⟩ := Finset.mem_filter.1 hf
    rcases hall f h1 hf1 hf2 with rfl | rfl
    · exact ⟨p, h5 p (by simp) p1, p1, p2, f1⟩
    · exact ⟨r, h5 r (by simp) r1, r1, r2, f2⟩
  obtain ⟨z, hz, zu, zv, hf⟩ := this
  have uz : T.Adj u z := ⟨zu.symm, _, hf, by simp, by simp⟩
  have vz : T.Adj v z := ⟨zv.symm, _, hf, by simp, by simp⟩
  have hz2 : T.k S z = 2 := by
    refine k_of_s_one (hw z hz) hu hv ?_ huv.1 uz.symm vz.symm ?_ ?_
    · convert hf using 1; ext; simp; tauto
    · have := ear u hu h2 z hz uz; rw [s_symm hz hu]; omega
    · have := ear v hv h3 z hz vz; rw [s_symm hz hv]; omega
  have nb : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → b ≠ c → T.Adj a b → T.Adj a c → T.k S a = 2 →
      ∀ d ∈ S, T.Adj a d → d = b ∨ d = c := by
    intro a b c _ hb hc hbc hab hac h d hd had
    rw [k_eq_card] at h
    have := Finset.eq_of_subset_of_card_le (s := {b, c}) (t := S.filter (T.Adj a)) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [*]) (by rw [h, Finset.card_pair hbc])
    have hd' : d ∈ S.filter (T.Adj a) := Finset.mem_filter.2 ⟨hd, had⟩
    rw [← this] at hd'; simpa using hd'
  have := hc.2 {u, v, z} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                             rcases hx with rfl | rfl | rfl <;> assumption) (by simp) (by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · have := nb _ _ _ hu hv hz zv.symm huv uz h2 b hb hab; tauto
    · have := nb _ _ _ hv hu hz zu.symm huv.symm vz h3 b hb hab; tauto
    · have := nb _ _ _ hz hu hv huv.1 uz.symm vz.symm hz2 b hb hab; tauto)
  have h5 := Finset.card_le_three (a := u) (b := v) (c := z)
  rw [this] at h5; omega

end KeplerHand.SphereTri
