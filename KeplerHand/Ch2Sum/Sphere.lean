module

public import KeplerHand.Contracts.Ch2Sum

/-! Chapter 2, section 2: summation over the sphere (`SphereSum`) and formula (5) (`Sum5`). -/

@[expose] public section

open scoped BigOperators
namespace KeplerHand.Ch2
variable {n : ℕ}

theorem ang_symm (a b c : ℝ) : ang a b c = ang a c b := by
  unfold ang; rw [mul_comm b c, mul_comm (Real.sqrt _)]
theorem sgnAng_symm (a b c : ℝ) : sgnAng a b c = sgnAng a c b := by
  unfold sgnAng; rw [ang_symm b c a, ang_symm c a b, ang_symm a b c]; ring
theorem dot_symm (p : Fin n → V3) (i j) : dot p i j = dot p j i := real_inner_comm _ _
theorem angAt_symm (p : Fin n → V3) (i j k) : angAt p i j k = angAt p i k j := by
  unfold angAt; rw [ang_symm, dot_symm p j k, dot_symm p i j, dot_symm p k i]
theorem sgnAt_symm (p : Fin n → V3) (i j k) : sgnAt p i j k = sgnAt p i k j := by
  unfold sgnAt; rw [sgnAng_symm, dot_symm p j k, dot_symm p i j, dot_symm p k i]

/-- the half sum over ordered pairs of the other two corners -/
theorem half_sum {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (g : Fin n → Fin n → ℝ) (hg : g a b = g b a) :
    (∑ x ∈ ({v, a, b} : Finset (Fin n)).erase v,
      ∑ y ∈ (({v, a, b} : Finset (Fin n)).erase v).erase x, g x y) / 2 = g a b := by
  have h1 : ({v, a, b} : Finset (Fin n)).erase v = {a, b} := by
    rw [Finset.erase_insert]; simp [hva, hvb]
  have h2 : ({a, b} : Finset (Fin n)).erase a = {b} := by
    rw [Finset.erase_insert]; simp [hab]
  have h3 : ({a, b} : Finset (Fin n)).erase b = {a} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simp [hab.symm]
  rw [h1, Finset.sum_pair hab, h2, h3, Finset.sum_singleton, Finset.sum_singleton, ← hg]; ring

theorem faceAng_eq (p : Fin n → V3) {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) :
    faceAng p v {v, a, b} = angAt p v a b :=
  half_sum hva hvb hab (fun x y => angAt p v x y) (angAt_symm p v a b)

theorem price_symm (a b c : Lab) : price a b c = price a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem facePrice_eq (l : Fin n → Lab) {v a b : Fin n} (hva : v ≠ a) (hvb : v ≠ b)
    (hab : a ≠ b) : facePrice l v {v, a, b} = price (l v) (l a) (l b) :=
  half_sum hva hvb hab (fun x y => price (l v) (l x) (l y)) (price_symm _ _ _)

theorem rot1 (i j k : Fin n) : ({i, j, k} : Finset (Fin n)) = {j, k, i} := by
  ext x; simp; tauto
theorem rot2 (i j k : Fin n) : ({i, j, k} : Finset (Fin n)) = {k, i, j} := by
  ext x; simp; tauto

theorem face_form (T : SphereTri n) {f v} (hf : f ∈ T.faces) (hv : v ∈ f) :
    ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ f = {v, a, b} := by
  have h := T.card_face f hf
  have h2 : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, h]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ f.erase v := by rw [he]; simp
  have hb : b ∈ f.erase v := by rw [he]; simp
  refine ⟨a, b, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm, hab, ?_⟩
  rw [← he, Finset.insert_erase hv]

/-- the third vertices of the two faces at an edge -/
theorem third_two (T : SphereTri n) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : ({a, b, c} : Finset (Fin n)) ∈ T.faces) :
    ∃ d, d ≠ c ∧ d ≠ a ∧ d ≠ b ∧ ({a, b, d} : Finset (Fin n)) ∈ T.faces ∧
      ∀ x, x ≠ a → x ≠ b → ({a, b, x} : Finset (Fin n)) ∈ T.faces → x = c ∨ x = d := by
  have h2 := T.edge_two _ hf {a, b} (by intro x; simp; tauto) (Finset.card_pair hab)
  obtain ⟨g, g', hgg, he⟩ := Finset.card_eq_two.1 h2
  have mem : ∀ x, x ≠ a → x ≠ b → (({a, b, x} : Finset (Fin n)) ∈ T.faces ↔
      ({a, b, x} : Finset (Fin n)) = g ∨ ({a, b, x} : Finset (Fin n)) = g') := by
    intro x _ _
    have : ({a, b, x} : Finset (Fin n)) ∈ T.faces.filter (({a, b} : Finset (Fin n)) ⊆ ·) ↔
      ({a, b, x} : Finset (Fin n)) ∈ T.faces := by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, by intro y; simp; tauto⟩⟩
    rw [← this, he]; simp
  have third : ∀ g ∈ T.faces.filter (({a, b} : Finset (Fin n)) ⊆ ·),
      ∃ d, d ≠ a ∧ d ≠ b ∧ g = {a, b, d} := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := face_form T hg.1 (hg.2 (by simp : a ∈ ({a, b} : Finset _)))
    have hb : b ∈ ({a, x, y} : Finset (Fin n)) := hg.2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h | rfl | rfl
    · exact absurd h.symm hab
    · exact ⟨y, hy.symm, hxy.symm, rfl⟩
    · exact ⟨x, hx.symm, hxy, by ext z; simp; tauto⟩
  have inj : ∀ x y, x ≠ a → x ≠ b → ({a, b, x} : Finset (Fin n)) = {a, b, y} → x = y := by
    intro x y hx hy h
    have : x ∈ ({a, b, y} : Finset (Fin n)) := by rw [← h]; simp
    simpa [hx, hy] using this
  obtain ⟨d, hda, hdb, hd⟩ := third g (by rw [he]; simp)
  obtain ⟨d', hda', hdb', hd'⟩ := third g' (by rw [he]; simp)
  have hdf : ({a, b, d} : Finset (Fin n)) ∈ T.faces := (mem d hda hdb).2 (Or.inl hd.symm)
  have hdf' : ({a, b, d'} : Finset (Fin n)) ∈ T.faces := (mem d' hda' hdb').2 (Or.inr hd'.symm)
  have hdd : d ≠ d' := by rintro rfl; exact hgg (hd.trans hd'.symm)
  have all : ∀ x, x ≠ a → x ≠ b → ({a, b, x} : Finset (Fin n)) ∈ T.faces → x = d ∨ x = d' := by
    intro x hx hy h
    rcases (mem x hx hy).1 h with h | h
    · exact Or.inl (inj _ _ hx hy (h.trans hd))
    · exact Or.inr (inj _ _ hx hy (h.trans hd'))
  rcases all c hac.symm hbc.symm hf with rfl | rfl
  · exact ⟨d', hdd.symm, hda', hdb', hdf', all⟩
  · exact ⟨d, hdd, hda, hdb, hdf, fun x h1 h2 h3 => (all x h1 h2 h3).symm⟩

/-- the edge term at the corner `v` of `f` -/
noncomputable def edgeTerm (p : Fin n → V3) (C : Fin n → Fin n → ℝ) (v : Fin n)
    (f : Finset (Fin n)) : ℝ :=
  (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, C a b * sgnAt p v a b) / 2

theorem edge_sum_nonneg (p : Fin n → V3) (T : SphereTri n) (hT : IsHullTri p T)
    (C : Fin n → Fin n → ℝ) (h0 : ∀ a b, 0 ≤ C a b) :
    0 ≤ ∑ f ∈ T.faces, ∑ v ∈ f, edgeTerm p C v f := by
  classical
  have key : ∀ f ∈ T.faces, ∑ v ∈ f, (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a,
      C a b * sgnAt p v a b) = ∑ a, ∑ b, ∑ v,
        if a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ f = {a, b, v} then C a b * sgnAt p v a b else 0 := by
    intro f hf
    have e1 : ∀ v, v ∈ f → (∑ a ∈ f.erase v, ∑ b ∈ (f.erase v).erase a, C a b * sgnAt p v a b)
        = ∑ a, ∑ b, if a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ f = {a, b, v} then C a b * sgnAt p v a b
          else 0 := by
      intro v hv
      rw [← Finset.sum_subset (Finset.subset_univ (f.erase v))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_subset (Finset.subset_univ ((f.erase v).erase a))]
        · refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_erase] at ha hb
          rw [ite_eq_left]
          refine ⟨fun h => hb.1 h.symm, fun h => ha.1 h.symm, fun h => hb.2.1 h.symm, ?_⟩
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl)
            exacts [ha.2, hb.2.2, hv]
          · rw [T.card_face f hf, Finset.card_eq_three.2 ⟨a, b, v, fun h => hb.1 h.symm, ha.1, hb.2.1, rfl⟩]
        · intro b _ hb
          rw [ite_eq_right]
          rintro ⟨h1, h2, h3, h4⟩
          apply hb
          simp only [Finset.mem_erase]
          exact ⟨h1.symm, h3.symm, by rw [h4]; simp⟩
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        rw [ite_eq_right]
        rintro ⟨h1, h2, h3, h4⟩
        apply ha
        simp only [Finset.mem_erase]
        exact ⟨h2.symm, by rw [h4]; simp⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_subset (Finset.subset_univ f)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · intro v _ hv
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3, h4⟩
      exact hv (by rw [h4]; simp)
  have e2 : ∑ f ∈ T.faces, ∑ v ∈ f, edgeTerm p C v f =
      (∑ a, ∑ b, ∑ v, ∑ f ∈ T.faces,
        if a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ f = {a, b, v} then C a b * sgnAt p v a b else 0) / 2 := by
    unfold edgeTerm
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_congr rfl key, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [e2]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  have e3 : ∀ v, (∑ f ∈ T.faces,
        if a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ f = {a, b, v} then C a b * sgnAt p v a b else 0) =
      if a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ ({a, b, v} : Finset (Fin n)) ∈ T.faces
        then C a b * sgnAt p v a b else 0 := by
    intro v
    by_cases h : a ≠ b ∧ v ≠ a ∧ v ≠ b
    · simp only [h.1, h.2.1, h.2.2, ne_eq, not_false_eq_true, true_and]
      rw [Finset.sum_ite_eq']
    · rw [ite_eq_right (by tauto)]
      apply Finset.sum_eq_zero; intro f _; rw [ite_eq_right (by tauto)]
  simp_rw [e3]
  by_cases hex : ∃ c, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset (Fin n)) ∈ T.faces
  · obtain ⟨c, hab, hca, hcb, hf⟩ := hex
    obtain ⟨d, hdc, hda, hdb, hf', hall⟩ := third_two T hab hca.symm hcb.symm hf
    rw [← Finset.sum_subset (Finset.subset_univ {c, d})]
    · rw [Finset.sum_pair hdc.symm, ite_eq_left ⟨hab, hca, hcb, hf⟩, ite_eq_left ⟨hab, hda, hdb, hf'⟩,
        ← mul_add]
      exact mul_nonneg (h0 a b) (hT.signed a b c d hab hdc.symm hca hcb hda hdb hf hf')
    · intro x _ hx
      rw [ite_eq_right]
      rintro ⟨_, h1, h2, h3⟩
      apply hx
      simpa using hall x h1 h2 h3
  · apply Finset.sum_nonneg; intro v _
    rw [ite_eq_right (fun h => hex ⟨v, h⟩)]

theorem sphereSum : SphereSum := by
  classical
  intro n p T hT W P C h0 hs hloc
  have e1 : ∑ v, (W v * (2 * Real.pi - T.deg v * Astar) + ∑ f ∈ T.faces.filter (v ∈ ·), P v f)
      = ∑ f ∈ T.faces, ∑ v ∈ f, (W v * (faceAng p v f - Astar) + P v f) := by
    have : ∀ v, W v * (2 * Real.pi - T.deg v * Astar) + ∑ f ∈ T.faces.filter (v ∈ ·), P v f
        = ∑ f ∈ T.faces.filter (v ∈ ·), (W v * (faceAng p v f - Astar) + P v f) := by
      intro v
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hT.angle_sum v,
        Finset.sum_const, nsmul_eq_mul]
      rfl
    simp_rw [this, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  rw [e1]
  refine (edge_sum_nonneg p T hT C h0).trans (Finset.sum_le_sum fun f hf => ?_)
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 (T.card_face f hf)
  have h := hloc i j k hij hjk hik hf
  have sum3 : ∀ F : Fin n → ℝ, ∑ v ∈ ({i, j, k} : Finset (Fin n)), F v = F i + F j + F k := by
    intro F
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]; ring
  have E : ∀ v a b : Fin n, v ≠ a → v ≠ b → a ≠ b →
      edgeTerm p C v {v, a, b} = C a b * sgnAt p v a b := fun v a b h1 h2 h3 =>
    half_sum h1 h2 h3 (fun x y => C x y * sgnAt p v x y) (by rw [hs, sgnAt_symm])
  rw [sum3, sum3]
  have a1 := faceAng_eq p hij hik hjk
  have a2 := faceAng_eq p hjk hij.symm hik.symm
  have a3 := faceAng_eq p hik.symm hjk.symm hij
  have b1 := E i j k hij hik hjk
  have b2 := E j k i hjk hij.symm hik.symm
  have b3 := E k i j hik.symm hjk.symm hij
  rw [← rot1] at a2 b2
  rw [← rot2] at a3 b3
  rw [a1, a2, a3, b1, b2, b3]
  linarith

/-! ### Formula (5) -/

theorem norm_dir {p : Fin n → V3} (hp : IsLocal p) (i) : ‖dir p i‖ = 1 := by
  have := hp.one_le i
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

theorem dot_le_ct {p : Fin n → V3} (hp : IsLocal p) {i j} (h : i ≠ j) :
    dot p i j ≤ ct (lift p i) (lift p j) := by
  have h1 := hp.one_le i
  have h2 := hp.one_le j
  have h3 := hp.sep i j h
  have e : dot p i j = inner ℝ (p i) (p j) / (‖p i‖ * ‖p j‖) := by
    unfold dot dir
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  have h4 : 1 ≤ ‖p i‖ ^ 2 - 2 * inner ℝ (p i) (p j) + ‖p j‖ ^ 2 := by
    rw [← norm_sub_sq_real, ← dist_eq_norm]; nlinarith
  unfold ct contact lift
  rw [e, show 1 + (‖p i‖ - 1) = ‖p i‖ by ring, show 1 + (‖p j‖ - 1) = ‖p j‖ by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < ‖p i‖ * ‖p j‖ := by positivity
  nlinarith

theorem abs_dot_le {p : Fin n → V3} (hp : IsLocal p) (i j) : -1 ≤ dot p i j := by
  have := abs_real_inner_le_norm (dir p i) (dir p j)
  rw [norm_dir hp, norm_dir hp, one_mul] at this
  exact (abs_le.1 this).1

theorem neg_one_lt {a b c : ℝ} (ha : -1 ≤ a) (h : 0 < gramD a b c) : -1 < a := by
  rcases ha.lt_or_eq with h1 | h1
  · exact h1
  · subst h1; unfold gramD at h; nlinarith [sq_nonneg (b + c)]

theorem ch2sum_gramD_rot (a b c : ℝ) : gramD a b c = gramD b c a := by unfold gramD; ring

theorem lam_symm (j k : Lab) (b c : ℝ) : lam j k b c = lam k j c b := by
  cases j <;> cases k <;> simp only [lam] <;> first | rfl | (rw [add_comm b c]; try ring_nf)

theorem Cedge_symm (j k : Lab) (b c t : ℝ) : Cedge j k b c t = Cedge k j c b t := by
  unfold Cedge; rw [lam_symm, add_comm (W j b)]

theorem lift_nonneg {p : Fin n → V3} (hp : IsLocal p) (i) : 0 ≤ lift p i := by
  have := hp.one_le i; unfold lift; linarith
theorem lift_le {p : Fin n → V3} (hp : IsLocal p) (i) : lift p i ≤ 0.26 := by
  have := hp.le i; unfold lift; linarith

theorem lift3 {p : Fin n → V3} (hp : IsLocal p) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : lift p i + lift p j + lift p k ≤ U p := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j, k} : Finset (Fin n)))
    (f := lift p) (fun x _ _ => lift_nonneg hp x)
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at this
  unfold U; linarith

theorem sum_deg (T : SphereTri n) : ∑ v, T.deg v + 12 = 6 * n := by
  classical
  have h : ∑ v, T.deg v = 3 * T.faces.card := by
    unfold SphereTri.deg
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
    intro f hf
    rw [← T.card_face f hf]; congr 1; ext; simp
  have := T.card_faces
  omega

theorem sum_Y (T : SphereTri n) : ∑ v, Y (T.deg v) = B n := by
  have h := sum_deg T
  have h' : (∑ v, (T.deg v : ℝ)) + 12 = 6 * n := by exact_mod_cast h
  unfold Y B
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, show (∑ v, (T.deg v : ℝ)) = 6 * n - 12 by linarith]
  ring

theorem sum5 (hloc : TriangleIneq) : Sum5 := by
  classical
  intro n p T l hp hT hU hl
  have h := sphereSum n p T hT (fun v => W (l v) (lift p v))
    (fun v f => facePrice l v f * lift p v)
    (fun a b => Cedge (l a) (l b) (lift p a) (lift p b) (dot p a b))
    (fun a b => le_max_right _ _) (fun a b => by rw [Cedge_symm, dot_symm]) (by
      intro i j k hij hjk hik hf
      have hh := hT.height i j k hij hjk hik hf
      have h3 := lift3 hp hij hjk hik
      have g1 := hh.1
      have g2 := g1; rw [ch2sum_gramD_rot] at g2
      have g3 := g2; rw [ch2sum_gramD_rot] at g3
      have := hloc (l i) (l j) (l k) (lift p i) (lift p j) (lift p k) (dot p j k) (dot p k i)
        (dot p i j) (hl i j k hij hjk hik hf)
        ⟨lift_nonneg hp i, lift_le hp i, lift_nonneg hp j, lift_le hp j, lift_nonneg hp k,
          lift_le hp k, h3.trans hU⟩
        (neg_one_lt (abs_dot_le hp _ _) g1) (neg_one_lt (abs_dot_le hp _ _) g2)
        (neg_one_lt (abs_dot_le hp _ _) g3)
        (dot_le_ct hp hjk) (dot_le_ct hp hik.symm) (dot_le_ct hp hij) hh
      have p1 := facePrice_eq l hij hik hjk
      have p2 := facePrice_eq l hjk hij.symm hik.symm
      have p3 := facePrice_eq l hik.symm hjk.symm hij
      rw [← rot1] at p2
      rw [← rot2] at p3
      simp only [p1, p2, p3]
      unfold R term at this
      unfold angAt sgnAt
      linarith)
  have e : ∀ v, (W (l v) (lift p v) * (2 * Real.pi - T.deg v * Astar)
      + ∑ f ∈ T.faces.filter (v ∈ ·), facePrice l v f * lift p v)
      = Mstar T l v * lift p v - ((wt (l v) - 1) * Y (T.deg v) + Y (T.deg v)) := by
    intro v
    rw [← Finset.sum_mul]
    unfold Mstar W Y; ring
  simp only [e] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_Y] at h
  linarith

end KeplerHand.Ch2
