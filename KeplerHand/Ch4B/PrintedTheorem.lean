module

public import KeplerHand.Ch4B.PrintedTables

/-! The last sentence of the theorem of Section 4: "At equality only the two hexagons in (F9) can occur."
The vertices of the triangulation get the letters of (F1). The triangulation is (F1) with the edge `bd`
flipped (to `ei`) or with `Dd` flipped (to `eE`), and the rows `v = 2`, `v = 3` of (F9) name its vertices
`P, Q, X, Y, S₀, …, S₅, D, M, E`, for which its faces are those listed in Section 6.2. -/

@[expose] public section

namespace KeplerHand
namespace PrintedHexagon
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The faces (F1), in the printed order. -/
def F1 (a A x c C b B i I d D e E : α) : Finset (Finset α) :=
  {{a, c, x}, {a, b, c}, {a, b, e}, {B, a, e}, {B, C, a}, {C, a, x}, {A, c, x}, {A, C, x},
   {b, c, i}, {b, d, e}, {B, D, e}, {B, C, I}, {A, c, i}, {b, d, i}, {D, d, e}, {B, D, I},
   {A, C, I}, {A, E, i}, {E, d, i}, {D, E, d}, {D, E, I}, {A, E, I}}

/-- Flip the edge `XY` with opposites `P, Q`: the faces `XYP, XYQ` are replaced by `PQX, PQY`. -/
def flipEdge (F : Finset (Finset α)) (X Y P Q : α) : Finset (Finset α) :=
  (F \ {{X, Y, P}, {X, Y, Q}}) ∪ {{P, Q, X}, {P, Q, Y}}

/-- The names `S₀, …, S₅`, with the indices read modulo six. -/
def six (s₀ s₁ s₂ s₃ s₄ s₅ : α) : ZMod 6 → α := fun k => (![s₀, s₁, s₂, s₃, s₄, s₅] : Fin 6 → α) k
omit [DecidableEq α] [DecidableEq β] in
theorem six_map (f : α → β) (p q r s t u : α) :
    (fun k => f (six p q r s t u k)) = six (f p) (f q) (f r) (f s) (f t) (f u) := by
  funext k; change Fin 6 at k; fin_cases k <;> rfl

/-- Section 6.2, first item, for `(Z, j)`: `PZS_j, QZS_{2j}, ZS_jS_{2j}, PS₀S_j, QS₃S_{2j}`. -/
def side (P Q Z : α) (S : ZMod 6 → α) (j : ZMod 6) : Finset (Finset α) :=
  {{P, Z, S j}, {Q, Z, S (2 * j)}, {Z, S j, S (2 * j)}, {P, S 0, S j}, {Q, S 3, S (2 * j)}}

/-- The faces of the hexagon with `v = 2` or `3`, as listed in Section 6.2: `PQX, PQY`; the faces for
`(Z, j) = (X, 1), (Y, -1)`; at `D` the edges from `S₀` to `S_v`, at `E` those from `S₃` to `S₀`;
`MDS₀, MES₀, MDS_v, MES₃`, and `MS₂S₃` if `v = 2`. -/
def faces (v : ℕ) (P Q X Y : α) (S : ZMod 6 → α) (D M E : α) : Finset (Finset α) :=
  {{P, Q, X}, {P, Q, Y}} ∪ side P Q X S 1 ∪ side P Q Y S (-1) ∪
  (range v).image (fun i : ℕ => {D, S i, S (i + 1)}) ∪
  ({3, 4, 5} : Finset ℕ).image (fun i : ℕ => {E, S i, S (i + 1)}) ∪
  {{M, D, S 0}, {M, E, S 0}, {M, D, S v}, {M, E, S 3}} ∪ (if v = 2 then {{M, S 2, S 3}} else ∅)

theorem F1_map (f : α → β) (a A x c C b B i I d D e E : α) :
    (F1 a A x c C b B i I d D e E).image (·.image f) =
      F1 (f a) (f A) (f x) (f c) (f C) (f b) (f B) (f i) (f I) (f d) (f D) (f e) (f E) := by
  simp only [F1, image_insert, image_singleton]

theorem flip_map {f : α → β} (hf : Function.Injective f) (F : Finset (Finset α)) (X Y P Q : α) :
    (flipEdge F X Y P Q).image (·.image f) = flipEdge (F.image (·.image f)) (f X) (f Y) (f P) (f Q) := by
  simp only [flipEdge, image_union, image_sdiff _ _ (image_injective hf), image_insert, image_singleton]

theorem faces_map (f : α → β) (v : ℕ) (P Q X Y : α) (S : ZMod 6 → α) (D M E : α) :
    (faces v P Q X Y S D M E).image (·.image f) =
      faces v (f P) (f Q) (f X) (f Y) (fun k => f (S k)) (f D) (f M) (f E) := by
  unfold faces side
  split_ifs <;> simp only [image_union, image_image, Function.comp_def, image_insert, image_singleton,
    image_empty]

/-- (F1) with `bd` flipped is the hexagon of the first row of (F9). -/
theorem row_two : flipEdge (F1 0 1 2 3 4 5 6 7 8 9 10 11 12) 5 9 11 7 =
      faces 2 (7 : Fin 13) 11 5 9 (six 1 3 0 6 10 12) 2 4 8 ∧
    hex2Faces.image (·.image Ch4B.sub2) = flipEdge (F1 0 1 2 3 4 5 6 7 8 9 10 11 12) 5 9 11 7 := by
  decide +kernel
/-- (F1) with `Dd` flipped is the hexagon of the second row of (F9). -/
theorem row_three : flipEdge (F1 0 1 2 3 4 5 6 7 8 9 10 11 12) 10 9 11 12 =
      faces 3 (11 : Fin 13) 12 9 10 (six 0 5 7 1 8 6) 3 2 4 ∧
    hex3Faces.image (·.image Ch4B.sub3) = flipEdge (F1 0 1 2 3 4 5 6 7 8 9 10 11 12) 10 9 11 12 := by
  decide +kernel

theorem relabel {T : SphereTri 13} {H : Finset (Finset (Fin 13))} (h : T.IsoTo H) {s : Fin 13 → Fin 13}
    (hs : Function.Injective s) : ∃ l : Equiv.Perm (Fin 13), T.faces = (H.image (·.image s)).image (·.image l) := by
  obtain ⟨σ, hσ⟩ := h
  let τ := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
  refine ⟨τ.symm.trans σ, ?_⟩
  rw [hσ, image_image]
  refine image_congr fun f _ => ?_
  simp only [Function.comp_def, image_image]
  exact image_congr fun x _ => congrArg σ (τ.symm_apply_apply x).symm

/-- **"At equality only the two hexagons in (F9) can occur."** The thirteen vertices can be named by the
letters of (F1) so that the triangulation is
* (F1) with `bd`, opposites `e, i`, flipped, and then it is the hexagon with `v = 2` and
  `P Q X Y | S₀ S₁ S₂ S₃ S₄ S₅ | D M E = i e b d | A c a B D E | x C I`; or
* (F1) with `Dd`, opposites `e, E`, flipped, and then it is the hexagon with `v = 3` and
  `P Q X Y | S₀ S₁ S₂ S₃ S₄ S₅ | D M E = e E d D | a b i A I B | c x C`. -/
theorem hexagons_printed {T : SphereTri 13} (h : T.IsoTo hex2Faces ∨ T.IsoTo hex3Faces) :
    ∃ a A x c C b B i I d D e E : Fin 13, [a, A, x, c, C, b, B, i, I, d, D, e, E].Nodup ∧
      ((T.faces = flipEdge (F1 a A x c C b B i I d D e E) b d e i ∧
          T.faces = faces 2 i e b d (six A c a B D E) x C I) ∨
       (T.faces = flipEdge (F1 a A x c C b B i I d D e E) D d e E ∧
          T.faces = faces 3 e E d D (six a b i A I B) c x C)) := by
  have nd (l : Equiv.Perm (Fin 13)) : [l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, l 8, l 9, l 10, l 11, l 12].Nodup :=
    List.Nodup.map (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) l.injective (by decide)
  rcases h with h | h
  · obtain ⟨l, hl⟩ := relabel h Ch4B.f8_bd.2.1
    refine ⟨l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, l 8, l 9, l 10, l 11, l 12, nd l, .inl ⟨?_, ?_⟩⟩
    · rw [hl, row_two.2, flip_map l.injective, F1_map]
    · rw [hl, row_two.2, row_two.1, faces_map, six_map]
  · obtain ⟨l, hl⟩ := relabel h Ch4B.f8_Dd.2.1
    refine ⟨l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, l 8, l 9, l 10, l 11, l 12, nd l, .inr ⟨?_, ?_⟩⟩
    · rw [hl, row_three.2, flip_map l.injective, F1_map]
    · rw [hl, row_three.2, row_three.1, faces_map, six_map]

end PrintedHexagon
end KeplerHand
