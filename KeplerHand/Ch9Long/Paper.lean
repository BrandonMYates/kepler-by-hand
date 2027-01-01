module

public import KeplerHand.Ch9Long.Data

/-! Chapter 9, section 9, "Forming the entries", "Taking the least of the three choices", "Comparing the
two sides of each edge" and the prices table: the paper's columns, normalized, and its printed numbers.
All in rational arithmetic. `E₁` is omitted from the columns, as in the paper. -/

@[expose] public section

namespace KeplerHand.Ch9.LongCheck

/-- `λ` and `q'` -/
def lam : Fin 4 → ℚ := ![0, 1 / 5, 2 / 5, 3 / 5]
def lam2 : Fin 4 → ℚ := ![0, 0, 3 / 25, 9 / 25]
/-- `x_I, y_I, q_I` for `I = O, A, B` -/
def xN : Fin 3 → ℚ := ![0, 13 / 100, 13 / 100]
def yN : Fin 3 → ℚ := ![0, 0, 13 / 100]
def qN (I : Fin 3) : ℚ := 1 - xN I - yN I

section
variable (F : Dat ℚ) (θ : Fin 5 → Fin 4 → Fin 4 → ℚ) (j : Fin 4)
/-- `Γ_I` -/
def Gam (I : Fin 5) : ℚ := if j = 0 then θ I 0 j else F.Gu
/-- `T_I` -/
def TT (I : Fin 5) : ℚ := F.c + F.eta * F.Gl
  + (F.w 0 * θ I 0 j + F.w 1 * θ I 1 j + F.w 2 * θ I 2 j) + F.A * θ I 3 j - F.g * max F.Gu (Gam F θ j I)
/-- `d_I`, without `E₁` -/
def dd (I : Fin 3) : ℚ := F.D 0 * (5 / 54 + lam j * qN I) - F.D 1 * xN I - F.D 2 * yN I
/-- `C_{IJ}` -/
def CC (I J : Fin 3) : ℚ := (dd F j I + dd F j J) / 2 + lam2 j * F.H * qN I * qN J
/-- `b_I` and `t_I` -/
def bb (I : Fin 3) : ℚ := F.L * (5 / 54 + lam j * qN I)
def tt (I i : Fin 3) : ℚ :=
  ![-xN I * F.N21 - yN I * F.N31, bb F j I - yN I * F.N32, bb F j I - xN I * F.N23] i
/-- `Z_{Ii}`, the price of a full lift at corner `i` -/
def ZZ (I : Fin 3) (i : Fin 3) : ℚ := 13 / 50 * (F.P i + F.s i * θ (I.castLE (by decide)) (i.castLE (by decide)) j
  + (if i = 0 then F.m * Gam F θ j (I.castLE (by decide)) else 0) + tt F j I i)
/-- `P_*` -/
def Pstar : ℚ := F.P 2 - (11 / 50 + 3 / 4 * lam j) * F.s 2 - 13 / 100 * max F.N23 0 + 5 / 54 * F.L
  + lam j * min (37 / 50 * F.L) F.L

/-- the entries `O, A, B, W, U, V`, least over the three lift choices; `ea, eb, mm` are the error constants -/
def least (ea : ℚ) (mm : Fin 3 → ℚ) : Fin 6 → ℚ :=
  let A1 := TT F θ j 1 + CC F j 1 1 + ZZ F θ j 1 0
  let A3 := TT F θ j 1 + CC F j 1 1 + ZZ F θ j 1 2
  let B1 := TT F θ j 2 + CC F j 2 2 + ZZ F θ j 2 0
  let B23 := TT F θ j 2 + CC F j 2 2 + ZZ F θ j 2 1 + ZZ F θ j 2 2
  let er : ℚ := 13 / 50 * (13 / 100)
  ![TT F θ j 0 + CC F j 0 0, min A1 A3, min B1 B23,
    (min (A3 + B23 - mm 0 + er * (F.N32 + lam j * F.L)) (min (A1 + B1 - mm 1)
      (A3 + B1 - mm 2 + er * (F.N31 - lam j * F.L) + 129 / 50 * (13 / 50) ^ 2 * Pstar F j))
      - lam2 j * F.H * (13 / 100) ^ 2) / 2,
    TT F θ j 3 + CC F j 0 1 + (min (ZZ F θ j 0 0) (ZZ F θ j 0 2) - ea) / 2,
    TT F θ j 4 + CC F j 0 2 + min (ZZ F θ j 0 0) (ZZ F θ j 0 1 + ZZ F θ j 0 2) / 2]
end

/-- error constants: in column zero the larger of the ordinary and the adjusted value -/
def eaP (x y z : Lab) (j : Fin 4) : ℚ :=
  if j = 0 then max (dat x y z).EA (datK x y z).EA else (dat x y z).EA
def ebP (x y z : Lab) (j : Fin 4) : ℚ :=
  if j = 0 then max (dat x y z).EB (datK x y z).EB else (dat x y z).EB
def mmP (x y z : Lab) (j : Fin 4) (n : Fin 3) : ℚ :=
  if j = 0 then max ((dat x y z).M n) ((datK x y z).M n) else (dat x y z).M n

/-- the smaller entry for the two orders of the last two letters -/
def least2 (x y z : Lab) (j : Fin 4) (k : Fin 6) : ℚ :=
  min (least (dat x y z) theta j (eaP x y z j) (mmP x y z j) k)
    (least (dat x z y) theta j (eaP x z y j) (mmP x z y j) k)
def eb2 (x y z : Lab) (j : Fin 4) : ℚ := max (ebP x y z j) (ebP x z y j)

/-- the eight terms of (8): `O, A, B, W, U, V, Y = B + 2V - H, Z = U + V + μW - H/2`, `μ = 3/4` -/
def term (x y z : Lab) (k : Fin 8) (j : Fin 4) : ℚ :=
  let e := least2 x y z j
  ![e 0, e 1, e 2, e 3, e 4, e 5, e 2 + 2 * e 5 - eb2 x y z j,
    e 4 + e 5 + 3 / 4 * e 3 - eb2 x y z j / 2] k
/-- the factors of `.6 E₁ f` -/
def slope : Fin 8 → ℚ :=
  ![1, 87 / 100, 74 / 100, 805 / 1000, 935 / 1000, 87 / 100, 248 / 100, 1805 / 1000 + 805 / 1000 * (3 / 4)]

/-- the five normalized expressions `𝒪, 𝒜, ℬ, 𝒲, 𝒯`; for the order `CAB` the right end of `O` is
reduced by `.001` -/
def nrm (x y z : Lab) (k : Fin 5) (j : Fin 4) : ℚ :=
  let t := fun k => term x y z k j / slope k
  ![t 0 - (if x = .C ∧ y ≠ z ∧ y ≠ .X ∧ z ≠ .X ∧ j = 3 then 1 / 1000 else 0),
    t 1, t 2, t 3, min (min (t 4) (t 5)) (min (t 6) (t 7))] k
/-- which normalized expression a term belongs to -/
def cls : Fin 8 → Fin 5 := ![0, 1, 2, 3, 4, 4, 4, 4]

/-- columnwise least of a group -/
def gmin (φ : Fin 5 → ℚ) : List (Fin 5) → ℚ
  | [] => 0
  | [a] => φ a
  | a :: b :: l => min (φ a) (gmin φ (b :: l))
theorem gmin_le (φ : Fin 5 → ℚ) : ∀ (l : List (Fin 5)) (a : Fin 5), a ∈ l → gmin φ l ≤ φ a
  | [], a, h => by simp at h
  | [b], a, h => by simp at h; simp [gmin, h]
  | b :: c :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (gmin_le φ (c :: l) a h)
def gcol (x y z : Lab) (l : List (Fin 5)) (j : Fin 4) : ℚ := gmin (fun k => nrm x y z k j) l

/-- `a_*`, `d_*`, `h_*` and `Φ` of (S) -/
def aS {α : Type} [Field α] [LinearOrder α] (c : Fin 4 → α) : α := max (c 3 - 3 * c 2 / 2) 0
def dS {α : Type} [Field α] (c : Fin 4 → α) : α := 3 * c 1 - 3 * c 2 / 2
def hS {α : Type} [Field α] [LinearOrder α] (c : Fin 4 → α) : α := aS c / (dS c + c 0)
def Phi {α : Type} [Field α] [LinearOrder α] (c : Fin 4 → α) : α :=
  (aS c + c 0 * hS c ^ 2 / 2) ^ 2 / (aS c + dS c + c 0 * hS c * (2 + hS c))

/-- the seven orders with groups, last two letters in alphabetical order -/
def groups : Lab → Lab → Lab → List (List (Fin 5))
  | .C, .B, .B | .D, .B, .B | .D, .D, .E => [[0, 4], [1, 2, 3]]
  | .C, .A, .X | .E, .A, .B => [[0], [4], [1, 2, 3]]
  | .B, .A, .C => [[0], [4], [1], [2, 3]]
  | .X, .A, .C => [[0], [4], [1], [2], [3]]
  | _, _, _ => []
/-- the seven hard rows of the printed table: `L`, `d_*`, `E_min` in millionths -/
def hardRows : List ((Lab × Lab × Lab) × ℤ × ℤ × ℤ) :=
  [((.C, .A, .X), 14906, 98465, -324), ((.X, .A, .C), 109, 26054, 212962),
   ((.B, .A, .C), 84, 135247, -213356), ((.E, .A, .B), 90, 114329, -333141),
   ((.C, .B, .B), 2300, 65328, 187562), ((.D, .B, .B), 103, 172401, -188438),
   ((.D, .D, .E), 104, 73703, -245937)]
/-- the eleven endpoint rows: `L`, `E_min` -/
def easyRows : List ((Lab × Lab × Lab) × ℤ × ℤ) :=
  [((.A, .C, .X), 116092, -519894), ((.A, .B, .C), 101675, -972439), ((.A, .B, .E), 40012, 327850),
   ((.B, .A, .E), 80, -153), ((.B, .B, .C), 2272, -101861), ((.B, .D, .E), 72, 245775),
   ((.D, .B, .E), 15421, -328290), ((.E, .B, .D), 92, -58911), ((.B, .B, .D), 9430, 1594),
   ((.E, .D, .D), 478, -145), ((.C, .A, .B), 100, 332401)]

/-- The hard half of the printed table, with condition (S) for each of the 21 groups. -/
theorem prices_hard : ∀ r ∈ hardRows, ∀ g ∈ groups r.1.1 r.1.2.1 r.1.2.2,
    let c := gcol r.1.1 r.1.2.1 r.1.2.2 g
    (r.2.1 / 1000000 : ℚ) ≤ c 0 ∧ (r.2.2.1 / 1000000 : ℚ) ≤ dS c ∧
      (Phi c - c 3) / (3 / 5) ≤ r.2.2.2 / 1000000 ∧
      (r.2.2.2 / 1000000 : ℚ) ≤ (dat r.1.1 r.1.2.1 r.1.2.2).E := by decide +kernel
/-- there are 21 groups, and each order uses each of the five expressions once -/
theorem groups_count : (hardRows.map fun r => (groups r.1.1 r.1.2.1 r.1.2.2).length).sum = 21 ∧
    ∀ r ∈ hardRows, ∀ k : Fin 5, ((groups r.1.1 r.1.2.1 r.1.2.2).flatten.count k) = 1 := by decide +kernel
/-- The endpoint half: one group, `Φ = 0`. -/
theorem prices_easy : ∀ r ∈ easyRows, ∀ k : Fin 5,
    (r.2.1 / 1000000 : ℚ) ≤ nrm r.1.1 r.1.2.1 r.1.2.2 k 0 ∧
      (0 - nrm r.1.1 r.1.2.1 r.1.2.2 k 3) / (3 / 5) ≤ r.2.2 / 1000000 ∧
      (r.2.2 / 1000000 : ℚ) ≤ (dat r.1.1 r.1.2.1 r.1.2.2).E := by decide +kernel
/-- The printed values are the extreme ones, to the last place. -/
theorem prices_sharp : (∀ r ∈ hardRows,
      (∃ g ∈ groups r.1.1 r.1.2.1 r.1.2.2, gcol r.1.1 r.1.2.1 r.1.2.2 g 0 < (r.2.1 + 1) / 1000000) ∧
      (∃ g ∈ groups r.1.1 r.1.2.1 r.1.2.2, dS (gcol r.1.1 r.1.2.1 r.1.2.2 g) < (r.2.2.1 + 1) / 1000000) ∧
      (∃ g ∈ groups r.1.1 r.1.2.1 r.1.2.2, ((r.2.2.2 - 1) / 1000000 : ℚ) <
        (Phi (gcol r.1.1 r.1.2.1 r.1.2.2 g) - gcol r.1.1 r.1.2.1 r.1.2.2 g 3) / (3 / 5))) ∧
    (∀ r ∈ easyRows, (∃ k : Fin 5, nrm r.1.1 r.1.2.1 r.1.2.2 k 0 < (r.2.1 + 1) / 1000000) ∧
      ∃ k : Fin 5, ((r.2.2 - 1) / 1000000 : ℚ) < (0 - nrm r.1.1 r.1.2.1 r.1.2.2 k 3) / (3 / 5)) := by
  decide +kernel
/-- every ordered face is one of the 18 rows, up to the order of its last two letters -/
theorem rows_cover : ∀ x y z : Lab, IsFace x y z →
    ((∃ r ∈ hardRows, r.1 = (x, y, z) ∨ r.1 = (x, z, y)) ∨
     (∃ r ∈ easyRows, r.1 = (x, y, z) ∨ r.1 = (x, z, y))) := by decide +kernel

end KeplerHand.Ch9.LongCheck
