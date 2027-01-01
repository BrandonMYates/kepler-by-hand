module

public import KeplerHand.Conclusion
public import KeplerHand.ExcessGeThree
public import KeplerHand.Harmonic
public import KeplerHand.LegendreInt
public import KeplerHand.CoverStep
public import KeplerHand.Hull
public import KeplerHand.Numerics
public import KeplerHand.Trig
public import KeplerHand.Ch2Sum
public import KeplerHand.Ch2Switch
public import KeplerHand.Ch2TwoContacts
public import KeplerHand.Ch2ThreeContacts
public import KeplerHand.Ch2C
public import KeplerHand.Ch2Angles
public import KeplerHand.Ch3A
public import KeplerHand.Ch6
public import KeplerHand.Ch4A
public import KeplerHand.Ch4A.SmallDisks
public import KeplerHand.Ch4B
public import KeplerHand.Ch8A.Final
public import KeplerHand.HexHHM
public import KeplerHand.Insertion.ExcludeText
public import KeplerHand.Graph.AppendixA
public import KeplerHand.Ch2B
public import KeplerHand.Ch3B
public import KeplerHand.Ch8A.Below7
public import KeplerHand.Ch5
public import KeplerHand.Ch7B
public import KeplerHand.VolLong
public import KeplerHand.CenterUse
public import KeplerHand.Ch9A
public import KeplerHand.Ch9Long
public import KeplerHand.Ch9Short
public import KeplerHand.Ch13
public import KeplerHand.Ch17
public import KeplerHand.Ch18
public import KeplerHand.Ch20
public import KeplerHand.InnerSquare
public import KeplerHand.MixedSquare
public import KeplerHand.OuterSquare
public import KeplerHand.Square
public import KeplerHand.Strip
public import KeplerHand.Strip.Gap
public import KeplerHand.ThreeRows
public import KeplerHand.VolGap
public import KeplerHand.VolSigns.Main
public import KeplerHand.VolSector.Main
public import KeplerHand.VolTurn
public import KeplerHand.VolSpoke
public import KeplerHand.VolCells.Main

/-! The assembly: every part of the paper put together, down to `FiniteUnion`.

Each step below is one chapter or a group of chapters. The last theorem is `finiteUnion`, with no
hypotheses. `Solution.lean` deduces the two forms of the Kepler conjecture. -/

@[expose] public section

namespace KeplerHand

/-! ### Chapters 1 and 2 -/
theorem main_harmonicBound : HarmonicBound := harmonicBound LegendreInt.legendrePSD_int

/-- The local lemma of Chapter 2. -/
theorem main_triangleIneq : Ch2.TriangleIneq :=
  Ch2C.triangleIneq_of Ch2.twoContacts
    (Ch2C.threeContacts_of Ch2.switchBounds Ch2.angleSum7 Ch2.angleOne8) Ch2B.freeEdge'

/-- Chapter 2: `n = 14`. -/
theorem main_fourteenBound : FourteenBound :=
  fourteenBound astarBounds piBounds main_harmonicBound coverStep hullTriExists
    main_triangleIneq appA14Two appA14Three appA14Four'

/-! ### Chapters 3 to 8 -/
theorem main_s1 : Supported.S1 := Ch3B.s1 main_triangleIneq

/-! ### Chapter 6 -/
theorem main_trigFacts : Ch6.TrigFacts where
  height := height63
  dots := triDotsOfLe
  angLower := angLower
  cosAng := cosAng
  sgnRange := sgnRange
  sinSgn := sinSgn
  small := contactSmall
  bounds := contactBounds
  astar := astarBounds

theorem main_belt : Ch6.BeltImpossible :=
  Ch6.belt Ch2.sphereSum main_triangleIneq main_s1 Ch3A.twoContactsSuffice Ch3B.freeSideHHH6
    dotLeContact main_trigFacts

/-! ### Chapter 8 -/
theorem main_rings : Hex.RingsImpossible :=
  Hex.ringsImpossible_of main_s1 Ch3B.freeSideHHH6 Ch2.angleSum7 Ch2.angleOne8 Hex.hexBelow
    HexHHM.section3

/-! ### Chapters 9 to 20 -/
theorem main_longScore : Ch9.LongScore :=
  Ch9.longScore Ch17.twoRay Ch18.liftAngle Ch18.edgeRay Ch20.fourthNonpos

theorem main_outerSquare : Ch9.OuterSquareNonneg :=
  OuterSq.outerSquareNonneg (ch13_axisTable angDeriv) ch13_axisStart (ch14_liftTable angDeriv)
    (MixedSquare.mixedSquareBound angDeriv) ggapBounds

theorem main_nearScore : Ch9.NearScore :=
  Ch9.nearScore_of_atK (Ch9.longScoreAtK Ch17.twoRay Ch18.liftAngle Ch18.edgeRay)

theorem main_twoGaps : Ch9.TwoGapsNonneg :=
  Ch9.twoGapsNonneg (Ch9.innerSquareMotion angDeriv) Strip.stripMotion Strip.stripGap
    main_outerSquare main_nearScore main_longScore

/-- Chapters 9 to 20: excess two is impossible. -/
theorem main_excessTwo : ExcessTwoImpossible :=
  Ch9.excessTwoImpossible_of_regions appA13 main_twoGaps Ch9.shortScore_proved main_nearScore
    main_longScore

/-! ### Chapter 23 -/
/-- Formula (V). -/
theorem main_volume : VolumeDeficit :=
  have hF := Vol.volSector spokesA spokesB Vol.longA2 Vol.longA3
  Vol.volumeDeficit_of_signs hF.signA Vol.gapLemma
    (Vol.turnSign (Vol.gapBounds_of_gapLemma Vol.gapLemma) hF) Vol.cellsExist

/-! ### Chapter 4 -/
theorem main_noIndep : NoIndepThreeHull :=
  Ch4A.noIndepThreeHull astarBounds piBounds (Ch2.sum5 main_triangleIneq)

/-- Excess five or more is impossible. -/
theorem main_excessLeFour : ExcessLeFour :=
  excessLeFour astarBounds piBounds (Ch2.sum5 main_triangleIneq) main_triangleIneq main_s1
    Ch3A.suppAngle excessGeTwo excessTwoIso excessThreeRings

/-- At excess four only the two hexagons are left. -/
theorem main_excessFour : ExcessFourHexagon :=
  have h7 := Ch4A.degLeSeven main_noIndep
  excessFourHexagon excessTwoIso main_noIndep h7
    (Ch4A.noTwoSevens astarBounds piBounds main_triangleIneq main_s1 Ch3A.suppAngle)
    (Ch4A.noGoodSet astarBounds piBounds (Ch3A.newS main_s1) h7)
    (markedSet excessGeTwo excessTwoIso excessThreeRings) excessFourSepThree

/-- Chapters 3 to 8: excess three or more is impossible. -/
theorem main_excessGeThree : ExcessGeThreeImpossible :=
  excessGeThreeImpossible main_excessLeFour main_noIndep main_excessFour main_belt
    excessThreeRings (insertion_impossible main_triangleIneq exteriorFace) main_rings

/-! ### The theorems of the first page -/
theorem main_thirteenBound : ThirteenBound :=
  thirteenBound main_fourteenBound coverStep hullTriExists main_excessGeThree excessGeTwo
    main_excessTwo

/-- The weighted neighbor bound. -/
theorem main_neighborBound : NeighborBound :=
  neighborBound main_harmonicBound main_fourteenBound main_thirteenBound

/-- Equality in the neighbor bound: twelve contacts and nothing else. -/
theorem main_neighborBound_eq {n : ℕ} (p : Fin n → V3) (hp : IsLocal p) :
    (n : ℝ) - U p / 0.26 = 12 ↔ n = 12 ∧ ∀ i, lift p i = 0 :=
  neighborBound_eq_iff main_harmonicBound main_fourteenBound main_thirteenBound p hp

/-- **The finite union theorem.** -/
theorem finiteUnion : FiniteUnion := finiteUnion_of main_neighborBound main_volume

end KeplerHand
