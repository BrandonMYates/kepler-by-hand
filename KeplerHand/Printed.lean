module

public import KeplerHand.Ch4B.PrintedRing
public import KeplerHand.Ch4B.PrintedTables
public import KeplerHand.Ch13.Integrals
public import KeplerHand.Ch2Local
public import KeplerHand.Ch2Sum.Printed
public import KeplerHand.Ch3B.Printed
public import KeplerHand.Ch4A.Printed
public import KeplerHand.Ch4A.PrintedRings
public import KeplerHand.Ch4A.SmallDisksFirst
public import KeplerHand.Ch4B.PrintedText
public import KeplerHand.Ch8A
public import KeplerHand.Ch9A.Counts
public import KeplerHand.Ch9A.Draw
public import KeplerHand.Ch9A.Printed
public import KeplerHand.Ch9Long.Full
public import KeplerHand.Equality
public import KeplerHand.HarmonicPrinted
public import KeplerHand.Hull.Printed
public import KeplerHand.Insertion.ExcludeText
public import KeplerHand.Insertion.Marked
public import KeplerHand.Numerics.Paper
public import KeplerHand.OuterSquare.Table
public import KeplerHand.Trig.Signed
public import KeplerHand.VolCells.Paper
public import KeplerHand.VolGap.Printed
public import KeplerHand.VolSector.Lemma
public import KeplerHand.VolSector.Printed
public import KeplerHand.VolSector.PrintedAngles
public import KeplerHand.VolSpoke.Printed
public import KeplerHand.VolTurn.Printed

/-! Everything the paper prints that the final theorem does not use: tables, side numbers, equality
cases and alternative statements. Importing them all here makes one build cover them, and checks that
no two files define the same name. Nothing depends on this file. -/

@[expose] public section

