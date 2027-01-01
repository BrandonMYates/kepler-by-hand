module

public import KeplerHand.Ch9Long
public import KeplerHand.Ch17
public import KeplerHand.Ch18
public import KeplerHand.Ch20

/-! Chapter 9, section 9, with Chapters 17, 18, 19 and 20 inserted: formula (3) on the long interval and the stronger
test at `t = K`, without hypotheses. -/

@[expose] public section

namespace KeplerHand.Ch9

theorem longScore_full : LongScore := longScore Ch17.twoRay Ch18.liftAngle Ch18.edgeRay Ch20.fourthNonpos
theorem longScoreAtK_full : LongScoreAtK := longScoreAtK Ch17.twoRay Ch18.liftAngle Ch18.edgeRay

end KeplerHand.Ch9
