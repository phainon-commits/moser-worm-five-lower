import LastFirstFans
import LastMiddleFans
import LastThirdFans

open MoserWorm
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect

/-- The exact archived mantissa divided by 2^56 on each of the three five-worm leaves. -/
def mantissas : Fin 3 → ℤ := ![17245410453907982,17249516290495814,17250952816530673]
def archivedLower (k : Fin 3) : ℚ := (mantissas k:ℚ)/72057594037927936

/-- Each original closed nine-dimensional box has its archived four-worm area lower bound. -/
theorem all_actual_lower (k : Fin 3) (p : Placement)
    (h : InRaw (sourceBoxes k) p) :
    (archivedLower k:ℝ) ≤ placementArea p := by
  fin_cases k
  · exact first_lower p h
  · exact middle_lower p h
  · exact third_lower p h

end MoserWorm.GlobalStrict.Four.LastFan
#print axioms MoserWorm.GlobalStrict.Four.LastFan.all_actual_lower

