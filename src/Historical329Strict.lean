import Historical329Binding
import Historical329Check0
import Historical329Check1
import Historical329Check2
import Historical329Check3
import Historical329Check4
import Historical329Check5
import Historical329Check6
open MoserWorm WormCoverage MoserWorm.LowerBound.Certificate
open FifthStrict.HistoricalFan
namespace FifthStrict.Historical329
theorem accepted : BoxTree.check aboveScreen root tree = true := by
  change (aboveScreen b0 f0 && (aboveScreen b1 f1 && (aboveScreen b2 f2 &&
    (((aboveScreen b3 f3 && aboveScreen b4 f4) && aboveScreen b5 f5) && aboveScreen b6 f6)))) = true
  rw [verified0,verified1,verified2,verified3,verified4,verified5,verified6]
  rfl
theorem entire (p : Placement) (w : ℂ ≃ᵢ ℂ) (mem : inBox nativeReal (nativeCoord p) 0 raw) :
    U4 < normArea5 p w := at_tree root tree accepted p w (raw_mem p mem)
#print axioms entire
end FifthStrict.Historical329
