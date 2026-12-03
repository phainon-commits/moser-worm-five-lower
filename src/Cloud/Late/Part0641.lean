import Cloud.Late.Part0641Holes
import Cloud.Late.Part0641B000
import Cloud.Late.Part0641B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0641
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001
theorem exactRows : decode 641 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 641) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (batchGood001)
end Part0641
end FifthStrict.CloudLate
