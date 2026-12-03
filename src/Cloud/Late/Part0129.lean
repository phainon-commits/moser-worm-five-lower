import Cloud.Late.Part0129Holes
import Cloud.Late.Part0129B000
import Cloud.Late.Part0129B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0129
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001
theorem exactRows : decode 129 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 129) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (batchGood001)
end Part0129
end FifthStrict.CloudLate
