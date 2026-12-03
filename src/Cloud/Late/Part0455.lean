import Cloud.Late.Part0455Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0455
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 455 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 455) := by
  rw [exactRows]
  exact goodNil
end Part0455
end FifthStrict.CloudLate
