import Cloud.Late.Part0793Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0793
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 793 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 793) := by
  rw [exactRows]
  exact goodNil
end Part0793
end FifthStrict.CloudLate
