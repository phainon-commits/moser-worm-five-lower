import Dec03.WriteStep17
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad18 : List Key := []
theorem w_editShard143_00 : goodWrites editShard143_00 bad18 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos18 : goodWrites editsShard143 bad18 := w_editShard143_00
theorem carry18 : carries bad17 bad18 editsShard143 = true := by decide +kernel
def led18 : Ledger := applyEdits editsShard143 led17
theorem pass18 : passes led18 bad18 := pass_step led17 bad17 bad18 editsShard143 pass17 pos18 carry18
#print axioms pass18
end FifthStrict.Endpoint
