import Dec03.WriteStep18
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad19 : List Key := []
theorem w_editProjection143_00 : goodWrites editProjection143_00 bad19 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos19 : goodWrites editsProjection143 bad19 := w_editProjection143_00
theorem carry19 : carries bad18 bad19 editsProjection143 = true := by decide +kernel
def led19 : Ledger := applyEdits editsProjection143 led18
theorem pass19 : passes led19 bad19 := pass_step led18 bad18 bad19 editsProjection143 pass18 pos19 carry19
#print axioms pass19
end FifthStrict.Endpoint
