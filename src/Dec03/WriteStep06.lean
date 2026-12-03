import Dec03.WriteStep05
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad06 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editBatch100_00 : goodWrites editBatch100_00 bad06 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos06 : goodWrites editsBatch100 bad06 := w_editBatch100_00
theorem carry06 : carries bad05 bad06 editsBatch100 = true := by decide +kernel
def led06 : Ledger := applyEdits editsBatch100 led05
theorem pass06 : passes led06 bad06 := pass_step led05 bad05 bad06 editsBatch100 pass05 pos06 carry06
#print axioms pass06
end FifthStrict.Endpoint
