import Dec03.WriteStep06
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad07 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editTilt12_00 : goodWrites editTilt12_00 bad07 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos07 : goodWrites editsTilt12 bad07 := w_editTilt12_00
theorem carry07 : carries bad06 bad07 editsTilt12 = true := by decide +kernel
def led07 : Ledger := applyEdits editsTilt12 led06
theorem pass07 : passes led07 bad07 := pass_step led06 bad06 bad07 editsTilt12 pass06 pos07 carry07
#print axioms pass07
end FifthStrict.Endpoint
