import Dec03.WriteStep07
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad08 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editWave526_00 : goodWrites editWave526_00 bad08 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos08 : goodWrites editsWave526 bad08 := w_editWave526_00
theorem carry08 : carries bad07 bad08 editsWave526 = true := by decide +kernel
def led08 : Ledger := applyEdits editsWave526 led07
theorem pass08 : passes led08 bad08 := pass_step led07 bad07 bad08 editsWave526 pass07 pos08 carry08
#print axioms pass08
end FifthStrict.Endpoint
