import Dec03.WriteStep02
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad03 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(449,83,6,0),(449,83,6,1),(449,83,7,0),(449,83,7,1),(449,83,9,0),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editFirst449_00 : goodWrites editFirst449_00 bad03 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos03 : goodWrites editsFirst449 bad03 := w_editFirst449_00
theorem carry03 : carries bad02 bad03 editsFirst449 = true := by decide +kernel
def led03 : Ledger := applyEdits editsFirst449 led02
theorem pass03 : passes led03 bad03 := pass_step led02 bad02 bad03 editsFirst449 pass02 pos03 carry03
#print axioms pass03
end FifthStrict.Endpoint
