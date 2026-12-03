import Dec03.WriteStep04
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad05 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editWhole448_00 : goodWrites editWhole448_00 bad05 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos05 : goodWrites editsWhole448 bad05 := w_editWhole448_00
theorem carry05 : carries bad04 bad05 editsWhole448 = true := by decide +kernel
def led05 : Ledger := applyEdits editsWhole448 led04
theorem pass05 : passes led05 bad05 := pass_step led04 bad04 bad05 editsWhole448 pass04 pos05 carry05
#print axioms pass05
end FifthStrict.Endpoint
