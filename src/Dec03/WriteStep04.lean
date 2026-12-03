import Dec03.WriteStep03
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad04 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editNext449_00 : goodWrites editNext449_00 bad04 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos04 : goodWrites editsNext449 bad04 := w_editNext449_00
theorem carry04 : carries bad03 bad04 editsNext449 = true := by decide +kernel
def led04 : Ledger := applyEdits editsNext449 led03
theorem pass04 : passes led04 bad04 := pass_step led03 bad03 bad04 editsNext449 pass03 pos04 carry04
#print axioms pass04
end FifthStrict.Endpoint
