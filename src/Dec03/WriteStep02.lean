import Dec03.WriteStep01
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad02 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(449,83,6,0),(449,83,6,1),(449,83,7,0),(449,83,7,1),(449,83,8,0),(449,83,8,1),(449,83,9,0),(449,83,9,1),(481,605,9,0),(481,605,9,1),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editPair15_00 : goodWrites editPair15_00 bad02 := checkRows_sound _ _ [none,none,(some (false,[false,false,false,false,false,true,true,false],18)),none,(some (false,[false,false,false,false,false,true,true,false],19)),(some (false,[false,false,false,false,false,true,true,false],20)),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,(some (false,[true,true,true,false,false,false,false,false],70)),none] (by decide +kernel)
theorem pos02 : goodWrites editsPair15 bad02 := w_editPair15_00
theorem carry02 : carries bad01 bad02 editsPair15 = true := by decide +kernel
def led02 : Ledger := applyEdits editsPair15 led01
theorem pass02 : passes led02 bad02 := pass_step led01 bad01 bad02 editsPair15 pass01 pos02 carry02
#print axioms pass02
end FifthStrict.Endpoint
