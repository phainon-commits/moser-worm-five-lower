import Dec03.WriteStep08
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad09 : List Key := [(15,6636,6,0),(15,6636,6,1),(15,6636,7,1),(481,605,9,0),(481,605,9,1),(768,30631,2,1),(768,30631,2,2),(768,30631,2,3),(768,30631,2,4),(768,30631,2,5),(768,30631,2,6),(768,30631,2,7),(768,30631,2,8),(768,30631,2,9),(768,30631,2,10),(768,30631,2,11),(768,30631,2,12),(768,30631,2,13),(768,30631,2,14),(768,30631,2,15),(768,30631,2,16),(768,30631,2,17),(768,30631,2,18),(815,28,2,0),(815,28,2,1),(815,28,3,0),(815,28,3,1),(815,28,4,0),(815,28,4,1),(815,28,5,0),(815,28,5,1),(815,28,6,0),(815,28,6,1),(815,28,7,1)]
theorem w_editLocal526_00 : goodWrites editLocal526_00 bad09 := checkRows_sound _ _ [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] (by decide +kernel)
theorem pos09 : goodWrites editsLocal526 bad09 := w_editLocal526_00
theorem carry09 : carries bad08 bad09 editsLocal526 = true := by decide +kernel
def led09 : Ledger := applyEdits editsLocal526 led08
theorem pass09 : passes led09 bad09 := pass_step led08 bad08 bad09 editsLocal526 pass08 pos09 carry09
#print axioms pass09
end FifthStrict.Endpoint
