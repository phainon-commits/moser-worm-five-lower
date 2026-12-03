import Dec03.WriteStep13
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad14 : List Key := [(609,1880,1,1)]
theorem w_editTarget270_00 : goodWrites editTarget270_00 bad14 := checkRows_sound _ _ [(some (false,[false,false,false,false,false,true,false,true],24)),(some (false,[false,false,false,true,false,false,true,false],196)),(some (false,[false,false,false,true,false,false,true,false],197)),(some (false,[false,false,true,false,false,true,false,true],213)),(some (false,[false,false,true,false,false,true,false,true],214)),(some (false,[false,false,true,false,false,true,false,true],215)),(some (false,[false,false,true,false,false,true,true,true,false],175)),(some (false,[false,false,true,false,false,true,true,true,false],176)),(some (false,[false,false,true,false,true,false,false,false],26)),(some (false,[false,false,true,false,true,false,false,false],27)),(some (false,[false,false,true,false,true,true,true,true,false],18)),(some (false,[false,false,true,false,true,true,true,true,false],19)),(some (false,[false,true,false,false,false,false,true,true],172)),(some (false,[false,true,false,false,false,false,true,true],174)),(some (false,[false,true,true,false,true,false,true,false],97)),(some (false,[false,true,true,true,false,false,false,true],234))] (by decide +kernel)
theorem pos14 : goodWrites editsTarget270 bad14 := w_editTarget270_00
theorem carry14 : carries bad13 bad14 editsTarget270 = true := by decide +kernel
def led14 : Ledger := applyEdits editsTarget270 led13
theorem pass14 : passes led14 bad14 := pass_step led13 bad13 bad14 editsTarget270 pass13 pos14 carry14
#print axioms pass14
end FifthStrict.Endpoint
