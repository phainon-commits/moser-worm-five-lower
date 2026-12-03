import Dec03.WriteStep14
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad15 : List Key := [(609,1880,1,1)]
theorem w_editScout832_00 : goodWrites editScout832_00 bad15 := checkRows_sound _ _ [(some (false,[true,true,true,false,false,false,true,false],175)),(some (false,[true,true,true,false,false,false,true,false],176)),(some (false,[true,true,true,false,false,false,true,false],177)),(some (false,[true,true,true,false,false,false,true,false],178)),(some (false,[true,true,true,false,false,false,true,false],179)),(some (false,[true,true,true,false,false,false,true,false],180)),(some (false,[true,true,true,false,false,false,true,false],181)),(some (false,[true,true,true,false,false,false,true,false],182)),(some (false,[true,true,true,false,false,false,true,false],183)),(some (false,[true,true,true,false,false,false,true,false],184)),(some (false,[true,true,true,false,false,false,true,false],185)),(some (false,[true,true,true,false,false,false,true,false],186)),(some (false,[true,true,true,false,false,false,true,false],187)),(some (false,[true,true,true,false,false,false,true,false],188))] (by decide +kernel)
theorem pos15 : goodWrites editsScout832 bad15 := w_editScout832_00
theorem carry15 : carries bad14 bad15 editsScout832 = true := by decide +kernel
def led15 : Ledger := applyEdits editsScout832 led14
theorem pass15 : passes led15 bad15 := pass_step led14 bad14 bad15 editsScout832 pass14 pos15 carry15
#print axioms pass15
end FifthStrict.Endpoint
