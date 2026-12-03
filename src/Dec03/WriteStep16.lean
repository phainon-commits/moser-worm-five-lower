import Dec03.WriteStep15
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad16 : List Key := [(609,1880,1,1)]
theorem w_editScout768_00 : goodWrites editScout768_00 bad16 := checkRows_sound _ _ [(some (false,[true,true,false,false,true,false,false,false],159)),(some (false,[true,true,false,false,true,false,false,false],160)),(some (false,[true,true,false,false,true,false,false,false],161)),(some (false,[true,true,false,false,true,false,false,false],162)),(some (false,[true,true,false,false,true,false,false,false],163)),(some (false,[true,true,false,false,true,false,false,false],164)),(some (false,[true,true,false,false,true,false,false,false],165)),(some (false,[true,true,false,false,true,false,false,false],166)),(some (false,[true,true,false,false,true,false,false,false],167)),(some (false,[true,true,false,false,true,false,false,false],168)),(some (false,[true,true,false,false,true,false,false,false],169)),(some (false,[true,true,false,false,true,false,false,false],170)),(some (false,[true,true,false,false,true,false,false,false],171)),(some (false,[true,true,false,false,true,false,false,false],172))] (by decide +kernel)
theorem pos16 : goodWrites editsScout768 bad16 := w_editScout768_00
theorem carry16 : carries bad15 bad16 editsScout768 = true := by decide +kernel
def led16 : Ledger := applyEdits editsScout768 led15
theorem pass16 : passes led16 bad16 := pass_step led15 bad15 bad16 editsScout768 pass15 pos16 carry16
#print axioms pass16
end FifthStrict.Endpoint
