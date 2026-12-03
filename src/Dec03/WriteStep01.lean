import Dec03.WriteSteps
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad01 : List Key := []
theorem w_editStation8_00 : goodWrites editStation8_00 bad01 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos01 : goodWrites editsStation8 bad01 := w_editStation8_00
theorem carry01 : carries ([] : List Key) bad01 editsStation8 = true := by decide +kernel
def led01 : Ledger := applyEdits editsStation8 (fun _ => none)
theorem pass01 : passes led01 bad01 := pass_step (fun _ => none) ([] : List Key) bad01 editsStation8 origin_empty pos01 carry01
#print axioms pass01
end FifthStrict.Endpoint
