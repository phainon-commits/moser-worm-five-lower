import Cloud.Geometry.OpenCuts
import Cloud.Late.Core
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
theorem applies (bank : List Cut) (proofs : Sound bank) (b : Box) (t : Program)
    (checked : accepts bank.toArray b t = true) : CloudLate.Reaches b := by
  intro p w hit
  obtain ⟨c,sel,inside⟩ := accepts_sound nativeReal nativeReal_mono le_trans le_total
    (nativeCoord p) 0 bank.toArray b t checked hit
  obtain ⟨i,found⟩ := picks sel
  have inBank : c ∈ bank := by simpa using Array.mem_of_getElem? found
  exact .inl (proofs c inBank p w inside)
end FifthStrict.CloudLateUnion
