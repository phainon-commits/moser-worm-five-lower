import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0198
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r198box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r198packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r198located : AngleRoots.atRoot 198 = some r198box := by decide +kernel
theorem r198checked : DirectRoute.integerCheck EmptyLedger [] r198packet r198box = true := by decide +kernel
theorem r198strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r198box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r198packet r198box r198checked p w inside
theorem r198enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r198box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r198strict p w hit)
#print axioms r198strict
#print axioms r198enters
end FifthStrict.CloudRoute.NewPureRoot0198
