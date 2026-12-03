import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0210
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r210box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r210packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r210located : AngleRoots.atRoot 210 = some r210box := by decide +kernel
theorem r210checked : DirectRoute.integerCheck EmptyLedger [] r210packet r210box = true := by decide +kernel
theorem r210strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r210box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r210packet r210box r210checked p w inside
theorem r210enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r210box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r210strict p w hit)
#print axioms r210strict
#print axioms r210enters
end FifthStrict.CloudRoute.NewPureRoot0210
