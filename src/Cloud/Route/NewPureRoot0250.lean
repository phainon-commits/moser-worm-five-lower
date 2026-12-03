import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0250
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r250box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r250packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r250located : AngleRoots.atRoot 250 = some r250box := by decide +kernel
theorem r250checked : DirectRoute.integerCheck EmptyLedger [] r250packet r250box = true := by decide +kernel
theorem r250strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r250box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r250packet r250box r250checked p w inside
theorem r250enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r250box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r250strict p w hit)
#print axioms r250strict
#print axioms r250enters
end FifthStrict.CloudRoute.NewPureRoot0250
