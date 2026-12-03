import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0194
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r194box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r194packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r194located : AngleRoots.atRoot 194 = some r194box := by decide +kernel
theorem r194checked : DirectRoute.integerCheck EmptyLedger [] r194packet r194box = true := by decide +kernel
theorem r194strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r194box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r194packet r194box r194checked p w inside
theorem r194enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r194box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r194strict p w hit)
#print axioms r194strict
#print axioms r194enters
end FifthStrict.CloudRoute.NewPureRoot0194
