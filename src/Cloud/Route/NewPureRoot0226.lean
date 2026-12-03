import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0226
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r226box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r226packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r226located : AngleRoots.atRoot 226 = some r226box := by decide +kernel
theorem r226checked : DirectRoute.integerCheck EmptyLedger [] r226packet r226box = true := by decide +kernel
theorem r226strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r226box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r226packet r226box r226checked p w inside
theorem r226enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r226box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r226strict p w hit)
#print axioms r226strict
#print axioms r226enters
end FifthStrict.CloudRoute.NewPureRoot0226
