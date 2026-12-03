import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0192
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r192box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r192packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r192located : AngleRoots.atRoot 192 = some r192box := by decide +kernel
theorem r192checked : DirectRoute.integerCheck EmptyLedger [] r192packet r192box = true := by decide +kernel
theorem r192strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r192box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r192packet r192box r192checked p w inside
theorem r192enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r192box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r192strict p w hit)
#print axioms r192strict
#print axioms r192enters
end FifthStrict.CloudRoute.NewPureRoot0192
