import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0252
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r252box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r252packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r252located : AngleRoots.atRoot 252 = some r252box := by decide +kernel
theorem r252checked : DirectRoute.integerCheck EmptyLedger [] r252packet r252box = true := by decide +kernel
theorem r252strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r252box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r252packet r252box r252checked p w inside
theorem r252enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r252box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r252strict p w hit)
#print axioms r252strict
#print axioms r252enters
end FifthStrict.CloudRoute.NewPureRoot0252
