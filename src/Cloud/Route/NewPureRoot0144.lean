import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0144
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r144box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r144packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r144located : AngleRoots.atRoot 144 = some r144box := by decide +kernel
theorem r144checked : DirectRoute.integerCheck EmptyLedger [] r144packet r144box = true := by decide +kernel
theorem r144strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r144box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r144packet r144box r144checked p w inside
theorem r144enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r144box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r144strict p w hit)
#print axioms r144strict
#print axioms r144enters
end FifthStrict.CloudRoute.NewPureRoot0144
