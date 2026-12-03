import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0246
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r246box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r246packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r246located : AngleRoots.atRoot 246 = some r246box := by decide +kernel
theorem r246checked : DirectRoute.integerCheck EmptyLedger [] r246packet r246box = true := by decide +kernel
theorem r246strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r246box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r246packet r246box r246checked p w inside
theorem r246enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r246box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r246strict p w hit)
#print axioms r246strict
#print axioms r246enters
end FifthStrict.CloudRoute.NewPureRoot0246
