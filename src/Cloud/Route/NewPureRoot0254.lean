import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0254
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r254box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r254packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r254located : AngleRoots.atRoot 254 = some r254box := by decide +kernel
theorem r254checked : DirectRoute.integerCheck EmptyLedger [] r254packet r254box = true := by decide +kernel
theorem r254strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r254box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r254packet r254box r254checked p w inside
theorem r254enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r254box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r254strict p w hit)
#print axioms r254strict
#print axioms r254enters
end FifthStrict.CloudRoute.NewPureRoot0254
