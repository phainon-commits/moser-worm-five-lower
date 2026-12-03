import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0222
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r222box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r222packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r222located : AngleRoots.atRoot 222 = some r222box := by decide +kernel
theorem r222checked : DirectRoute.integerCheck EmptyLedger [] r222packet r222box = true := by decide +kernel
theorem r222strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r222box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r222packet r222box r222checked p w inside
theorem r222enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r222box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r222strict p w hit)
#print axioms r222strict
#print axioms r222enters
end FifthStrict.CloudRoute.NewPureRoot0222
