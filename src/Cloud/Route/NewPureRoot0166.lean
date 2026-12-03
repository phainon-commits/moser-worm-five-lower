import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0166
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r166box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r166packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r166located : AngleRoots.atRoot 166 = some r166box := by decide +kernel
theorem r166checked : DirectRoute.integerCheck EmptyLedger [] r166packet r166box = true := by decide +kernel
theorem r166strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r166box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r166packet r166box r166checked p w inside
theorem r166enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r166box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r166strict p w hit)
#print axioms r166strict
#print axioms r166enters
end FifthStrict.CloudRoute.NewPureRoot0166
