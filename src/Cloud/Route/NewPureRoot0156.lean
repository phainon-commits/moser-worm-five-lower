import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0156
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r156box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r156packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r156located : AngleRoots.atRoot 156 = some r156box := by decide +kernel
theorem r156checked : DirectRoute.integerCheck EmptyLedger [] r156packet r156box = true := by decide +kernel
theorem r156strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r156box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r156packet r156box r156checked p w inside
theorem r156enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r156box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r156strict p w hit)
#print axioms r156strict
#print axioms r156enters
end FifthStrict.CloudRoute.NewPureRoot0156
