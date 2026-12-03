import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0186
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r186box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r186packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r186located : AngleRoots.atRoot 186 = some r186box := by decide +kernel
theorem r186checked : DirectRoute.integerCheck EmptyLedger [] r186packet r186box = true := by decide +kernel
theorem r186strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r186box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r186packet r186box r186checked p w inside
theorem r186enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r186box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r186strict p w hit)
#print axioms r186strict
#print axioms r186enters
end FifthStrict.CloudRoute.NewPureRoot0186
