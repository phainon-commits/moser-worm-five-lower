import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0220
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r220box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r220packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r220located : AngleRoots.atRoot 220 = some r220box := by decide +kernel
theorem r220checked : DirectRoute.integerCheck EmptyLedger [] r220packet r220box = true := by decide +kernel
theorem r220strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r220box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r220packet r220box r220checked p w inside
theorem r220enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r220box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r220strict p w hit)
#print axioms r220strict
#print axioms r220enters
end FifthStrict.CloudRoute.NewPureRoot0220
