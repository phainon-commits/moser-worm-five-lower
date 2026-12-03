import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0154
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r154box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r154packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r154located : AngleRoots.atRoot 154 = some r154box := by decide +kernel
theorem r154checked : DirectRoute.integerCheck EmptyLedger [] r154packet r154box = true := by decide +kernel
theorem r154strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r154box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r154packet r154box r154checked p w inside
theorem r154enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r154box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r154strict p w hit)
#print axioms r154strict
#print axioms r154enters
end FifthStrict.CloudRoute.NewPureRoot0154
