import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0248
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r248box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r248packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r248located : AngleRoots.atRoot 248 = some r248box := by decide +kernel
theorem r248checked : DirectRoute.integerCheck EmptyLedger [] r248packet r248box = true := by decide +kernel
theorem r248strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r248box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r248packet r248box r248checked p w inside
theorem r248enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r248box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r248strict p w hit)
#print axioms r248strict
#print axioms r248enters
end FifthStrict.CloudRoute.NewPureRoot0248
