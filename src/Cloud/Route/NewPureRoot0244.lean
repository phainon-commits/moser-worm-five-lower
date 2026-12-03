import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0244
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r244box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r244packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r244located : AngleRoots.atRoot 244 = some r244box := by decide +kernel
theorem r244checked : DirectRoute.integerCheck EmptyLedger [] r244packet r244box = true := by decide +kernel
theorem r244strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r244box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r244packet r244box r244checked p w inside
theorem r244enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r244box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r244strict p w hit)
#print axioms r244strict
#print axioms r244enters
end FifthStrict.CloudRoute.NewPureRoot0244
