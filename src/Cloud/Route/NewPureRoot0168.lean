import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0168
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r168box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r168packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r168located : AngleRoots.atRoot 168 = some r168box := by decide +kernel
theorem r168checked : DirectRoute.integerCheck EmptyLedger [] r168packet r168box = true := by decide +kernel
theorem r168strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r168box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r168packet r168box r168checked p w inside
theorem r168enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r168box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r168strict p w hit)
#print axioms r168strict
#print axioms r168enters
end FifthStrict.CloudRoute.NewPureRoot0168
