import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0180
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r180box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r180packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r180located : AngleRoots.atRoot 180 = some r180box := by decide +kernel
theorem r180checked : DirectRoute.integerCheck EmptyLedger [] r180packet r180box = true := by decide +kernel
theorem r180strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r180box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r180packet r180box r180checked p w inside
theorem r180enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r180box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r180strict p w hit)
#print axioms r180strict
#print axioms r180enters
end FifthStrict.CloudRoute.NewPureRoot0180
