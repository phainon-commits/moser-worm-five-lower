import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0216
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r216box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r216packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r216located : AngleRoots.atRoot 216 = some r216box := by decide +kernel
theorem r216checked : DirectRoute.integerCheck EmptyLedger [] r216packet r216box = true := by decide +kernel
theorem r216strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r216box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r216packet r216box r216checked p w inside
theorem r216enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r216box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r216strict p w hit)
#print axioms r216strict
#print axioms r216enters
end FifthStrict.CloudRoute.NewPureRoot0216
