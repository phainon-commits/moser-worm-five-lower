import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0236
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r236box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r236packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r236located : AngleRoots.atRoot 236 = some r236box := by decide +kernel
theorem r236checked : DirectRoute.integerCheck EmptyLedger [] r236packet r236box = true := by decide +kernel
theorem r236strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r236box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r236packet r236box r236checked p w inside
theorem r236enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r236box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r236strict p w hit)
#print axioms r236strict
#print axioms r236enters
end FifthStrict.CloudRoute.NewPureRoot0236
