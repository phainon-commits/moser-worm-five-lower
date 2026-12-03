import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0130
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r130box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r130packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r130located : AngleRoots.atRoot 130 = some r130box := by decide +kernel
theorem r130checked : DirectRoute.integerCheck EmptyLedger [] r130packet r130box = true := by decide +kernel
theorem r130strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r130box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r130packet r130box r130checked p w inside
theorem r130enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r130box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r130strict p w hit)
#print axioms r130strict
#print axioms r130enters
end FifthStrict.CloudRoute.NewPureRoot0130
