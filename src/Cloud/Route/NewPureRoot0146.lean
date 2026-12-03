import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0146
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r146box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r146packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r146located : AngleRoots.atRoot 146 = some r146box := by decide +kernel
theorem r146checked : DirectRoute.integerCheck EmptyLedger [] r146packet r146box = true := by decide +kernel
theorem r146strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r146box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r146packet r146box r146checked p w inside
theorem r146enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r146box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r146strict p w hit)
#print axioms r146strict
#print axioms r146enters
end FifthStrict.CloudRoute.NewPureRoot0146
