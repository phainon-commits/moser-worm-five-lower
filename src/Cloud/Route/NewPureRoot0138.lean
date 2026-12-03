import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0138
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r138box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r138packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r138located : AngleRoots.atRoot 138 = some r138box := by decide +kernel
theorem r138checked : DirectRoute.integerCheck EmptyLedger [] r138packet r138box = true := by decide +kernel
theorem r138strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r138box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r138packet r138box r138checked p w inside
theorem r138enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r138box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r138strict p w hit)
#print axioms r138strict
#print axioms r138enters
end FifthStrict.CloudRoute.NewPureRoot0138
