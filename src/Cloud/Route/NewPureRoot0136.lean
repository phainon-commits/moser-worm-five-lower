import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0136
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r136box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r136packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r136located : AngleRoots.atRoot 136 = some r136box := by decide +kernel
theorem r136checked : DirectRoute.integerCheck EmptyLedger [] r136packet r136box = true := by decide +kernel
theorem r136strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r136box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r136packet r136box r136checked p w inside
theorem r136enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r136box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r136strict p w hit)
#print axioms r136strict
#print axioms r136enters
end FifthStrict.CloudRoute.NewPureRoot0136
