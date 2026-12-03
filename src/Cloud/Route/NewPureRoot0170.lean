import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0170
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r170box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r170packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r170located : AngleRoots.atRoot 170 = some r170box := by decide +kernel
theorem r170checked : DirectRoute.integerCheck EmptyLedger [] r170packet r170box = true := by decide +kernel
theorem r170strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r170box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r170packet r170box r170checked p w inside
theorem r170enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r170box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r170strict p w hit)
#print axioms r170strict
#print axioms r170enters
end FifthStrict.CloudRoute.NewPureRoot0170
