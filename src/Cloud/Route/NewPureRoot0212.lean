import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0212
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r212box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r212packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r212located : AngleRoots.atRoot 212 = some r212box := by decide +kernel
theorem r212checked : DirectRoute.integerCheck EmptyLedger [] r212packet r212box = true := by decide +kernel
theorem r212strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r212box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r212packet r212box r212checked p w inside
theorem r212enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r212box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r212strict p w hit)
#print axioms r212strict
#print axioms r212enters
end FifthStrict.CloudRoute.NewPureRoot0212
