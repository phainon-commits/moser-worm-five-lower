import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0162
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r162box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r162packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r162located : AngleRoots.atRoot 162 = some r162box := by decide +kernel
theorem r162checked : DirectRoute.integerCheck EmptyLedger [] r162packet r162box = true := by decide +kernel
theorem r162strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r162box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r162packet r162box r162checked p w inside
theorem r162enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r162box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r162strict p w hit)
#print axioms r162strict
#print axioms r162enters
end FifthStrict.CloudRoute.NewPureRoot0162
