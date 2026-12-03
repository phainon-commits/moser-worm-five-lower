import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0182
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r182box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r182packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r182located : AngleRoots.atRoot 182 = some r182box := by decide +kernel
theorem r182checked : DirectRoute.integerCheck EmptyLedger [] r182packet r182box = true := by decide +kernel
theorem r182strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r182box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r182packet r182box r182checked p w inside
theorem r182enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r182box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r182strict p w hit)
#print axioms r182strict
#print axioms r182enters
end FifthStrict.CloudRoute.NewPureRoot0182
