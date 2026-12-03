import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0230
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r230box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r230packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r230located : AngleRoots.atRoot 230 = some r230box := by decide +kernel
theorem r230checked : DirectRoute.integerCheck EmptyLedger [] r230packet r230box = true := by decide +kernel
theorem r230strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r230box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r230packet r230box r230checked p w inside
theorem r230enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r230box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r230strict p w hit)
#print axioms r230strict
#print axioms r230enters
end FifthStrict.CloudRoute.NewPureRoot0230
