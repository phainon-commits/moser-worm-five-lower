import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0190
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r190box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r190packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r190located : AngleRoots.atRoot 190 = some r190box := by decide +kernel
theorem r190checked : DirectRoute.integerCheck EmptyLedger [] r190packet r190box = true := by decide +kernel
theorem r190strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r190box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r190packet r190box r190checked p w inside
theorem r190enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r190box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r190strict p w hit)
#print axioms r190strict
#print axioms r190enters
end FifthStrict.CloudRoute.NewPureRoot0190
