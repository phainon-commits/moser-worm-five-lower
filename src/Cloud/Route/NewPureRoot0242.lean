import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0242
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r242box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def r242packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r242located : AngleRoots.atRoot 242 = some r242box := by decide +kernel
theorem r242checked : DirectRoute.integerCheck EmptyLedger [] r242packet r242box = true := by decide +kernel
theorem r242strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r242box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r242packet r242box r242checked p w inside
theorem r242enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r242box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r242strict p w hit)
#print axioms r242strict
#print axioms r242enters
end FifthStrict.CloudRoute.NewPureRoot0242
