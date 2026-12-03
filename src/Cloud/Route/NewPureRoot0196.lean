import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0196
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r196box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r196packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r196located : AngleRoots.atRoot 196 = some r196box := by decide +kernel
theorem r196checked : DirectRoute.integerCheck EmptyLedger [] r196packet r196box = true := by decide +kernel
theorem r196strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r196box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r196packet r196box r196checked p w inside
theorem r196enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r196box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r196strict p w hit)
#print axioms r196strict
#print axioms r196enters
end FifthStrict.CloudRoute.NewPureRoot0196
