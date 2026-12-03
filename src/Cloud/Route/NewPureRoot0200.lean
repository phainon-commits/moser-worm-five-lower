import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0200
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r200box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r200packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r200located : AngleRoots.atRoot 200 = some r200box := by decide +kernel
theorem r200checked : DirectRoute.integerCheck EmptyLedger [] r200packet r200box = true := by decide +kernel
theorem r200strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r200box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r200packet r200box r200checked p w inside
theorem r200enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r200box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r200strict p w hit)
#print axioms r200strict
#print axioms r200enters
end FifthStrict.CloudRoute.NewPureRoot0200
