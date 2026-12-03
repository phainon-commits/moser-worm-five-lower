import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0134
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r134box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r134packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r134located : AngleRoots.atRoot 134 = some r134box := by decide +kernel
theorem r134checked : DirectRoute.integerCheck EmptyLedger [] r134packet r134box = true := by decide +kernel
theorem r134strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r134box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r134packet r134box r134checked p w inside
theorem r134enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r134box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r134strict p w hit)
#print axioms r134strict
#print axioms r134enters
end FifthStrict.CloudRoute.NewPureRoot0134
