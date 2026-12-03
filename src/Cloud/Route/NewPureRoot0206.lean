import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0206
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r206box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r206packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r206located : AngleRoots.atRoot 206 = some r206box := by decide +kernel
theorem r206checked : DirectRoute.integerCheck EmptyLedger [] r206packet r206box = true := by decide +kernel
theorem r206strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r206box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r206packet r206box r206checked p w inside
theorem r206enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r206box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r206strict p w hit)
#print axioms r206strict
#print axioms r206enters
end FifthStrict.CloudRoute.NewPureRoot0206
