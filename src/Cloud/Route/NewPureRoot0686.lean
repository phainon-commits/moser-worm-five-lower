import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0686
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r686box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r686packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r686located : AngleRoots.atRoot 686 = some r686box := by decide +kernel
theorem r686checked : DirectRoute.integerCheck EmptyLedger [] r686packet r686box = true := by decide +kernel
theorem r686strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r686box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r686packet r686box r686checked p w inside
theorem r686enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r686box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r686strict p w hit)
#print axioms r686strict
#print axioms r686enters
end FifthStrict.CloudRoute.NewPureRoot0686
