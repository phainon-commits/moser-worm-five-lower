import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0678
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r678box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def r678packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r678located : AngleRoots.atRoot 678 = some r678box := by decide +kernel
theorem r678checked : DirectRoute.integerCheck EmptyLedger [] r678packet r678box = true := by decide +kernel
theorem r678strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r678box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r678packet r678box r678checked p w inside
theorem r678enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r678box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r678strict p w hit)
#print axioms r678strict
#print axioms r678enters
end FifthStrict.CloudRoute.NewPureRoot0678
