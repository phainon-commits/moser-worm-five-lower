import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0732
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r732box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r732packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r732located : AngleRoots.atRoot 732 = some r732box := by decide +kernel
theorem r732checked : DirectRoute.integerCheck EmptyLedger [] r732packet r732box = true := by decide +kernel
theorem r732strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r732box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r732packet r732box r732checked p w inside
theorem r732enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r732box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r732strict p w hit)
#print axioms r732strict
#print axioms r732enters
end FifthStrict.CloudRoute.NewPureRoot0732
