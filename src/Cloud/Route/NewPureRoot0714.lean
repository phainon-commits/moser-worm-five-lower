import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0714
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r714box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r714packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r714located : AngleRoots.atRoot 714 = some r714box := by decide +kernel
theorem r714checked : DirectRoute.integerCheck EmptyLedger [] r714packet r714box = true := by decide +kernel
theorem r714strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r714box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r714packet r714box r714checked p w inside
theorem r714enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r714box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r714strict p w hit)
#print axioms r714strict
#print axioms r714enters
end FifthStrict.CloudRoute.NewPureRoot0714
