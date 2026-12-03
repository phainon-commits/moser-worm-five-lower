import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0704
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r704box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r704packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r704located : AngleRoots.atRoot 704 = some r704box := by decide +kernel
theorem r704checked : DirectRoute.integerCheck EmptyLedger [] r704packet r704box = true := by decide +kernel
theorem r704strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r704box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r704packet r704box r704checked p w inside
theorem r704enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r704box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r704strict p w hit)
#print axioms r704strict
#print axioms r704enters
end FifthStrict.CloudRoute.NewPureRoot0704
