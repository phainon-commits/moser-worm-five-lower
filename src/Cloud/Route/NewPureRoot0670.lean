import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0670
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r670box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r670packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r670located : AngleRoots.atRoot 670 = some r670box := by decide +kernel
theorem r670checked : DirectRoute.integerCheck EmptyLedger [] r670packet r670box = true := by decide +kernel
theorem r670strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r670box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r670packet r670box r670checked p w inside
theorem r670enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r670box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r670strict p w hit)
#print axioms r670strict
#print axioms r670enters
end FifthStrict.CloudRoute.NewPureRoot0670
