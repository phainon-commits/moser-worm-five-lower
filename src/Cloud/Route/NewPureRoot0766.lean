import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0766
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r766box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r766packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r766located : AngleRoots.atRoot 766 = some r766box := by decide +kernel
theorem r766checked : DirectRoute.integerCheck EmptyLedger [] r766packet r766box = true := by decide +kernel
theorem r766strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r766box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r766packet r766box r766checked p w inside
theorem r766enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r766box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r766strict p w hit)
#print axioms r766strict
#print axioms r766enters
end FifthStrict.CloudRoute.NewPureRoot0766
