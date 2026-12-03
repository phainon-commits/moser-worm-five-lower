import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0692
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r692box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r692packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r692located : AngleRoots.atRoot 692 = some r692box := by decide +kernel
theorem r692checked : DirectRoute.integerCheck EmptyLedger [] r692packet r692box = true := by decide +kernel
theorem r692strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r692box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r692packet r692box r692checked p w inside
theorem r692enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r692box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r692strict p w hit)
#print axioms r692strict
#print axioms r692enters
end FifthStrict.CloudRoute.NewPureRoot0692
