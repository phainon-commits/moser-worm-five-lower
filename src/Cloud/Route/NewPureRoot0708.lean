import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0708
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r708box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r708packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r708located : AngleRoots.atRoot 708 = some r708box := by decide +kernel
theorem r708checked : DirectRoute.integerCheck EmptyLedger [] r708packet r708box = true := by decide +kernel
theorem r708strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r708box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r708packet r708box r708checked p w inside
theorem r708enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r708box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r708strict p w hit)
#print axioms r708strict
#print axioms r708enters
end FifthStrict.CloudRoute.NewPureRoot0708
