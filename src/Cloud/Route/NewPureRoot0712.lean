import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0712
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r712box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r712packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r712located : AngleRoots.atRoot 712 = some r712box := by decide +kernel
theorem r712checked : DirectRoute.integerCheck EmptyLedger [] r712packet r712box = true := by decide +kernel
theorem r712strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r712box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r712packet r712box r712checked p w inside
theorem r712enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r712box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r712strict p w hit)
#print axioms r712strict
#print axioms r712enters
end FifthStrict.CloudRoute.NewPureRoot0712
