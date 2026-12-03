import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0682
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r682box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def r682packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r682located : AngleRoots.atRoot 682 = some r682box := by decide +kernel
theorem r682checked : DirectRoute.integerCheck EmptyLedger [] r682packet r682box = true := by decide +kernel
theorem r682strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r682box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r682packet r682box r682checked p w inside
theorem r682enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r682box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r682strict p w hit)
#print axioms r682strict
#print axioms r682enters
end FifthStrict.CloudRoute.NewPureRoot0682
