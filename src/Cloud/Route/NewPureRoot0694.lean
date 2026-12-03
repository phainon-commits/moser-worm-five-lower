import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0694
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r694box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r694packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r694located : AngleRoots.atRoot 694 = some r694box := by decide +kernel
theorem r694checked : DirectRoute.integerCheck EmptyLedger [] r694packet r694box = true := by decide +kernel
theorem r694strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r694box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r694packet r694box r694checked p w inside
theorem r694enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r694box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r694strict p w hit)
#print axioms r694strict
#print axioms r694enters
end FifthStrict.CloudRoute.NewPureRoot0694
