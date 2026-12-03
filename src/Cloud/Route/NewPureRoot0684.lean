import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0684
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r684box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r684packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r684located : AngleRoots.atRoot 684 = some r684box := by decide +kernel
theorem r684checked : DirectRoute.integerCheck EmptyLedger [] r684packet r684box = true := by decide +kernel
theorem r684strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r684box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r684packet r684box r684checked p w inside
theorem r684enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r684box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r684strict p w hit)
#print axioms r684strict
#print axioms r684enters
end FifthStrict.CloudRoute.NewPureRoot0684
