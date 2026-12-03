import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0728
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r728box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r728packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r728located : AngleRoots.atRoot 728 = some r728box := by decide +kernel
theorem r728checked : DirectRoute.integerCheck EmptyLedger [] r728packet r728box = true := by decide +kernel
theorem r728strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r728box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r728packet r728box r728checked p w inside
theorem r728enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r728box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r728strict p w hit)
#print axioms r728strict
#print axioms r728enters
end FifthStrict.CloudRoute.NewPureRoot0728
