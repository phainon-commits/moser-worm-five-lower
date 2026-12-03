import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0640
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r640box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r640packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r640located : AngleRoots.atRoot 640 = some r640box := by decide +kernel
theorem r640checked : DirectRoute.integerCheck EmptyLedger [] r640packet r640box = true := by decide +kernel
theorem r640strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r640box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r640packet r640box r640checked p w inside
theorem r640enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r640box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r640strict p w hit)
#print axioms r640strict
#print axioms r640enters
end FifthStrict.CloudRoute.NewPureRoot0640
