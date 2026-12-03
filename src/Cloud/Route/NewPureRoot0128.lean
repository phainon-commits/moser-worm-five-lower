import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0128
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r128box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r128packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r128located : AngleRoots.atRoot 128 = some r128box := by decide +kernel
theorem r128checked : DirectRoute.integerCheck EmptyLedger [] r128packet r128box = true := by decide +kernel
theorem r128strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r128box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r128packet r128box r128checked p w inside
theorem r128enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r128box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r128strict p w hit)
#print axioms r128strict
#print axioms r128enters
end FifthStrict.CloudRoute.NewPureRoot0128
