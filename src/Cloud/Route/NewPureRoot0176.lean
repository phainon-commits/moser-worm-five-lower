import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0176
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r176box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r176packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r176located : AngleRoots.atRoot 176 = some r176box := by decide +kernel
theorem r176checked : DirectRoute.integerCheck EmptyLedger [] r176packet r176box = true := by decide +kernel
theorem r176strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r176box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r176packet r176box r176checked p w inside
theorem r176enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r176box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r176strict p w hit)
#print axioms r176strict
#print axioms r176enters
end FifthStrict.CloudRoute.NewPureRoot0176
