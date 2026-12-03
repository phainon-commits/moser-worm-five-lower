import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0208
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r208box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r208packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r208located : AngleRoots.atRoot 208 = some r208box := by decide +kernel
theorem r208checked : DirectRoute.integerCheck EmptyLedger [] r208packet r208box = true := by decide +kernel
theorem r208strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r208box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r208packet r208box r208checked p w inside
theorem r208enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r208box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r208strict p w hit)
#print axioms r208strict
#print axioms r208enters
end FifthStrict.CloudRoute.NewPureRoot0208
