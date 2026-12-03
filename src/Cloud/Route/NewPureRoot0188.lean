import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0188
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r188box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def r188packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r188located : AngleRoots.atRoot 188 = some r188box := by decide +kernel
theorem r188checked : DirectRoute.integerCheck EmptyLedger [] r188packet r188box = true := by decide +kernel
theorem r188strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r188box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r188packet r188box r188checked p w inside
theorem r188enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r188box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r188strict p w hit)
#print axioms r188strict
#print axioms r188enters
end FifthStrict.CloudRoute.NewPureRoot0188
