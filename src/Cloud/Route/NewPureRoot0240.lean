import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0240
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r240box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r240packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r240located : AngleRoots.atRoot 240 = some r240box := by decide +kernel
theorem r240checked : DirectRoute.integerCheck EmptyLedger [] r240packet r240box = true := by decide +kernel
theorem r240strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r240box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r240packet r240box r240checked p w inside
theorem r240enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r240box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r240strict p w hit)
#print axioms r240strict
#print axioms r240enters
end FifthStrict.CloudRoute.NewPureRoot0240
