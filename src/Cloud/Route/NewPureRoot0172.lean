import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0172
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r172box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r172packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r172located : AngleRoots.atRoot 172 = some r172box := by decide +kernel
theorem r172checked : DirectRoute.integerCheck EmptyLedger [] r172packet r172box = true := by decide +kernel
theorem r172strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r172box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r172packet r172box r172checked p w inside
theorem r172enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r172box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r172strict p w hit)
#print axioms r172strict
#print axioms r172enters
end FifthStrict.CloudRoute.NewPureRoot0172
