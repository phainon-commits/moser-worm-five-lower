import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0228
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r228box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r228packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r228located : AngleRoots.atRoot 228 = some r228box := by decide +kernel
theorem r228checked : DirectRoute.integerCheck EmptyLedger [] r228packet r228box = true := by decide +kernel
theorem r228strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r228box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r228packet r228box r228checked p w inside
theorem r228enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r228box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r228strict p w hit)
#print axioms r228strict
#print axioms r228enters
end FifthStrict.CloudRoute.NewPureRoot0228
