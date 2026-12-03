import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0204
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r204box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r204packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r204located : AngleRoots.atRoot 204 = some r204box := by decide +kernel
theorem r204checked : DirectRoute.integerCheck EmptyLedger [] r204packet r204box = true := by decide +kernel
theorem r204strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r204box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r204packet r204box r204checked p w inside
theorem r204enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r204box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r204strict p w hit)
#print axioms r204strict
#print axioms r204enters
end FifthStrict.CloudRoute.NewPureRoot0204
