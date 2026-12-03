import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0652
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r652box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def r652packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r652located : AngleRoots.atRoot 652 = some r652box := by decide +kernel
theorem r652checked : DirectRoute.integerCheck EmptyLedger [] r652packet r652box = true := by decide +kernel
theorem r652strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r652box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r652packet r652box r652checked p w inside
theorem r652enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r652box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r652strict p w hit)
#print axioms r652strict
#print axioms r652enters
end FifthStrict.CloudRoute.NewPureRoot0652
