import Dec03.AngleRoots
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.NewPureRoot0752
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r752box : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(113187804032455044,169781706048682566),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def r752packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r752located : AngleRoots.atRoot 752 = some r752box := by decide +kernel
theorem r752checked : DirectRoute.integerCheck EmptyLedger [] r752packet r752box = true := by decide +kernel
theorem r752strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r752box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r752packet r752box r752checked p w inside
theorem r752enters (ledger : Ledger) : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p r752box → U4 < normArea5 p w ∨ member (nativeCoord p) ledger :=
  fun p w hit => Or.inl (r752strict p w hit)
#print axioms r752strict
#print axioms r752enters
end FifthStrict.CloudRoute.NewPureRoot0752
