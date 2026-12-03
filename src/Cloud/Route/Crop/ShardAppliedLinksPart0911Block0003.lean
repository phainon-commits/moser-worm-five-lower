import Cloud.Route.Crop.AppliedLinksPart0911Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((911,3370,0,0),P911L3370S0O0.box),((911,3370,1,0),P911L3370S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP911L3370S0O0 : source (911,3370,0,0) = some P911L3370S0O0.box := by decide +kernel
theorem sourceP911L3370S1O0 : source (911,3370,1,0) = some P911L3370S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (911,3370,0,0) ∨ k = (911,3370,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0911.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P911L3370S0O0.box = b := Option.some.inj (sourceP911L3370S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0003.rowP911L3370S0O0 p w inside
  · subst k
    have same : P911L3370S1O0.box = b := Option.some.inj (sourceP911L3370S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0003.rowP911L3370S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0003
