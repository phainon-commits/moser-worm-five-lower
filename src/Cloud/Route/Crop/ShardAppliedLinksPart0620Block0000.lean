import Cloud.Route.Crop.AppliedLinksPart0620Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0620Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((620,105,0,0),P620L105S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP620L105S0O0 : source (620,105,0,0) = some P620L105S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (620,105,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0620.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  have h0 := source_cases k b found
  subst k
  have same : P620L105S0O0.box = b := Option.some.inj (sourceP620L105S0O0.symm.trans found)
  subst b
  exact AppliedLinksPart0620Block0000.rowP620L105S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0620Block0000
