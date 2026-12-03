import Cloud.Route.Crop.AppliedLinksPart0588Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0588Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((588,86,0,0),P588L86S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP588L86S0O0 : source (588,86,0,0) = some P588L86S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (588,86,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0588.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  have h0 := source_cases k b found
  subst k
  have same : P588L86S0O0.box = b := Option.some.inj (sourceP588L86S0O0.symm.trans found)
  subst b
  exact AppliedLinksPart0588Block0000.rowP588L86S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0588Block0000
