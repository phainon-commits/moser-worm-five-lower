import Cloud.Route.Crop.AppliedLinksPart0030Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0030Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((30,112,2,0),P30L112S2O0.box),((30,112,3,0),P30L112S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP30L112S2O0 : source (30,112,2,0) = some P30L112S2O0.box := by decide +kernel
theorem sourceP30L112S3O0 : source (30,112,3,0) = some P30L112S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (30,112,2,0) ∨ k = (30,112,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0030.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P30L112S2O0.box = b := Option.some.inj (sourceP30L112S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0030Block0000.rowP30L112S2O0 p w inside
  · subst k
    have same : P30L112S3O0.box = b := Option.some.inj (sourceP30L112S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0030Block0000.rowP30L112S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0030Block0000
