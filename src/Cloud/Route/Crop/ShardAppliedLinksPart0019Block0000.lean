import Cloud.Route.Crop.AppliedLinksPart0019Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0019Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((19,95,3,0),P19L95S3O0.box),((19,102,3,0),P19L102S3O0.box),((19,102,4,0),P19L102S4O0.box),((19,102,5,0),P19L102S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP19L95S3O0 : source (19,95,3,0) = some P19L95S3O0.box := by decide +kernel
theorem sourceP19L102S3O0 : source (19,102,3,0) = some P19L102S3O0.box := by decide +kernel
theorem sourceP19L102S4O0 : source (19,102,4,0) = some P19L102S4O0.box := by decide +kernel
theorem sourceP19L102S5O0 : source (19,102,5,0) = some P19L102S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (19,95,3,0) ∨ k = (19,102,3,0) ∨ k = (19,102,4,0) ∨ k = (19,102,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0019.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P19L95S3O0.box = b := Option.some.inj (sourceP19L95S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0019Block0000.rowP19L95S3O0 p w inside
  · subst k
    have same : P19L102S3O0.box = b := Option.some.inj (sourceP19L102S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0019Block0000.rowP19L102S3O0 p w inside
  · subst k
    have same : P19L102S4O0.box = b := Option.some.inj (sourceP19L102S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0019Block0000.rowP19L102S4O0 p w inside
  · subst k
    have same : P19L102S5O0.box = b := Option.some.inj (sourceP19L102S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0019Block0000.rowP19L102S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0019Block0000
