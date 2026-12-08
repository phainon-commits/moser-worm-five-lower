import Cloud.Route.Crop.AppliedLinksPart0768Block0095
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0095
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27446,3,0),P768L27446S3O0.box),((768,27446,5,0),P768L27446S5O0.box),((768,27446,6,0),P768L27446S6O0.box),((768,27451,2,0),P768L27451S2O0.box),((768,27451,9,0),P768L27451S9O0.box),((768,27451,10,0),P768L27451S10O0.box),((768,27452,2,0),P768L27452S2O0.box),((768,27453,8,0),P768L27453S8O0.box),((768,27453,9,0),P768L27453S9O0.box),((768,27454,3,0),P768L27454S3O0.box),((768,27454,6,0),P768L27454S6O0.box),((768,27454,9,0),P768L27454S9O0.box),((768,27454,11,0),P768L27454S11O0.box),((768,27454,13,0),P768L27454S13O0.box),((768,27457,16,0),P768L27457S16O0.box),((768,27457,18,0),P768L27457S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27446S3O0 : source (768,27446,3,0) = some P768L27446S3O0.box := by decide +kernel
theorem sourceP768L27446S5O0 : source (768,27446,5,0) = some P768L27446S5O0.box := by decide +kernel
theorem sourceP768L27446S6O0 : source (768,27446,6,0) = some P768L27446S6O0.box := by decide +kernel
theorem sourceP768L27451S2O0 : source (768,27451,2,0) = some P768L27451S2O0.box := by decide +kernel
theorem sourceP768L27451S9O0 : source (768,27451,9,0) = some P768L27451S9O0.box := by decide +kernel
theorem sourceP768L27451S10O0 : source (768,27451,10,0) = some P768L27451S10O0.box := by decide +kernel
theorem sourceP768L27452S2O0 : source (768,27452,2,0) = some P768L27452S2O0.box := by decide +kernel
theorem sourceP768L27453S8O0 : source (768,27453,8,0) = some P768L27453S8O0.box := by decide +kernel
theorem sourceP768L27453S9O0 : source (768,27453,9,0) = some P768L27453S9O0.box := by decide +kernel
theorem sourceP768L27454S3O0 : source (768,27454,3,0) = some P768L27454S3O0.box := by decide +kernel
theorem sourceP768L27454S6O0 : source (768,27454,6,0) = some P768L27454S6O0.box := by decide +kernel
theorem sourceP768L27454S9O0 : source (768,27454,9,0) = some P768L27454S9O0.box := by decide +kernel
theorem sourceP768L27454S11O0 : source (768,27454,11,0) = some P768L27454S11O0.box := by decide +kernel
theorem sourceP768L27454S13O0 : source (768,27454,13,0) = some P768L27454S13O0.box := by decide +kernel
theorem sourceP768L27457S16O0 : source (768,27457,16,0) = some P768L27457S16O0.box := by decide +kernel
theorem sourceP768L27457S18O0 : source (768,27457,18,0) = some P768L27457S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27446,3,0) ∨ k = (768,27446,5,0) ∨ k = (768,27446,6,0) ∨ k = (768,27451,2,0) ∨ k = (768,27451,9,0) ∨ k = (768,27451,10,0) ∨ k = (768,27452,2,0) ∨ k = (768,27453,8,0) ∨ k = (768,27453,9,0) ∨ k = (768,27454,3,0) ∨ k = (768,27454,6,0) ∨ k = (768,27454,9,0) ∨ k = (768,27454,11,0) ∨ k = (768,27454,13,0) ∨ k = (768,27457,16,0) ∨ k = (768,27457,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27446S3O0.box = b := Option.some.inj (sourceP768L27446S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27446S3O0 p w inside
  · subst k
    have same : P768L27446S5O0.box = b := Option.some.inj (sourceP768L27446S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27446S5O0 p w inside
  · subst k
    have same : P768L27446S6O0.box = b := Option.some.inj (sourceP768L27446S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27446S6O0 p w inside
  · subst k
    have same : P768L27451S2O0.box = b := Option.some.inj (sourceP768L27451S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27451S2O0 p w inside
  · subst k
    have same : P768L27451S9O0.box = b := Option.some.inj (sourceP768L27451S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27451S9O0 p w inside
  · subst k
    have same : P768L27451S10O0.box = b := Option.some.inj (sourceP768L27451S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27451S10O0 p w inside
  · subst k
    have same : P768L27452S2O0.box = b := Option.some.inj (sourceP768L27452S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27452S2O0 p w inside
  · subst k
    have same : P768L27453S8O0.box = b := Option.some.inj (sourceP768L27453S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27453S8O0 p w inside
  · subst k
    have same : P768L27453S9O0.box = b := Option.some.inj (sourceP768L27453S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27453S9O0 p w inside
  · subst k
    have same : P768L27454S3O0.box = b := Option.some.inj (sourceP768L27454S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27454S3O0 p w inside
  · subst k
    have same : P768L27454S6O0.box = b := Option.some.inj (sourceP768L27454S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27454S6O0 p w inside
  · subst k
    have same : P768L27454S9O0.box = b := Option.some.inj (sourceP768L27454S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27454S9O0 p w inside
  · subst k
    have same : P768L27454S11O0.box = b := Option.some.inj (sourceP768L27454S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27454S11O0 p w inside
  · subst k
    have same : P768L27454S13O0.box = b := Option.some.inj (sourceP768L27454S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27454S13O0 p w inside
  · subst k
    have same : P768L27457S16O0.box = b := Option.some.inj (sourceP768L27457S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27457S16O0 p w inside
  · subst k
    have same : P768L27457S18O0.box = b := Option.some.inj (sourceP768L27457S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0095.rowP768L27457S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0095
