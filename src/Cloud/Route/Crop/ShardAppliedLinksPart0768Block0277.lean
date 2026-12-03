import Cloud.Route.Crop.AppliedLinksPart0768Block0277
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0277
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35079,6,0),P768L35079S6O0.box),((768,35079,8,0),P768L35079S8O0.box),((768,35079,10,0),P768L35079S10O0.box),((768,35091,5,0),P768L35091S5O0.box),((768,35096,5,0),P768L35096S5O0.box),((768,35096,6,0),P768L35096S6O0.box),((768,35096,7,0),P768L35096S7O0.box),((768,35132,3,0),P768L35132S3O0.box),((768,35147,6,0),P768L35147S6O0.box),((768,35147,11,0),P768L35147S11O0.box),((768,35147,12,0),P768L35147S12O0.box),((768,35215,2,0),P768L35215S2O0.box),((768,35215,3,0),P768L35215S3O0.box),((768,35215,6,0),P768L35215S6O0.box),((768,35227,2,0),P768L35227S2O0.box),((768,35227,4,0),P768L35227S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35079S6O0 : source (768,35079,6,0) = some P768L35079S6O0.box := by decide +kernel
theorem sourceP768L35079S8O0 : source (768,35079,8,0) = some P768L35079S8O0.box := by decide +kernel
theorem sourceP768L35079S10O0 : source (768,35079,10,0) = some P768L35079S10O0.box := by decide +kernel
theorem sourceP768L35091S5O0 : source (768,35091,5,0) = some P768L35091S5O0.box := by decide +kernel
theorem sourceP768L35096S5O0 : source (768,35096,5,0) = some P768L35096S5O0.box := by decide +kernel
theorem sourceP768L35096S6O0 : source (768,35096,6,0) = some P768L35096S6O0.box := by decide +kernel
theorem sourceP768L35096S7O0 : source (768,35096,7,0) = some P768L35096S7O0.box := by decide +kernel
theorem sourceP768L35132S3O0 : source (768,35132,3,0) = some P768L35132S3O0.box := by decide +kernel
theorem sourceP768L35147S6O0 : source (768,35147,6,0) = some P768L35147S6O0.box := by decide +kernel
theorem sourceP768L35147S11O0 : source (768,35147,11,0) = some P768L35147S11O0.box := by decide +kernel
theorem sourceP768L35147S12O0 : source (768,35147,12,0) = some P768L35147S12O0.box := by decide +kernel
theorem sourceP768L35215S2O0 : source (768,35215,2,0) = some P768L35215S2O0.box := by decide +kernel
theorem sourceP768L35215S3O0 : source (768,35215,3,0) = some P768L35215S3O0.box := by decide +kernel
theorem sourceP768L35215S6O0 : source (768,35215,6,0) = some P768L35215S6O0.box := by decide +kernel
theorem sourceP768L35227S2O0 : source (768,35227,2,0) = some P768L35227S2O0.box := by decide +kernel
theorem sourceP768L35227S4O0 : source (768,35227,4,0) = some P768L35227S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35079,6,0) ∨ k = (768,35079,8,0) ∨ k = (768,35079,10,0) ∨ k = (768,35091,5,0) ∨ k = (768,35096,5,0) ∨ k = (768,35096,6,0) ∨ k = (768,35096,7,0) ∨ k = (768,35132,3,0) ∨ k = (768,35147,6,0) ∨ k = (768,35147,11,0) ∨ k = (768,35147,12,0) ∨ k = (768,35215,2,0) ∨ k = (768,35215,3,0) ∨ k = (768,35215,6,0) ∨ k = (768,35227,2,0) ∨ k = (768,35227,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35079S6O0.box = b := Option.some.inj (sourceP768L35079S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35079S6O0 p w inside
  · subst k
    have same : P768L35079S8O0.box = b := Option.some.inj (sourceP768L35079S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35079S8O0 p w inside
  · subst k
    have same : P768L35079S10O0.box = b := Option.some.inj (sourceP768L35079S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35079S10O0 p w inside
  · subst k
    have same : P768L35091S5O0.box = b := Option.some.inj (sourceP768L35091S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35091S5O0 p w inside
  · subst k
    have same : P768L35096S5O0.box = b := Option.some.inj (sourceP768L35096S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35096S5O0 p w inside
  · subst k
    have same : P768L35096S6O0.box = b := Option.some.inj (sourceP768L35096S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35096S6O0 p w inside
  · subst k
    have same : P768L35096S7O0.box = b := Option.some.inj (sourceP768L35096S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35096S7O0 p w inside
  · subst k
    have same : P768L35132S3O0.box = b := Option.some.inj (sourceP768L35132S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35132S3O0 p w inside
  · subst k
    have same : P768L35147S6O0.box = b := Option.some.inj (sourceP768L35147S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35147S6O0 p w inside
  · subst k
    have same : P768L35147S11O0.box = b := Option.some.inj (sourceP768L35147S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35147S11O0 p w inside
  · subst k
    have same : P768L35147S12O0.box = b := Option.some.inj (sourceP768L35147S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35147S12O0 p w inside
  · subst k
    have same : P768L35215S2O0.box = b := Option.some.inj (sourceP768L35215S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35215S2O0 p w inside
  · subst k
    have same : P768L35215S3O0.box = b := Option.some.inj (sourceP768L35215S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35215S3O0 p w inside
  · subst k
    have same : P768L35215S6O0.box = b := Option.some.inj (sourceP768L35215S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35215S6O0 p w inside
  · subst k
    have same : P768L35227S2O0.box = b := Option.some.inj (sourceP768L35227S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35227S2O0 p w inside
  · subst k
    have same : P768L35227S4O0.box = b := Option.some.inj (sourceP768L35227S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0277.rowP768L35227S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0277
