import Cloud.Route.Crop.AppliedLinksPart0768Block0067
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0067
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26442,0,0),P768L26442S0O0.box),((768,26442,1,0),P768L26442S1O0.box),((768,26442,2,0),P768L26442S2O0.box),((768,26442,3,0),P768L26442S3O0.box),((768,26442,5,0),P768L26442S5O0.box),((768,26442,7,0),P768L26442S7O0.box),((768,26442,8,0),P768L26442S8O0.box),((768,26442,10,0),P768L26442S10O0.box),((768,26442,12,0),P768L26442S12O0.box),((768,26442,13,0),P768L26442S13O0.box),((768,26442,14,0),P768L26442S14O0.box),((768,26447,0,0),P768L26447S0O0.box),((768,26463,1,0),P768L26463S1O0.box),((768,26463,3,0),P768L26463S3O0.box),((768,26463,5,0),P768L26463S5O0.box),((768,26463,8,0),P768L26463S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26442S0O0 : source (768,26442,0,0) = some P768L26442S0O0.box := by decide +kernel
theorem sourceP768L26442S1O0 : source (768,26442,1,0) = some P768L26442S1O0.box := by decide +kernel
theorem sourceP768L26442S2O0 : source (768,26442,2,0) = some P768L26442S2O0.box := by decide +kernel
theorem sourceP768L26442S3O0 : source (768,26442,3,0) = some P768L26442S3O0.box := by decide +kernel
theorem sourceP768L26442S5O0 : source (768,26442,5,0) = some P768L26442S5O0.box := by decide +kernel
theorem sourceP768L26442S7O0 : source (768,26442,7,0) = some P768L26442S7O0.box := by decide +kernel
theorem sourceP768L26442S8O0 : source (768,26442,8,0) = some P768L26442S8O0.box := by decide +kernel
theorem sourceP768L26442S10O0 : source (768,26442,10,0) = some P768L26442S10O0.box := by decide +kernel
theorem sourceP768L26442S12O0 : source (768,26442,12,0) = some P768L26442S12O0.box := by decide +kernel
theorem sourceP768L26442S13O0 : source (768,26442,13,0) = some P768L26442S13O0.box := by decide +kernel
theorem sourceP768L26442S14O0 : source (768,26442,14,0) = some P768L26442S14O0.box := by decide +kernel
theorem sourceP768L26447S0O0 : source (768,26447,0,0) = some P768L26447S0O0.box := by decide +kernel
theorem sourceP768L26463S1O0 : source (768,26463,1,0) = some P768L26463S1O0.box := by decide +kernel
theorem sourceP768L26463S3O0 : source (768,26463,3,0) = some P768L26463S3O0.box := by decide +kernel
theorem sourceP768L26463S5O0 : source (768,26463,5,0) = some P768L26463S5O0.box := by decide +kernel
theorem sourceP768L26463S8O0 : source (768,26463,8,0) = some P768L26463S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26442,0,0) ∨ k = (768,26442,1,0) ∨ k = (768,26442,2,0) ∨ k = (768,26442,3,0) ∨ k = (768,26442,5,0) ∨ k = (768,26442,7,0) ∨ k = (768,26442,8,0) ∨ k = (768,26442,10,0) ∨ k = (768,26442,12,0) ∨ k = (768,26442,13,0) ∨ k = (768,26442,14,0) ∨ k = (768,26447,0,0) ∨ k = (768,26463,1,0) ∨ k = (768,26463,3,0) ∨ k = (768,26463,5,0) ∨ k = (768,26463,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26442S0O0.box = b := Option.some.inj (sourceP768L26442S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S0O0 p w inside
  · subst k
    have same : P768L26442S1O0.box = b := Option.some.inj (sourceP768L26442S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S1O0 p w inside
  · subst k
    have same : P768L26442S2O0.box = b := Option.some.inj (sourceP768L26442S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S2O0 p w inside
  · subst k
    have same : P768L26442S3O0.box = b := Option.some.inj (sourceP768L26442S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S3O0 p w inside
  · subst k
    have same : P768L26442S5O0.box = b := Option.some.inj (sourceP768L26442S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S5O0 p w inside
  · subst k
    have same : P768L26442S7O0.box = b := Option.some.inj (sourceP768L26442S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S7O0 p w inside
  · subst k
    have same : P768L26442S8O0.box = b := Option.some.inj (sourceP768L26442S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S8O0 p w inside
  · subst k
    have same : P768L26442S10O0.box = b := Option.some.inj (sourceP768L26442S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S10O0 p w inside
  · subst k
    have same : P768L26442S12O0.box = b := Option.some.inj (sourceP768L26442S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S12O0 p w inside
  · subst k
    have same : P768L26442S13O0.box = b := Option.some.inj (sourceP768L26442S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S13O0 p w inside
  · subst k
    have same : P768L26442S14O0.box = b := Option.some.inj (sourceP768L26442S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26442S14O0 p w inside
  · subst k
    have same : P768L26447S0O0.box = b := Option.some.inj (sourceP768L26447S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26447S0O0 p w inside
  · subst k
    have same : P768L26463S1O0.box = b := Option.some.inj (sourceP768L26463S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26463S1O0 p w inside
  · subst k
    have same : P768L26463S3O0.box = b := Option.some.inj (sourceP768L26463S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26463S3O0 p w inside
  · subst k
    have same : P768L26463S5O0.box = b := Option.some.inj (sourceP768L26463S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26463S5O0 p w inside
  · subst k
    have same : P768L26463S8O0.box = b := Option.some.inj (sourceP768L26463S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0067.rowP768L26463S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0067
