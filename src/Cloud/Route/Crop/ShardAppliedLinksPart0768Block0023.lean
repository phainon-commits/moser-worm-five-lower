import Cloud.Route.Crop.AppliedLinksPart0768Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,15048,14,0),P768L15048S14O0.box),((768,15048,15,0),P768L15048S15O0.box),((768,15048,16,0),P768L15048S16O0.box),((768,15048,17,0),P768L15048S17O0.box),((768,15048,18,0),P768L15048S18O0.box),((768,15064,0,0),P768L15064S0O0.box),((768,15064,2,0),P768L15064S2O0.box),((768,15064,3,0),P768L15064S3O0.box),((768,15075,3,0),P768L15075S3O0.box),((768,15090,3,0),P768L15090S3O0.box),((768,15090,8,0),P768L15090S8O0.box),((768,15090,9,0),P768L15090S9O0.box),((768,15098,0,0),P768L15098S0O0.box),((768,15098,1,0),P768L15098S1O0.box),((768,15098,2,0),P768L15098S2O0.box),((768,15098,5,0),P768L15098S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L15048S14O0 : source (768,15048,14,0) = some P768L15048S14O0.box := by decide +kernel
theorem sourceP768L15048S15O0 : source (768,15048,15,0) = some P768L15048S15O0.box := by decide +kernel
theorem sourceP768L15048S16O0 : source (768,15048,16,0) = some P768L15048S16O0.box := by decide +kernel
theorem sourceP768L15048S17O0 : source (768,15048,17,0) = some P768L15048S17O0.box := by decide +kernel
theorem sourceP768L15048S18O0 : source (768,15048,18,0) = some P768L15048S18O0.box := by decide +kernel
theorem sourceP768L15064S0O0 : source (768,15064,0,0) = some P768L15064S0O0.box := by decide +kernel
theorem sourceP768L15064S2O0 : source (768,15064,2,0) = some P768L15064S2O0.box := by decide +kernel
theorem sourceP768L15064S3O0 : source (768,15064,3,0) = some P768L15064S3O0.box := by decide +kernel
theorem sourceP768L15075S3O0 : source (768,15075,3,0) = some P768L15075S3O0.box := by decide +kernel
theorem sourceP768L15090S3O0 : source (768,15090,3,0) = some P768L15090S3O0.box := by decide +kernel
theorem sourceP768L15090S8O0 : source (768,15090,8,0) = some P768L15090S8O0.box := by decide +kernel
theorem sourceP768L15090S9O0 : source (768,15090,9,0) = some P768L15090S9O0.box := by decide +kernel
theorem sourceP768L15098S0O0 : source (768,15098,0,0) = some P768L15098S0O0.box := by decide +kernel
theorem sourceP768L15098S1O0 : source (768,15098,1,0) = some P768L15098S1O0.box := by decide +kernel
theorem sourceP768L15098S2O0 : source (768,15098,2,0) = some P768L15098S2O0.box := by decide +kernel
theorem sourceP768L15098S5O0 : source (768,15098,5,0) = some P768L15098S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,15048,14,0) ∨ k = (768,15048,15,0) ∨ k = (768,15048,16,0) ∨ k = (768,15048,17,0) ∨ k = (768,15048,18,0) ∨ k = (768,15064,0,0) ∨ k = (768,15064,2,0) ∨ k = (768,15064,3,0) ∨ k = (768,15075,3,0) ∨ k = (768,15090,3,0) ∨ k = (768,15090,8,0) ∨ k = (768,15090,9,0) ∨ k = (768,15098,0,0) ∨ k = (768,15098,1,0) ∨ k = (768,15098,2,0) ∨ k = (768,15098,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L15048S14O0.box = b := Option.some.inj (sourceP768L15048S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15048S14O0 p w inside
  · subst k
    have same : P768L15048S15O0.box = b := Option.some.inj (sourceP768L15048S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15048S15O0 p w inside
  · subst k
    have same : P768L15048S16O0.box = b := Option.some.inj (sourceP768L15048S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15048S16O0 p w inside
  · subst k
    have same : P768L15048S17O0.box = b := Option.some.inj (sourceP768L15048S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15048S17O0 p w inside
  · subst k
    have same : P768L15048S18O0.box = b := Option.some.inj (sourceP768L15048S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15048S18O0 p w inside
  · subst k
    have same : P768L15064S0O0.box = b := Option.some.inj (sourceP768L15064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15064S0O0 p w inside
  · subst k
    have same : P768L15064S2O0.box = b := Option.some.inj (sourceP768L15064S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15064S2O0 p w inside
  · subst k
    have same : P768L15064S3O0.box = b := Option.some.inj (sourceP768L15064S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15064S3O0 p w inside
  · subst k
    have same : P768L15075S3O0.box = b := Option.some.inj (sourceP768L15075S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15075S3O0 p w inside
  · subst k
    have same : P768L15090S3O0.box = b := Option.some.inj (sourceP768L15090S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15090S3O0 p w inside
  · subst k
    have same : P768L15090S8O0.box = b := Option.some.inj (sourceP768L15090S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15090S8O0 p w inside
  · subst k
    have same : P768L15090S9O0.box = b := Option.some.inj (sourceP768L15090S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15090S9O0 p w inside
  · subst k
    have same : P768L15098S0O0.box = b := Option.some.inj (sourceP768L15098S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15098S0O0 p w inside
  · subst k
    have same : P768L15098S1O0.box = b := Option.some.inj (sourceP768L15098S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15098S1O0 p w inside
  · subst k
    have same : P768L15098S2O0.box = b := Option.some.inj (sourceP768L15098S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15098S2O0 p w inside
  · subst k
    have same : P768L15098S5O0.box = b := Option.some.inj (sourceP768L15098S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0023.rowP768L15098S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0023
