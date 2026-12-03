import Cloud.Route.Crop.AppliedLinksPart0768Block0112
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0112
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27514,1,0),P768L27514S1O0.box),((768,27514,2,0),P768L27514S2O0.box),((768,27514,3,0),P768L27514S3O0.box),((768,27514,4,0),P768L27514S4O0.box),((768,27514,5,0),P768L27514S5O0.box),((768,27516,1,0),P768L27516S1O0.box),((768,27522,0,0),P768L27522S0O0.box),((768,27522,1,0),P768L27522S1O0.box),((768,27522,2,0),P768L27522S2O0.box),((768,27523,1,0),P768L27523S1O0.box),((768,27532,0,0),P768L27532S0O0.box),((768,27532,14,0),P768L27532S14O0.box),((768,27533,0,0),P768L27533S0O0.box),((768,27533,1,0),P768L27533S1O0.box),((768,27533,2,0),P768L27533S2O0.box),((768,27533,3,0),P768L27533S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27514S1O0 : source (768,27514,1,0) = some P768L27514S1O0.box := by decide +kernel
theorem sourceP768L27514S2O0 : source (768,27514,2,0) = some P768L27514S2O0.box := by decide +kernel
theorem sourceP768L27514S3O0 : source (768,27514,3,0) = some P768L27514S3O0.box := by decide +kernel
theorem sourceP768L27514S4O0 : source (768,27514,4,0) = some P768L27514S4O0.box := by decide +kernel
theorem sourceP768L27514S5O0 : source (768,27514,5,0) = some P768L27514S5O0.box := by decide +kernel
theorem sourceP768L27516S1O0 : source (768,27516,1,0) = some P768L27516S1O0.box := by decide +kernel
theorem sourceP768L27522S0O0 : source (768,27522,0,0) = some P768L27522S0O0.box := by decide +kernel
theorem sourceP768L27522S1O0 : source (768,27522,1,0) = some P768L27522S1O0.box := by decide +kernel
theorem sourceP768L27522S2O0 : source (768,27522,2,0) = some P768L27522S2O0.box := by decide +kernel
theorem sourceP768L27523S1O0 : source (768,27523,1,0) = some P768L27523S1O0.box := by decide +kernel
theorem sourceP768L27532S0O0 : source (768,27532,0,0) = some P768L27532S0O0.box := by decide +kernel
theorem sourceP768L27532S14O0 : source (768,27532,14,0) = some P768L27532S14O0.box := by decide +kernel
theorem sourceP768L27533S0O0 : source (768,27533,0,0) = some P768L27533S0O0.box := by decide +kernel
theorem sourceP768L27533S1O0 : source (768,27533,1,0) = some P768L27533S1O0.box := by decide +kernel
theorem sourceP768L27533S2O0 : source (768,27533,2,0) = some P768L27533S2O0.box := by decide +kernel
theorem sourceP768L27533S3O0 : source (768,27533,3,0) = some P768L27533S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27514,1,0) ∨ k = (768,27514,2,0) ∨ k = (768,27514,3,0) ∨ k = (768,27514,4,0) ∨ k = (768,27514,5,0) ∨ k = (768,27516,1,0) ∨ k = (768,27522,0,0) ∨ k = (768,27522,1,0) ∨ k = (768,27522,2,0) ∨ k = (768,27523,1,0) ∨ k = (768,27532,0,0) ∨ k = (768,27532,14,0) ∨ k = (768,27533,0,0) ∨ k = (768,27533,1,0) ∨ k = (768,27533,2,0) ∨ k = (768,27533,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27514S1O0.box = b := Option.some.inj (sourceP768L27514S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27514S1O0 p w inside
  · subst k
    have same : P768L27514S2O0.box = b := Option.some.inj (sourceP768L27514S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27514S2O0 p w inside
  · subst k
    have same : P768L27514S3O0.box = b := Option.some.inj (sourceP768L27514S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27514S3O0 p w inside
  · subst k
    have same : P768L27514S4O0.box = b := Option.some.inj (sourceP768L27514S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27514S4O0 p w inside
  · subst k
    have same : P768L27514S5O0.box = b := Option.some.inj (sourceP768L27514S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27514S5O0 p w inside
  · subst k
    have same : P768L27516S1O0.box = b := Option.some.inj (sourceP768L27516S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27516S1O0 p w inside
  · subst k
    have same : P768L27522S0O0.box = b := Option.some.inj (sourceP768L27522S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27522S0O0 p w inside
  · subst k
    have same : P768L27522S1O0.box = b := Option.some.inj (sourceP768L27522S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27522S1O0 p w inside
  · subst k
    have same : P768L27522S2O0.box = b := Option.some.inj (sourceP768L27522S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27522S2O0 p w inside
  · subst k
    have same : P768L27523S1O0.box = b := Option.some.inj (sourceP768L27523S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27523S1O0 p w inside
  · subst k
    have same : P768L27532S0O0.box = b := Option.some.inj (sourceP768L27532S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27532S0O0 p w inside
  · subst k
    have same : P768L27532S14O0.box = b := Option.some.inj (sourceP768L27532S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27532S14O0 p w inside
  · subst k
    have same : P768L27533S0O0.box = b := Option.some.inj (sourceP768L27533S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27533S0O0 p w inside
  · subst k
    have same : P768L27533S1O0.box = b := Option.some.inj (sourceP768L27533S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27533S1O0 p w inside
  · subst k
    have same : P768L27533S2O0.box = b := Option.some.inj (sourceP768L27533S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27533S2O0 p w inside
  · subst k
    have same : P768L27533S3O0.box = b := Option.some.inj (sourceP768L27533S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0112.rowP768L27533S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0112
