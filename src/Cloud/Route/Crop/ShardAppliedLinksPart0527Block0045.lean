import Cloud.Route.Crop.AppliedLinksPart0527Block0045
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,3422,23,0),P527L3422S23O0.box),((527,3422,26,0),P527L3422S26O0.box),((527,3422,27,0),P527L3422S27O0.box),((527,3422,29,0),P527L3422S29O0.box),((527,3422,30,0),P527L3422S30O0.box),((527,3422,35,0),P527L3422S35O0.box),((527,3422,36,0),P527L3422S36O0.box),((527,3422,38,0),P527L3422S38O0.box),((527,3422,40,0),P527L3422S40O0.box),((527,3422,41,0),P527L3422S41O0.box),((527,3422,42,0),P527L3422S42O0.box),((527,3901,1,0),P527L3901S1O0.box),((527,3901,3,0),P527L3901S3O0.box),((527,3901,5,0),P527L3901S5O0.box),((527,3901,7,0),P527L3901S7O0.box),((527,3901,9,0),P527L3901S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L3422S23O0 : source (527,3422,23,0) = some P527L3422S23O0.box := by decide +kernel
theorem sourceP527L3422S26O0 : source (527,3422,26,0) = some P527L3422S26O0.box := by decide +kernel
theorem sourceP527L3422S27O0 : source (527,3422,27,0) = some P527L3422S27O0.box := by decide +kernel
theorem sourceP527L3422S29O0 : source (527,3422,29,0) = some P527L3422S29O0.box := by decide +kernel
theorem sourceP527L3422S30O0 : source (527,3422,30,0) = some P527L3422S30O0.box := by decide +kernel
theorem sourceP527L3422S35O0 : source (527,3422,35,0) = some P527L3422S35O0.box := by decide +kernel
theorem sourceP527L3422S36O0 : source (527,3422,36,0) = some P527L3422S36O0.box := by decide +kernel
theorem sourceP527L3422S38O0 : source (527,3422,38,0) = some P527L3422S38O0.box := by decide +kernel
theorem sourceP527L3422S40O0 : source (527,3422,40,0) = some P527L3422S40O0.box := by decide +kernel
theorem sourceP527L3422S41O0 : source (527,3422,41,0) = some P527L3422S41O0.box := by decide +kernel
theorem sourceP527L3422S42O0 : source (527,3422,42,0) = some P527L3422S42O0.box := by decide +kernel
theorem sourceP527L3901S1O0 : source (527,3901,1,0) = some P527L3901S1O0.box := by decide +kernel
theorem sourceP527L3901S3O0 : source (527,3901,3,0) = some P527L3901S3O0.box := by decide +kernel
theorem sourceP527L3901S5O0 : source (527,3901,5,0) = some P527L3901S5O0.box := by decide +kernel
theorem sourceP527L3901S7O0 : source (527,3901,7,0) = some P527L3901S7O0.box := by decide +kernel
theorem sourceP527L3901S9O0 : source (527,3901,9,0) = some P527L3901S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,3422,23,0) ∨ k = (527,3422,26,0) ∨ k = (527,3422,27,0) ∨ k = (527,3422,29,0) ∨ k = (527,3422,30,0) ∨ k = (527,3422,35,0) ∨ k = (527,3422,36,0) ∨ k = (527,3422,38,0) ∨ k = (527,3422,40,0) ∨ k = (527,3422,41,0) ∨ k = (527,3422,42,0) ∨ k = (527,3901,1,0) ∨ k = (527,3901,3,0) ∨ k = (527,3901,5,0) ∨ k = (527,3901,7,0) ∨ k = (527,3901,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L3422S23O0.box = b := Option.some.inj (sourceP527L3422S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S23O0 p w inside
  · subst k
    have same : P527L3422S26O0.box = b := Option.some.inj (sourceP527L3422S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S26O0 p w inside
  · subst k
    have same : P527L3422S27O0.box = b := Option.some.inj (sourceP527L3422S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S27O0 p w inside
  · subst k
    have same : P527L3422S29O0.box = b := Option.some.inj (sourceP527L3422S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S29O0 p w inside
  · subst k
    have same : P527L3422S30O0.box = b := Option.some.inj (sourceP527L3422S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S30O0 p w inside
  · subst k
    have same : P527L3422S35O0.box = b := Option.some.inj (sourceP527L3422S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S35O0 p w inside
  · subst k
    have same : P527L3422S36O0.box = b := Option.some.inj (sourceP527L3422S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S36O0 p w inside
  · subst k
    have same : P527L3422S38O0.box = b := Option.some.inj (sourceP527L3422S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S38O0 p w inside
  · subst k
    have same : P527L3422S40O0.box = b := Option.some.inj (sourceP527L3422S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S40O0 p w inside
  · subst k
    have same : P527L3422S41O0.box = b := Option.some.inj (sourceP527L3422S41O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S41O0 p w inside
  · subst k
    have same : P527L3422S42O0.box = b := Option.some.inj (sourceP527L3422S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3422S42O0 p w inside
  · subst k
    have same : P527L3901S1O0.box = b := Option.some.inj (sourceP527L3901S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3901S1O0 p w inside
  · subst k
    have same : P527L3901S3O0.box = b := Option.some.inj (sourceP527L3901S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3901S3O0 p w inside
  · subst k
    have same : P527L3901S5O0.box = b := Option.some.inj (sourceP527L3901S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3901S5O0 p w inside
  · subst k
    have same : P527L3901S7O0.box = b := Option.some.inj (sourceP527L3901S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3901S7O0 p w inside
  · subst k
    have same : P527L3901S9O0.box = b := Option.some.inj (sourceP527L3901S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0045.rowP527L3901S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0045
