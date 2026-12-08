import Cloud.Route.Crop.AppliedLinksPart0768Block0262
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0262
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34803,25,0),P768L34803S25O0.box),((768,34803,27,0),P768L34803S27O0.box),((768,34805,2,0),P768L34805S2O0.box),((768,34805,3,0),P768L34805S3O0.box),((768,34805,9,0),P768L34805S9O0.box),((768,34805,10,0),P768L34805S10O0.box),((768,34805,15,0),P768L34805S15O0.box),((768,34805,16,0),P768L34805S16O0.box),((768,34805,21,0),P768L34805S21O0.box),((768,34805,22,0),P768L34805S22O0.box),((768,34810,1,0),P768L34810S1O0.box),((768,34810,3,0),P768L34810S3O0.box),((768,34810,4,0),P768L34810S4O0.box),((768,34814,3,0),P768L34814S3O0.box),((768,34815,3,0),P768L34815S3O0.box),((768,34815,9,0),P768L34815S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34803S25O0 : source (768,34803,25,0) = some P768L34803S25O0.box := by decide +kernel
theorem sourceP768L34803S27O0 : source (768,34803,27,0) = some P768L34803S27O0.box := by decide +kernel
theorem sourceP768L34805S2O0 : source (768,34805,2,0) = some P768L34805S2O0.box := by decide +kernel
theorem sourceP768L34805S3O0 : source (768,34805,3,0) = some P768L34805S3O0.box := by decide +kernel
theorem sourceP768L34805S9O0 : source (768,34805,9,0) = some P768L34805S9O0.box := by decide +kernel
theorem sourceP768L34805S10O0 : source (768,34805,10,0) = some P768L34805S10O0.box := by decide +kernel
theorem sourceP768L34805S15O0 : source (768,34805,15,0) = some P768L34805S15O0.box := by decide +kernel
theorem sourceP768L34805S16O0 : source (768,34805,16,0) = some P768L34805S16O0.box := by decide +kernel
theorem sourceP768L34805S21O0 : source (768,34805,21,0) = some P768L34805S21O0.box := by decide +kernel
theorem sourceP768L34805S22O0 : source (768,34805,22,0) = some P768L34805S22O0.box := by decide +kernel
theorem sourceP768L34810S1O0 : source (768,34810,1,0) = some P768L34810S1O0.box := by decide +kernel
theorem sourceP768L34810S3O0 : source (768,34810,3,0) = some P768L34810S3O0.box := by decide +kernel
theorem sourceP768L34810S4O0 : source (768,34810,4,0) = some P768L34810S4O0.box := by decide +kernel
theorem sourceP768L34814S3O0 : source (768,34814,3,0) = some P768L34814S3O0.box := by decide +kernel
theorem sourceP768L34815S3O0 : source (768,34815,3,0) = some P768L34815S3O0.box := by decide +kernel
theorem sourceP768L34815S9O0 : source (768,34815,9,0) = some P768L34815S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34803,25,0) ∨ k = (768,34803,27,0) ∨ k = (768,34805,2,0) ∨ k = (768,34805,3,0) ∨ k = (768,34805,9,0) ∨ k = (768,34805,10,0) ∨ k = (768,34805,15,0) ∨ k = (768,34805,16,0) ∨ k = (768,34805,21,0) ∨ k = (768,34805,22,0) ∨ k = (768,34810,1,0) ∨ k = (768,34810,3,0) ∨ k = (768,34810,4,0) ∨ k = (768,34814,3,0) ∨ k = (768,34815,3,0) ∨ k = (768,34815,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34803S25O0.box = b := Option.some.inj (sourceP768L34803S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34803S25O0 p w inside
  · subst k
    have same : P768L34803S27O0.box = b := Option.some.inj (sourceP768L34803S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34803S27O0 p w inside
  · subst k
    have same : P768L34805S2O0.box = b := Option.some.inj (sourceP768L34805S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S2O0 p w inside
  · subst k
    have same : P768L34805S3O0.box = b := Option.some.inj (sourceP768L34805S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S3O0 p w inside
  · subst k
    have same : P768L34805S9O0.box = b := Option.some.inj (sourceP768L34805S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S9O0 p w inside
  · subst k
    have same : P768L34805S10O0.box = b := Option.some.inj (sourceP768L34805S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S10O0 p w inside
  · subst k
    have same : P768L34805S15O0.box = b := Option.some.inj (sourceP768L34805S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S15O0 p w inside
  · subst k
    have same : P768L34805S16O0.box = b := Option.some.inj (sourceP768L34805S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S16O0 p w inside
  · subst k
    have same : P768L34805S21O0.box = b := Option.some.inj (sourceP768L34805S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S21O0 p w inside
  · subst k
    have same : P768L34805S22O0.box = b := Option.some.inj (sourceP768L34805S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34805S22O0 p w inside
  · subst k
    have same : P768L34810S1O0.box = b := Option.some.inj (sourceP768L34810S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34810S1O0 p w inside
  · subst k
    have same : P768L34810S3O0.box = b := Option.some.inj (sourceP768L34810S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34810S3O0 p w inside
  · subst k
    have same : P768L34810S4O0.box = b := Option.some.inj (sourceP768L34810S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34810S4O0 p w inside
  · subst k
    have same : P768L34814S3O0.box = b := Option.some.inj (sourceP768L34814S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34814S3O0 p w inside
  · subst k
    have same : P768L34815S3O0.box = b := Option.some.inj (sourceP768L34815S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34815S3O0 p w inside
  · subst k
    have same : P768L34815S9O0.box = b := Option.some.inj (sourceP768L34815S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0262.rowP768L34815S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0262
