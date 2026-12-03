import Cloud.Route.Crop.AppliedLinksPart0768Block0138
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0138
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27593,21,0),P768L27593S21O0.box),((768,27593,22,0),P768L27593S22O0.box),((768,27593,23,0),P768L27593S23O0.box),((768,27595,1,0),P768L27595S1O0.box),((768,27595,3,0),P768L27595S3O0.box),((768,27597,2,0),P768L27597S2O0.box),((768,27597,3,0),P768L27597S3O0.box),((768,27601,5,0),P768L27601S5O0.box),((768,27603,2,0),P768L27603S2O0.box),((768,27604,3,0),P768L27604S3O0.box),((768,27605,0,0),P768L27605S0O0.box),((768,27605,1,0),P768L27605S1O0.box),((768,27605,2,0),P768L27605S2O0.box),((768,27605,3,0),P768L27605S3O0.box),((768,27605,4,0),P768L27605S4O0.box),((768,27605,5,0),P768L27605S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27593S21O0 : source (768,27593,21,0) = some P768L27593S21O0.box := by decide +kernel
theorem sourceP768L27593S22O0 : source (768,27593,22,0) = some P768L27593S22O0.box := by decide +kernel
theorem sourceP768L27593S23O0 : source (768,27593,23,0) = some P768L27593S23O0.box := by decide +kernel
theorem sourceP768L27595S1O0 : source (768,27595,1,0) = some P768L27595S1O0.box := by decide +kernel
theorem sourceP768L27595S3O0 : source (768,27595,3,0) = some P768L27595S3O0.box := by decide +kernel
theorem sourceP768L27597S2O0 : source (768,27597,2,0) = some P768L27597S2O0.box := by decide +kernel
theorem sourceP768L27597S3O0 : source (768,27597,3,0) = some P768L27597S3O0.box := by decide +kernel
theorem sourceP768L27601S5O0 : source (768,27601,5,0) = some P768L27601S5O0.box := by decide +kernel
theorem sourceP768L27603S2O0 : source (768,27603,2,0) = some P768L27603S2O0.box := by decide +kernel
theorem sourceP768L27604S3O0 : source (768,27604,3,0) = some P768L27604S3O0.box := by decide +kernel
theorem sourceP768L27605S0O0 : source (768,27605,0,0) = some P768L27605S0O0.box := by decide +kernel
theorem sourceP768L27605S1O0 : source (768,27605,1,0) = some P768L27605S1O0.box := by decide +kernel
theorem sourceP768L27605S2O0 : source (768,27605,2,0) = some P768L27605S2O0.box := by decide +kernel
theorem sourceP768L27605S3O0 : source (768,27605,3,0) = some P768L27605S3O0.box := by decide +kernel
theorem sourceP768L27605S4O0 : source (768,27605,4,0) = some P768L27605S4O0.box := by decide +kernel
theorem sourceP768L27605S5O0 : source (768,27605,5,0) = some P768L27605S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27593,21,0) ∨ k = (768,27593,22,0) ∨ k = (768,27593,23,0) ∨ k = (768,27595,1,0) ∨ k = (768,27595,3,0) ∨ k = (768,27597,2,0) ∨ k = (768,27597,3,0) ∨ k = (768,27601,5,0) ∨ k = (768,27603,2,0) ∨ k = (768,27604,3,0) ∨ k = (768,27605,0,0) ∨ k = (768,27605,1,0) ∨ k = (768,27605,2,0) ∨ k = (768,27605,3,0) ∨ k = (768,27605,4,0) ∨ k = (768,27605,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27593S21O0.box = b := Option.some.inj (sourceP768L27593S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27593S21O0 p w inside
  · subst k
    have same : P768L27593S22O0.box = b := Option.some.inj (sourceP768L27593S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27593S22O0 p w inside
  · subst k
    have same : P768L27593S23O0.box = b := Option.some.inj (sourceP768L27593S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27593S23O0 p w inside
  · subst k
    have same : P768L27595S1O0.box = b := Option.some.inj (sourceP768L27595S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27595S1O0 p w inside
  · subst k
    have same : P768L27595S3O0.box = b := Option.some.inj (sourceP768L27595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27595S3O0 p w inside
  · subst k
    have same : P768L27597S2O0.box = b := Option.some.inj (sourceP768L27597S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27597S2O0 p w inside
  · subst k
    have same : P768L27597S3O0.box = b := Option.some.inj (sourceP768L27597S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27597S3O0 p w inside
  · subst k
    have same : P768L27601S5O0.box = b := Option.some.inj (sourceP768L27601S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27601S5O0 p w inside
  · subst k
    have same : P768L27603S2O0.box = b := Option.some.inj (sourceP768L27603S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27603S2O0 p w inside
  · subst k
    have same : P768L27604S3O0.box = b := Option.some.inj (sourceP768L27604S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27604S3O0 p w inside
  · subst k
    have same : P768L27605S0O0.box = b := Option.some.inj (sourceP768L27605S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S0O0 p w inside
  · subst k
    have same : P768L27605S1O0.box = b := Option.some.inj (sourceP768L27605S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S1O0 p w inside
  · subst k
    have same : P768L27605S2O0.box = b := Option.some.inj (sourceP768L27605S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S2O0 p w inside
  · subst k
    have same : P768L27605S3O0.box = b := Option.some.inj (sourceP768L27605S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S3O0 p w inside
  · subst k
    have same : P768L27605S4O0.box = b := Option.some.inj (sourceP768L27605S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S4O0 p w inside
  · subst k
    have same : P768L27605S5O0.box = b := Option.some.inj (sourceP768L27605S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0138.rowP768L27605S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0138
