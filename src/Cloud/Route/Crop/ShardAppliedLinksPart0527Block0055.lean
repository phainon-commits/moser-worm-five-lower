import Cloud.Route.Crop.AppliedLinksPart0527Block0055
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4736,18,0),P527L4736S18O0.box),((527,4736,20,0),P527L4736S20O0.box),((527,4736,21,0),P527L4736S21O0.box),((527,4736,23,0),P527L4736S23O0.box),((527,4736,24,0),P527L4736S24O0.box),((527,4736,25,0),P527L4736S25O0.box),((527,4736,26,0),P527L4736S26O0.box),((527,4736,29,0),P527L4736S29O0.box),((527,4736,33,0),P527L4736S33O0.box),((527,4913,0,0),P527L4913S0O0.box),((527,4913,2,0),P527L4913S2O0.box),((527,4913,3,0),P527L4913S3O0.box),((527,4954,0,0),P527L4954S0O0.box),((527,4954,2,0),P527L4954S2O0.box),((527,4954,4,0),P527L4954S4O0.box),((527,4954,5,0),P527L4954S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4736S18O0 : source (527,4736,18,0) = some P527L4736S18O0.box := by decide +kernel
theorem sourceP527L4736S20O0 : source (527,4736,20,0) = some P527L4736S20O0.box := by decide +kernel
theorem sourceP527L4736S21O0 : source (527,4736,21,0) = some P527L4736S21O0.box := by decide +kernel
theorem sourceP527L4736S23O0 : source (527,4736,23,0) = some P527L4736S23O0.box := by decide +kernel
theorem sourceP527L4736S24O0 : source (527,4736,24,0) = some P527L4736S24O0.box := by decide +kernel
theorem sourceP527L4736S25O0 : source (527,4736,25,0) = some P527L4736S25O0.box := by decide +kernel
theorem sourceP527L4736S26O0 : source (527,4736,26,0) = some P527L4736S26O0.box := by decide +kernel
theorem sourceP527L4736S29O0 : source (527,4736,29,0) = some P527L4736S29O0.box := by decide +kernel
theorem sourceP527L4736S33O0 : source (527,4736,33,0) = some P527L4736S33O0.box := by decide +kernel
theorem sourceP527L4913S0O0 : source (527,4913,0,0) = some P527L4913S0O0.box := by decide +kernel
theorem sourceP527L4913S2O0 : source (527,4913,2,0) = some P527L4913S2O0.box := by decide +kernel
theorem sourceP527L4913S3O0 : source (527,4913,3,0) = some P527L4913S3O0.box := by decide +kernel
theorem sourceP527L4954S0O0 : source (527,4954,0,0) = some P527L4954S0O0.box := by decide +kernel
theorem sourceP527L4954S2O0 : source (527,4954,2,0) = some P527L4954S2O0.box := by decide +kernel
theorem sourceP527L4954S4O0 : source (527,4954,4,0) = some P527L4954S4O0.box := by decide +kernel
theorem sourceP527L4954S5O0 : source (527,4954,5,0) = some P527L4954S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4736,18,0) ∨ k = (527,4736,20,0) ∨ k = (527,4736,21,0) ∨ k = (527,4736,23,0) ∨ k = (527,4736,24,0) ∨ k = (527,4736,25,0) ∨ k = (527,4736,26,0) ∨ k = (527,4736,29,0) ∨ k = (527,4736,33,0) ∨ k = (527,4913,0,0) ∨ k = (527,4913,2,0) ∨ k = (527,4913,3,0) ∨ k = (527,4954,0,0) ∨ k = (527,4954,2,0) ∨ k = (527,4954,4,0) ∨ k = (527,4954,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4736S18O0.box = b := Option.some.inj (sourceP527L4736S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S18O0 p w inside
  · subst k
    have same : P527L4736S20O0.box = b := Option.some.inj (sourceP527L4736S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S20O0 p w inside
  · subst k
    have same : P527L4736S21O0.box = b := Option.some.inj (sourceP527L4736S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S21O0 p w inside
  · subst k
    have same : P527L4736S23O0.box = b := Option.some.inj (sourceP527L4736S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S23O0 p w inside
  · subst k
    have same : P527L4736S24O0.box = b := Option.some.inj (sourceP527L4736S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S24O0 p w inside
  · subst k
    have same : P527L4736S25O0.box = b := Option.some.inj (sourceP527L4736S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S25O0 p w inside
  · subst k
    have same : P527L4736S26O0.box = b := Option.some.inj (sourceP527L4736S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S26O0 p w inside
  · subst k
    have same : P527L4736S29O0.box = b := Option.some.inj (sourceP527L4736S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S29O0 p w inside
  · subst k
    have same : P527L4736S33O0.box = b := Option.some.inj (sourceP527L4736S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4736S33O0 p w inside
  · subst k
    have same : P527L4913S0O0.box = b := Option.some.inj (sourceP527L4913S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4913S0O0 p w inside
  · subst k
    have same : P527L4913S2O0.box = b := Option.some.inj (sourceP527L4913S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4913S2O0 p w inside
  · subst k
    have same : P527L4913S3O0.box = b := Option.some.inj (sourceP527L4913S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4913S3O0 p w inside
  · subst k
    have same : P527L4954S0O0.box = b := Option.some.inj (sourceP527L4954S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4954S0O0 p w inside
  · subst k
    have same : P527L4954S2O0.box = b := Option.some.inj (sourceP527L4954S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4954S2O0 p w inside
  · subst k
    have same : P527L4954S4O0.box = b := Option.some.inj (sourceP527L4954S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4954S4O0 p w inside
  · subst k
    have same : P527L4954S5O0.box = b := Option.some.inj (sourceP527L4954S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0055.rowP527L4954S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0055
