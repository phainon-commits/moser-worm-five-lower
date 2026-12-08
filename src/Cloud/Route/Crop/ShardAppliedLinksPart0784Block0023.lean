import Cloud.Route.Crop.AppliedLinksPart0784Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,13338,2,0),P784L13338S2O0.box),((784,13338,4,0),P784L13338S4O0.box),((784,13338,5,0),P784L13338S5O0.box),((784,13536,0,0),P784L13536S0O0.box),((784,13536,2,0),P784L13536S2O0.box),((784,13536,3,0),P784L13536S3O0.box),((784,13536,4,0),P784L13536S4O0.box),((784,13536,5,0),P784L13536S5O0.box),((784,13536,6,0),P784L13536S6O0.box),((784,13644,2,0),P784L13644S2O0.box),((784,13644,3,0),P784L13644S3O0.box),((784,13974,0,0),P784L13974S0O0.box),((784,13974,1,0),P784L13974S1O0.box),((784,13974,2,0),P784L13974S2O0.box),((784,13974,3,0),P784L13974S3O0.box),((784,13974,6,0),P784L13974S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L13338S2O0 : source (784,13338,2,0) = some P784L13338S2O0.box := by decide +kernel
theorem sourceP784L13338S4O0 : source (784,13338,4,0) = some P784L13338S4O0.box := by decide +kernel
theorem sourceP784L13338S5O0 : source (784,13338,5,0) = some P784L13338S5O0.box := by decide +kernel
theorem sourceP784L13536S0O0 : source (784,13536,0,0) = some P784L13536S0O0.box := by decide +kernel
theorem sourceP784L13536S2O0 : source (784,13536,2,0) = some P784L13536S2O0.box := by decide +kernel
theorem sourceP784L13536S3O0 : source (784,13536,3,0) = some P784L13536S3O0.box := by decide +kernel
theorem sourceP784L13536S4O0 : source (784,13536,4,0) = some P784L13536S4O0.box := by decide +kernel
theorem sourceP784L13536S5O0 : source (784,13536,5,0) = some P784L13536S5O0.box := by decide +kernel
theorem sourceP784L13536S6O0 : source (784,13536,6,0) = some P784L13536S6O0.box := by decide +kernel
theorem sourceP784L13644S2O0 : source (784,13644,2,0) = some P784L13644S2O0.box := by decide +kernel
theorem sourceP784L13644S3O0 : source (784,13644,3,0) = some P784L13644S3O0.box := by decide +kernel
theorem sourceP784L13974S0O0 : source (784,13974,0,0) = some P784L13974S0O0.box := by decide +kernel
theorem sourceP784L13974S1O0 : source (784,13974,1,0) = some P784L13974S1O0.box := by decide +kernel
theorem sourceP784L13974S2O0 : source (784,13974,2,0) = some P784L13974S2O0.box := by decide +kernel
theorem sourceP784L13974S3O0 : source (784,13974,3,0) = some P784L13974S3O0.box := by decide +kernel
theorem sourceP784L13974S6O0 : source (784,13974,6,0) = some P784L13974S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,13338,2,0) ∨ k = (784,13338,4,0) ∨ k = (784,13338,5,0) ∨ k = (784,13536,0,0) ∨ k = (784,13536,2,0) ∨ k = (784,13536,3,0) ∨ k = (784,13536,4,0) ∨ k = (784,13536,5,0) ∨ k = (784,13536,6,0) ∨ k = (784,13644,2,0) ∨ k = (784,13644,3,0) ∨ k = (784,13974,0,0) ∨ k = (784,13974,1,0) ∨ k = (784,13974,2,0) ∨ k = (784,13974,3,0) ∨ k = (784,13974,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L13338S2O0.box = b := Option.some.inj (sourceP784L13338S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13338S2O0 p w inside
  · subst k
    have same : P784L13338S4O0.box = b := Option.some.inj (sourceP784L13338S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13338S4O0 p w inside
  · subst k
    have same : P784L13338S5O0.box = b := Option.some.inj (sourceP784L13338S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13338S5O0 p w inside
  · subst k
    have same : P784L13536S0O0.box = b := Option.some.inj (sourceP784L13536S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S0O0 p w inside
  · subst k
    have same : P784L13536S2O0.box = b := Option.some.inj (sourceP784L13536S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S2O0 p w inside
  · subst k
    have same : P784L13536S3O0.box = b := Option.some.inj (sourceP784L13536S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S3O0 p w inside
  · subst k
    have same : P784L13536S4O0.box = b := Option.some.inj (sourceP784L13536S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S4O0 p w inside
  · subst k
    have same : P784L13536S5O0.box = b := Option.some.inj (sourceP784L13536S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S5O0 p w inside
  · subst k
    have same : P784L13536S6O0.box = b := Option.some.inj (sourceP784L13536S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13536S6O0 p w inside
  · subst k
    have same : P784L13644S2O0.box = b := Option.some.inj (sourceP784L13644S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13644S2O0 p w inside
  · subst k
    have same : P784L13644S3O0.box = b := Option.some.inj (sourceP784L13644S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13644S3O0 p w inside
  · subst k
    have same : P784L13974S0O0.box = b := Option.some.inj (sourceP784L13974S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13974S0O0 p w inside
  · subst k
    have same : P784L13974S1O0.box = b := Option.some.inj (sourceP784L13974S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13974S1O0 p w inside
  · subst k
    have same : P784L13974S2O0.box = b := Option.some.inj (sourceP784L13974S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13974S2O0 p w inside
  · subst k
    have same : P784L13974S3O0.box = b := Option.some.inj (sourceP784L13974S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13974S3O0 p w inside
  · subst k
    have same : P784L13974S6O0.box = b := Option.some.inj (sourceP784L13974S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0023.rowP784L13974S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0023
