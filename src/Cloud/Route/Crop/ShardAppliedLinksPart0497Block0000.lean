import Cloud.Route.Crop.AppliedLinksPart0497Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0497Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((497,402,0,0),P497L402S0O0.box),((497,402,1,0),P497L402S1O0.box),((497,402,2,0),P497L402S2O0.box),((497,402,3,0),P497L402S3O0.box),((497,402,4,0),P497L402S4O0.box),((497,402,5,0),P497L402S5O0.box),((497,422,0,0),P497L422S0O0.box),((497,422,1,0),P497L422S1O0.box),((497,422,2,0),P497L422S2O0.box),((497,422,3,0),P497L422S3O0.box),((497,434,1,0),P497L434S1O0.box),((497,434,2,0),P497L434S2O0.box),((497,434,3,0),P497L434S3O0.box),((497,434,4,0),P497L434S4O0.box),((497,434,5,0),P497L434S5O0.box),((497,434,6,0),P497L434S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP497L402S0O0 : source (497,402,0,0) = some P497L402S0O0.box := by decide +kernel
theorem sourceP497L402S1O0 : source (497,402,1,0) = some P497L402S1O0.box := by decide +kernel
theorem sourceP497L402S2O0 : source (497,402,2,0) = some P497L402S2O0.box := by decide +kernel
theorem sourceP497L402S3O0 : source (497,402,3,0) = some P497L402S3O0.box := by decide +kernel
theorem sourceP497L402S4O0 : source (497,402,4,0) = some P497L402S4O0.box := by decide +kernel
theorem sourceP497L402S5O0 : source (497,402,5,0) = some P497L402S5O0.box := by decide +kernel
theorem sourceP497L422S0O0 : source (497,422,0,0) = some P497L422S0O0.box := by decide +kernel
theorem sourceP497L422S1O0 : source (497,422,1,0) = some P497L422S1O0.box := by decide +kernel
theorem sourceP497L422S2O0 : source (497,422,2,0) = some P497L422S2O0.box := by decide +kernel
theorem sourceP497L422S3O0 : source (497,422,3,0) = some P497L422S3O0.box := by decide +kernel
theorem sourceP497L434S1O0 : source (497,434,1,0) = some P497L434S1O0.box := by decide +kernel
theorem sourceP497L434S2O0 : source (497,434,2,0) = some P497L434S2O0.box := by decide +kernel
theorem sourceP497L434S3O0 : source (497,434,3,0) = some P497L434S3O0.box := by decide +kernel
theorem sourceP497L434S4O0 : source (497,434,4,0) = some P497L434S4O0.box := by decide +kernel
theorem sourceP497L434S5O0 : source (497,434,5,0) = some P497L434S5O0.box := by decide +kernel
theorem sourceP497L434S6O0 : source (497,434,6,0) = some P497L434S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (497,402,0,0) ∨ k = (497,402,1,0) ∨ k = (497,402,2,0) ∨ k = (497,402,3,0) ∨ k = (497,402,4,0) ∨ k = (497,402,5,0) ∨ k = (497,422,0,0) ∨ k = (497,422,1,0) ∨ k = (497,422,2,0) ∨ k = (497,422,3,0) ∨ k = (497,434,1,0) ∨ k = (497,434,2,0) ∨ k = (497,434,3,0) ∨ k = (497,434,4,0) ∨ k = (497,434,5,0) ∨ k = (497,434,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0497.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P497L402S0O0.box = b := Option.some.inj (sourceP497L402S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S0O0 p w inside
  · subst k
    have same : P497L402S1O0.box = b := Option.some.inj (sourceP497L402S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S1O0 p w inside
  · subst k
    have same : P497L402S2O0.box = b := Option.some.inj (sourceP497L402S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S2O0 p w inside
  · subst k
    have same : P497L402S3O0.box = b := Option.some.inj (sourceP497L402S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S3O0 p w inside
  · subst k
    have same : P497L402S4O0.box = b := Option.some.inj (sourceP497L402S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S4O0 p w inside
  · subst k
    have same : P497L402S5O0.box = b := Option.some.inj (sourceP497L402S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L402S5O0 p w inside
  · subst k
    have same : P497L422S0O0.box = b := Option.some.inj (sourceP497L422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L422S0O0 p w inside
  · subst k
    have same : P497L422S1O0.box = b := Option.some.inj (sourceP497L422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L422S1O0 p w inside
  · subst k
    have same : P497L422S2O0.box = b := Option.some.inj (sourceP497L422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L422S2O0 p w inside
  · subst k
    have same : P497L422S3O0.box = b := Option.some.inj (sourceP497L422S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L422S3O0 p w inside
  · subst k
    have same : P497L434S1O0.box = b := Option.some.inj (sourceP497L434S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S1O0 p w inside
  · subst k
    have same : P497L434S2O0.box = b := Option.some.inj (sourceP497L434S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S2O0 p w inside
  · subst k
    have same : P497L434S3O0.box = b := Option.some.inj (sourceP497L434S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S3O0 p w inside
  · subst k
    have same : P497L434S4O0.box = b := Option.some.inj (sourceP497L434S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S4O0 p w inside
  · subst k
    have same : P497L434S5O0.box = b := Option.some.inj (sourceP497L434S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S5O0 p w inside
  · subst k
    have same : P497L434S6O0.box = b := Option.some.inj (sourceP497L434S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0497Block0000.rowP497L434S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0497Block0000
