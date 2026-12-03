import Cloud.Route.Crop.AppliedLinksPart0258Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((258,213,0,0),P258L213S0O0.box),((258,213,1,0),P258L213S1O0.box),((258,213,2,0),P258L213S2O0.box),((258,213,3,0),P258L213S3O0.box),((258,220,0,0),P258L220S0O0.box),((258,227,0,0),P258L227S0O0.box),((258,227,1,0),P258L227S1O0.box),((258,227,2,0),P258L227S2O0.box),((258,227,3,0),P258L227S3O0.box),((258,227,4,0),P258L227S4O0.box),((258,227,5,0),P258L227S5O0.box),((258,227,6,0),P258L227S6O0.box),((258,233,0,0),P258L233S0O0.box),((258,247,0,0),P258L247S0O0.box),((258,247,1,0),P258L247S1O0.box),((258,247,2,0),P258L247S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP258L213S0O0 : source (258,213,0,0) = some P258L213S0O0.box := by decide +kernel
theorem sourceP258L213S1O0 : source (258,213,1,0) = some P258L213S1O0.box := by decide +kernel
theorem sourceP258L213S2O0 : source (258,213,2,0) = some P258L213S2O0.box := by decide +kernel
theorem sourceP258L213S3O0 : source (258,213,3,0) = some P258L213S3O0.box := by decide +kernel
theorem sourceP258L220S0O0 : source (258,220,0,0) = some P258L220S0O0.box := by decide +kernel
theorem sourceP258L227S0O0 : source (258,227,0,0) = some P258L227S0O0.box := by decide +kernel
theorem sourceP258L227S1O0 : source (258,227,1,0) = some P258L227S1O0.box := by decide +kernel
theorem sourceP258L227S2O0 : source (258,227,2,0) = some P258L227S2O0.box := by decide +kernel
theorem sourceP258L227S3O0 : source (258,227,3,0) = some P258L227S3O0.box := by decide +kernel
theorem sourceP258L227S4O0 : source (258,227,4,0) = some P258L227S4O0.box := by decide +kernel
theorem sourceP258L227S5O0 : source (258,227,5,0) = some P258L227S5O0.box := by decide +kernel
theorem sourceP258L227S6O0 : source (258,227,6,0) = some P258L227S6O0.box := by decide +kernel
theorem sourceP258L233S0O0 : source (258,233,0,0) = some P258L233S0O0.box := by decide +kernel
theorem sourceP258L247S0O0 : source (258,247,0,0) = some P258L247S0O0.box := by decide +kernel
theorem sourceP258L247S1O0 : source (258,247,1,0) = some P258L247S1O0.box := by decide +kernel
theorem sourceP258L247S2O0 : source (258,247,2,0) = some P258L247S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (258,213,0,0) ∨ k = (258,213,1,0) ∨ k = (258,213,2,0) ∨ k = (258,213,3,0) ∨ k = (258,220,0,0) ∨ k = (258,227,0,0) ∨ k = (258,227,1,0) ∨ k = (258,227,2,0) ∨ k = (258,227,3,0) ∨ k = (258,227,4,0) ∨ k = (258,227,5,0) ∨ k = (258,227,6,0) ∨ k = (258,233,0,0) ∨ k = (258,247,0,0) ∨ k = (258,247,1,0) ∨ k = (258,247,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0258.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P258L213S0O0.box = b := Option.some.inj (sourceP258L213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L213S0O0 p w inside
  · subst k
    have same : P258L213S1O0.box = b := Option.some.inj (sourceP258L213S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L213S1O0 p w inside
  · subst k
    have same : P258L213S2O0.box = b := Option.some.inj (sourceP258L213S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L213S2O0 p w inside
  · subst k
    have same : P258L213S3O0.box = b := Option.some.inj (sourceP258L213S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L213S3O0 p w inside
  · subst k
    have same : P258L220S0O0.box = b := Option.some.inj (sourceP258L220S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L220S0O0 p w inside
  · subst k
    have same : P258L227S0O0.box = b := Option.some.inj (sourceP258L227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S0O0 p w inside
  · subst k
    have same : P258L227S1O0.box = b := Option.some.inj (sourceP258L227S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S1O0 p w inside
  · subst k
    have same : P258L227S2O0.box = b := Option.some.inj (sourceP258L227S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S2O0 p w inside
  · subst k
    have same : P258L227S3O0.box = b := Option.some.inj (sourceP258L227S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S3O0 p w inside
  · subst k
    have same : P258L227S4O0.box = b := Option.some.inj (sourceP258L227S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S4O0 p w inside
  · subst k
    have same : P258L227S5O0.box = b := Option.some.inj (sourceP258L227S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S5O0 p w inside
  · subst k
    have same : P258L227S6O0.box = b := Option.some.inj (sourceP258L227S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L227S6O0 p w inside
  · subst k
    have same : P258L233S0O0.box = b := Option.some.inj (sourceP258L233S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L233S0O0 p w inside
  · subst k
    have same : P258L247S0O0.box = b := Option.some.inj (sourceP258L247S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L247S0O0 p w inside
  · subst k
    have same : P258L247S1O0.box = b := Option.some.inj (sourceP258L247S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L247S1O0 p w inside
  · subst k
    have same : P258L247S2O0.box = b := Option.some.inj (sourceP258L247S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0258Block0000.rowP258L247S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0258Block0000
