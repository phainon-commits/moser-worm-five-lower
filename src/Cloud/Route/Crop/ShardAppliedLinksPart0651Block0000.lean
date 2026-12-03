import Cloud.Route.Crop.AppliedLinksPart0651Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((651,308,0,0),P651L308S0O0.box),((651,308,3,0),P651L308S3O0.box),((651,308,5,0),P651L308S5O0.box),((651,309,0,0),P651L309S0O0.box),((651,309,1,0),P651L309S1O0.box),((651,309,5,0),P651L309S5O0.box),((651,309,7,0),P651L309S7O0.box),((651,310,0,0),P651L310S0O0.box),((651,310,1,0),P651L310S1O0.box),((651,310,4,0),P651L310S4O0.box),((651,310,6,0),P651L310S6O0.box),((651,316,0,0),P651L316S0O0.box),((651,316,1,0),P651L316S1O0.box),((651,316,2,0),P651L316S2O0.box),((651,316,3,0),P651L316S3O0.box),((651,316,4,0),P651L316S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP651L308S0O0 : source (651,308,0,0) = some P651L308S0O0.box := by decide +kernel
theorem sourceP651L308S3O0 : source (651,308,3,0) = some P651L308S3O0.box := by decide +kernel
theorem sourceP651L308S5O0 : source (651,308,5,0) = some P651L308S5O0.box := by decide +kernel
theorem sourceP651L309S0O0 : source (651,309,0,0) = some P651L309S0O0.box := by decide +kernel
theorem sourceP651L309S1O0 : source (651,309,1,0) = some P651L309S1O0.box := by decide +kernel
theorem sourceP651L309S5O0 : source (651,309,5,0) = some P651L309S5O0.box := by decide +kernel
theorem sourceP651L309S7O0 : source (651,309,7,0) = some P651L309S7O0.box := by decide +kernel
theorem sourceP651L310S0O0 : source (651,310,0,0) = some P651L310S0O0.box := by decide +kernel
theorem sourceP651L310S1O0 : source (651,310,1,0) = some P651L310S1O0.box := by decide +kernel
theorem sourceP651L310S4O0 : source (651,310,4,0) = some P651L310S4O0.box := by decide +kernel
theorem sourceP651L310S6O0 : source (651,310,6,0) = some P651L310S6O0.box := by decide +kernel
theorem sourceP651L316S0O0 : source (651,316,0,0) = some P651L316S0O0.box := by decide +kernel
theorem sourceP651L316S1O0 : source (651,316,1,0) = some P651L316S1O0.box := by decide +kernel
theorem sourceP651L316S2O0 : source (651,316,2,0) = some P651L316S2O0.box := by decide +kernel
theorem sourceP651L316S3O0 : source (651,316,3,0) = some P651L316S3O0.box := by decide +kernel
theorem sourceP651L316S4O0 : source (651,316,4,0) = some P651L316S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (651,308,0,0) ∨ k = (651,308,3,0) ∨ k = (651,308,5,0) ∨ k = (651,309,0,0) ∨ k = (651,309,1,0) ∨ k = (651,309,5,0) ∨ k = (651,309,7,0) ∨ k = (651,310,0,0) ∨ k = (651,310,1,0) ∨ k = (651,310,4,0) ∨ k = (651,310,6,0) ∨ k = (651,316,0,0) ∨ k = (651,316,1,0) ∨ k = (651,316,2,0) ∨ k = (651,316,3,0) ∨ k = (651,316,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0651.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P651L308S0O0.box = b := Option.some.inj (sourceP651L308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L308S0O0 p w inside
  · subst k
    have same : P651L308S3O0.box = b := Option.some.inj (sourceP651L308S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L308S3O0 p w inside
  · subst k
    have same : P651L308S5O0.box = b := Option.some.inj (sourceP651L308S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L308S5O0 p w inside
  · subst k
    have same : P651L309S0O0.box = b := Option.some.inj (sourceP651L309S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L309S0O0 p w inside
  · subst k
    have same : P651L309S1O0.box = b := Option.some.inj (sourceP651L309S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L309S1O0 p w inside
  · subst k
    have same : P651L309S5O0.box = b := Option.some.inj (sourceP651L309S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L309S5O0 p w inside
  · subst k
    have same : P651L309S7O0.box = b := Option.some.inj (sourceP651L309S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L309S7O0 p w inside
  · subst k
    have same : P651L310S0O0.box = b := Option.some.inj (sourceP651L310S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L310S0O0 p w inside
  · subst k
    have same : P651L310S1O0.box = b := Option.some.inj (sourceP651L310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L310S1O0 p w inside
  · subst k
    have same : P651L310S4O0.box = b := Option.some.inj (sourceP651L310S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L310S4O0 p w inside
  · subst k
    have same : P651L310S6O0.box = b := Option.some.inj (sourceP651L310S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L310S6O0 p w inside
  · subst k
    have same : P651L316S0O0.box = b := Option.some.inj (sourceP651L316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L316S0O0 p w inside
  · subst k
    have same : P651L316S1O0.box = b := Option.some.inj (sourceP651L316S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L316S1O0 p w inside
  · subst k
    have same : P651L316S2O0.box = b := Option.some.inj (sourceP651L316S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L316S2O0 p w inside
  · subst k
    have same : P651L316S3O0.box = b := Option.some.inj (sourceP651L316S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L316S3O0 p w inside
  · subst k
    have same : P651L316S4O0.box = b := Option.some.inj (sourceP651L316S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0651Block0000.rowP651L316S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0651Block0000
