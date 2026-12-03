import Cloud.Route.Crop.AppliedLinksPart0784Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,1705,3,0),P784L1705S3O0.box),((784,1705,4,0),P784L1705S4O0.box),((784,1705,5,0),P784L1705S5O0.box),((784,1788,1,0),P784L1788S1O0.box),((784,1788,2,0),P784L1788S2O0.box),((784,1788,3,0),P784L1788S3O0.box),((784,1788,4,0),P784L1788S4O0.box),((784,1788,5,0),P784L1788S5O0.box),((784,1788,6,0),P784L1788S6O0.box),((784,1810,5,0),P784L1810S5O0.box),((784,1811,3,0),P784L1811S3O0.box),((784,1811,4,0),P784L1811S4O0.box),((784,1812,1,0),P784L1812S1O0.box),((784,1812,2,0),P784L1812S2O0.box),((784,1812,3,0),P784L1812S3O0.box),((784,1812,4,0),P784L1812S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L1705S3O0 : source (784,1705,3,0) = some P784L1705S3O0.box := by decide +kernel
theorem sourceP784L1705S4O0 : source (784,1705,4,0) = some P784L1705S4O0.box := by decide +kernel
theorem sourceP784L1705S5O0 : source (784,1705,5,0) = some P784L1705S5O0.box := by decide +kernel
theorem sourceP784L1788S1O0 : source (784,1788,1,0) = some P784L1788S1O0.box := by decide +kernel
theorem sourceP784L1788S2O0 : source (784,1788,2,0) = some P784L1788S2O0.box := by decide +kernel
theorem sourceP784L1788S3O0 : source (784,1788,3,0) = some P784L1788S3O0.box := by decide +kernel
theorem sourceP784L1788S4O0 : source (784,1788,4,0) = some P784L1788S4O0.box := by decide +kernel
theorem sourceP784L1788S5O0 : source (784,1788,5,0) = some P784L1788S5O0.box := by decide +kernel
theorem sourceP784L1788S6O0 : source (784,1788,6,0) = some P784L1788S6O0.box := by decide +kernel
theorem sourceP784L1810S5O0 : source (784,1810,5,0) = some P784L1810S5O0.box := by decide +kernel
theorem sourceP784L1811S3O0 : source (784,1811,3,0) = some P784L1811S3O0.box := by decide +kernel
theorem sourceP784L1811S4O0 : source (784,1811,4,0) = some P784L1811S4O0.box := by decide +kernel
theorem sourceP784L1812S1O0 : source (784,1812,1,0) = some P784L1812S1O0.box := by decide +kernel
theorem sourceP784L1812S2O0 : source (784,1812,2,0) = some P784L1812S2O0.box := by decide +kernel
theorem sourceP784L1812S3O0 : source (784,1812,3,0) = some P784L1812S3O0.box := by decide +kernel
theorem sourceP784L1812S4O0 : source (784,1812,4,0) = some P784L1812S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,1705,3,0) ∨ k = (784,1705,4,0) ∨ k = (784,1705,5,0) ∨ k = (784,1788,1,0) ∨ k = (784,1788,2,0) ∨ k = (784,1788,3,0) ∨ k = (784,1788,4,0) ∨ k = (784,1788,5,0) ∨ k = (784,1788,6,0) ∨ k = (784,1810,5,0) ∨ k = (784,1811,3,0) ∨ k = (784,1811,4,0) ∨ k = (784,1812,1,0) ∨ k = (784,1812,2,0) ∨ k = (784,1812,3,0) ∨ k = (784,1812,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L1705S3O0.box = b := Option.some.inj (sourceP784L1705S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1705S3O0 p w inside
  · subst k
    have same : P784L1705S4O0.box = b := Option.some.inj (sourceP784L1705S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1705S4O0 p w inside
  · subst k
    have same : P784L1705S5O0.box = b := Option.some.inj (sourceP784L1705S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1705S5O0 p w inside
  · subst k
    have same : P784L1788S1O0.box = b := Option.some.inj (sourceP784L1788S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S1O0 p w inside
  · subst k
    have same : P784L1788S2O0.box = b := Option.some.inj (sourceP784L1788S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S2O0 p w inside
  · subst k
    have same : P784L1788S3O0.box = b := Option.some.inj (sourceP784L1788S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S3O0 p w inside
  · subst k
    have same : P784L1788S4O0.box = b := Option.some.inj (sourceP784L1788S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S4O0 p w inside
  · subst k
    have same : P784L1788S5O0.box = b := Option.some.inj (sourceP784L1788S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S5O0 p w inside
  · subst k
    have same : P784L1788S6O0.box = b := Option.some.inj (sourceP784L1788S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1788S6O0 p w inside
  · subst k
    have same : P784L1810S5O0.box = b := Option.some.inj (sourceP784L1810S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1810S5O0 p w inside
  · subst k
    have same : P784L1811S3O0.box = b := Option.some.inj (sourceP784L1811S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1811S3O0 p w inside
  · subst k
    have same : P784L1811S4O0.box = b := Option.some.inj (sourceP784L1811S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1811S4O0 p w inside
  · subst k
    have same : P784L1812S1O0.box = b := Option.some.inj (sourceP784L1812S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1812S1O0 p w inside
  · subst k
    have same : P784L1812S2O0.box = b := Option.some.inj (sourceP784L1812S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1812S2O0 p w inside
  · subst k
    have same : P784L1812S3O0.box = b := Option.some.inj (sourceP784L1812S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1812S3O0 p w inside
  · subst k
    have same : P784L1812S4O0.box = b := Option.some.inj (sourceP784L1812S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0005.rowP784L1812S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0005
