import Cloud.Route.Crop.AppliedLinksPart0784Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,13138,2,0),P784L13138S2O0.box),((784,13181,0,0),P784L13181S0O0.box),((784,13181,1,0),P784L13181S1O0.box),((784,13181,3,0),P784L13181S3O0.box),((784,13181,4,0),P784L13181S4O0.box),((784,13181,5,0),P784L13181S5O0.box),((784,13181,6,0),P784L13181S6O0.box),((784,13181,7,0),P784L13181S7O0.box),((784,13181,9,0),P784L13181S9O0.box),((784,13181,12,0),P784L13181S12O0.box),((784,13248,0,0),P784L13248S0O0.box),((784,13248,1,0),P784L13248S1O0.box),((784,13248,2,0),P784L13248S2O0.box),((784,13248,3,0),P784L13248S3O0.box),((784,13252,1,0),P784L13252S1O0.box),((784,13338,1,0),P784L13338S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L13138S2O0 : source (784,13138,2,0) = some P784L13138S2O0.box := by decide +kernel
theorem sourceP784L13181S0O0 : source (784,13181,0,0) = some P784L13181S0O0.box := by decide +kernel
theorem sourceP784L13181S1O0 : source (784,13181,1,0) = some P784L13181S1O0.box := by decide +kernel
theorem sourceP784L13181S3O0 : source (784,13181,3,0) = some P784L13181S3O0.box := by decide +kernel
theorem sourceP784L13181S4O0 : source (784,13181,4,0) = some P784L13181S4O0.box := by decide +kernel
theorem sourceP784L13181S5O0 : source (784,13181,5,0) = some P784L13181S5O0.box := by decide +kernel
theorem sourceP784L13181S6O0 : source (784,13181,6,0) = some P784L13181S6O0.box := by decide +kernel
theorem sourceP784L13181S7O0 : source (784,13181,7,0) = some P784L13181S7O0.box := by decide +kernel
theorem sourceP784L13181S9O0 : source (784,13181,9,0) = some P784L13181S9O0.box := by decide +kernel
theorem sourceP784L13181S12O0 : source (784,13181,12,0) = some P784L13181S12O0.box := by decide +kernel
theorem sourceP784L13248S0O0 : source (784,13248,0,0) = some P784L13248S0O0.box := by decide +kernel
theorem sourceP784L13248S1O0 : source (784,13248,1,0) = some P784L13248S1O0.box := by decide +kernel
theorem sourceP784L13248S2O0 : source (784,13248,2,0) = some P784L13248S2O0.box := by decide +kernel
theorem sourceP784L13248S3O0 : source (784,13248,3,0) = some P784L13248S3O0.box := by decide +kernel
theorem sourceP784L13252S1O0 : source (784,13252,1,0) = some P784L13252S1O0.box := by decide +kernel
theorem sourceP784L13338S1O0 : source (784,13338,1,0) = some P784L13338S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,13138,2,0) ∨ k = (784,13181,0,0) ∨ k = (784,13181,1,0) ∨ k = (784,13181,3,0) ∨ k = (784,13181,4,0) ∨ k = (784,13181,5,0) ∨ k = (784,13181,6,0) ∨ k = (784,13181,7,0) ∨ k = (784,13181,9,0) ∨ k = (784,13181,12,0) ∨ k = (784,13248,0,0) ∨ k = (784,13248,1,0) ∨ k = (784,13248,2,0) ∨ k = (784,13248,3,0) ∨ k = (784,13252,1,0) ∨ k = (784,13338,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L13138S2O0.box = b := Option.some.inj (sourceP784L13138S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13138S2O0 p w inside
  · subst k
    have same : P784L13181S0O0.box = b := Option.some.inj (sourceP784L13181S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S0O0 p w inside
  · subst k
    have same : P784L13181S1O0.box = b := Option.some.inj (sourceP784L13181S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S1O0 p w inside
  · subst k
    have same : P784L13181S3O0.box = b := Option.some.inj (sourceP784L13181S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S3O0 p w inside
  · subst k
    have same : P784L13181S4O0.box = b := Option.some.inj (sourceP784L13181S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S4O0 p w inside
  · subst k
    have same : P784L13181S5O0.box = b := Option.some.inj (sourceP784L13181S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S5O0 p w inside
  · subst k
    have same : P784L13181S6O0.box = b := Option.some.inj (sourceP784L13181S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S6O0 p w inside
  · subst k
    have same : P784L13181S7O0.box = b := Option.some.inj (sourceP784L13181S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S7O0 p w inside
  · subst k
    have same : P784L13181S9O0.box = b := Option.some.inj (sourceP784L13181S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S9O0 p w inside
  · subst k
    have same : P784L13181S12O0.box = b := Option.some.inj (sourceP784L13181S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13181S12O0 p w inside
  · subst k
    have same : P784L13248S0O0.box = b := Option.some.inj (sourceP784L13248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13248S0O0 p w inside
  · subst k
    have same : P784L13248S1O0.box = b := Option.some.inj (sourceP784L13248S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13248S1O0 p w inside
  · subst k
    have same : P784L13248S2O0.box = b := Option.some.inj (sourceP784L13248S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13248S2O0 p w inside
  · subst k
    have same : P784L13248S3O0.box = b := Option.some.inj (sourceP784L13248S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13248S3O0 p w inside
  · subst k
    have same : P784L13252S1O0.box = b := Option.some.inj (sourceP784L13252S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13252S1O0 p w inside
  · subst k
    have same : P784L13338S1O0.box = b := Option.some.inj (sourceP784L13338S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0022.rowP784L13338S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0022
