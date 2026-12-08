import Cloud.Route.Crop.AppliedLinksPart0784Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,885,1,0),P784L885S1O0.box),((784,885,2,0),P784L885S2O0.box),((784,885,3,0),P784L885S3O0.box),((784,885,4,0),P784L885S4O0.box),((784,885,5,0),P784L885S5O0.box),((784,983,0,0),P784L983S0O0.box),((784,983,1,0),P784L983S1O0.box),((784,1114,0,0),P784L1114S0O0.box),((784,1114,1,0),P784L1114S1O0.box),((784,1114,2,0),P784L1114S2O0.box),((784,1114,3,0),P784L1114S3O0.box),((784,1114,4,0),P784L1114S4O0.box),((784,1114,5,0),P784L1114S5O0.box),((784,1114,6,0),P784L1114S6O0.box),((784,1114,7,0),P784L1114S7O0.box),((784,1596,0,0),P784L1596S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L885S1O0 : source (784,885,1,0) = some P784L885S1O0.box := by decide +kernel
theorem sourceP784L885S2O0 : source (784,885,2,0) = some P784L885S2O0.box := by decide +kernel
theorem sourceP784L885S3O0 : source (784,885,3,0) = some P784L885S3O0.box := by decide +kernel
theorem sourceP784L885S4O0 : source (784,885,4,0) = some P784L885S4O0.box := by decide +kernel
theorem sourceP784L885S5O0 : source (784,885,5,0) = some P784L885S5O0.box := by decide +kernel
theorem sourceP784L983S0O0 : source (784,983,0,0) = some P784L983S0O0.box := by decide +kernel
theorem sourceP784L983S1O0 : source (784,983,1,0) = some P784L983S1O0.box := by decide +kernel
theorem sourceP784L1114S0O0 : source (784,1114,0,0) = some P784L1114S0O0.box := by decide +kernel
theorem sourceP784L1114S1O0 : source (784,1114,1,0) = some P784L1114S1O0.box := by decide +kernel
theorem sourceP784L1114S2O0 : source (784,1114,2,0) = some P784L1114S2O0.box := by decide +kernel
theorem sourceP784L1114S3O0 : source (784,1114,3,0) = some P784L1114S3O0.box := by decide +kernel
theorem sourceP784L1114S4O0 : source (784,1114,4,0) = some P784L1114S4O0.box := by decide +kernel
theorem sourceP784L1114S5O0 : source (784,1114,5,0) = some P784L1114S5O0.box := by decide +kernel
theorem sourceP784L1114S6O0 : source (784,1114,6,0) = some P784L1114S6O0.box := by decide +kernel
theorem sourceP784L1114S7O0 : source (784,1114,7,0) = some P784L1114S7O0.box := by decide +kernel
theorem sourceP784L1596S0O0 : source (784,1596,0,0) = some P784L1596S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,885,1,0) ∨ k = (784,885,2,0) ∨ k = (784,885,3,0) ∨ k = (784,885,4,0) ∨ k = (784,885,5,0) ∨ k = (784,983,0,0) ∨ k = (784,983,1,0) ∨ k = (784,1114,0,0) ∨ k = (784,1114,1,0) ∨ k = (784,1114,2,0) ∨ k = (784,1114,3,0) ∨ k = (784,1114,4,0) ∨ k = (784,1114,5,0) ∨ k = (784,1114,6,0) ∨ k = (784,1114,7,0) ∨ k = (784,1596,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L885S1O0.box = b := Option.some.inj (sourceP784L885S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L885S1O0 p w inside
  · subst k
    have same : P784L885S2O0.box = b := Option.some.inj (sourceP784L885S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L885S2O0 p w inside
  · subst k
    have same : P784L885S3O0.box = b := Option.some.inj (sourceP784L885S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L885S3O0 p w inside
  · subst k
    have same : P784L885S4O0.box = b := Option.some.inj (sourceP784L885S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L885S4O0 p w inside
  · subst k
    have same : P784L885S5O0.box = b := Option.some.inj (sourceP784L885S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L885S5O0 p w inside
  · subst k
    have same : P784L983S0O0.box = b := Option.some.inj (sourceP784L983S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L983S0O0 p w inside
  · subst k
    have same : P784L983S1O0.box = b := Option.some.inj (sourceP784L983S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L983S1O0 p w inside
  · subst k
    have same : P784L1114S0O0.box = b := Option.some.inj (sourceP784L1114S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S0O0 p w inside
  · subst k
    have same : P784L1114S1O0.box = b := Option.some.inj (sourceP784L1114S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S1O0 p w inside
  · subst k
    have same : P784L1114S2O0.box = b := Option.some.inj (sourceP784L1114S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S2O0 p w inside
  · subst k
    have same : P784L1114S3O0.box = b := Option.some.inj (sourceP784L1114S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S3O0 p w inside
  · subst k
    have same : P784L1114S4O0.box = b := Option.some.inj (sourceP784L1114S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S4O0 p w inside
  · subst k
    have same : P784L1114S5O0.box = b := Option.some.inj (sourceP784L1114S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S5O0 p w inside
  · subst k
    have same : P784L1114S6O0.box = b := Option.some.inj (sourceP784L1114S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S6O0 p w inside
  · subst k
    have same : P784L1114S7O0.box = b := Option.some.inj (sourceP784L1114S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1114S7O0 p w inside
  · subst k
    have same : P784L1596S0O0.box = b := Option.some.inj (sourceP784L1596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0002.rowP784L1596S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0002
