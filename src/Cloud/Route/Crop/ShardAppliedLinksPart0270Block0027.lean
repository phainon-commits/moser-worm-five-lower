import Cloud.Route.Crop.AppliedLinksPart0270Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8327,9,0),P270L8327S9O0.box),((270,8335,0,0),P270L8335S0O0.box),((270,8335,1,0),P270L8335S1O0.box),((270,8335,2,0),P270L8335S2O0.box),((270,8335,3,0),P270L8335S3O0.box),((270,8335,8,0),P270L8335S8O0.box),((270,8367,1,0),P270L8367S1O0.box),((270,8375,0,0),P270L8375S0O0.box),((270,8375,1,0),P270L8375S1O0.box),((270,8375,2,0),P270L8375S2O0.box),((270,8433,0,0),P270L8433S0O0.box),((270,8433,1,0),P270L8433S1O0.box),((270,8434,0,0),P270L8434S0O0.box),((270,8434,1,0),P270L8434S1O0.box),((270,8434,2,0),P270L8434S2O0.box),((270,8437,0,0),P270L8437S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8327S9O0 : source (270,8327,9,0) = some P270L8327S9O0.box := by decide +kernel
theorem sourceP270L8335S0O0 : source (270,8335,0,0) = some P270L8335S0O0.box := by decide +kernel
theorem sourceP270L8335S1O0 : source (270,8335,1,0) = some P270L8335S1O0.box := by decide +kernel
theorem sourceP270L8335S2O0 : source (270,8335,2,0) = some P270L8335S2O0.box := by decide +kernel
theorem sourceP270L8335S3O0 : source (270,8335,3,0) = some P270L8335S3O0.box := by decide +kernel
theorem sourceP270L8335S8O0 : source (270,8335,8,0) = some P270L8335S8O0.box := by decide +kernel
theorem sourceP270L8367S1O0 : source (270,8367,1,0) = some P270L8367S1O0.box := by decide +kernel
theorem sourceP270L8375S0O0 : source (270,8375,0,0) = some P270L8375S0O0.box := by decide +kernel
theorem sourceP270L8375S1O0 : source (270,8375,1,0) = some P270L8375S1O0.box := by decide +kernel
theorem sourceP270L8375S2O0 : source (270,8375,2,0) = some P270L8375S2O0.box := by decide +kernel
theorem sourceP270L8433S0O0 : source (270,8433,0,0) = some P270L8433S0O0.box := by decide +kernel
theorem sourceP270L8433S1O0 : source (270,8433,1,0) = some P270L8433S1O0.box := by decide +kernel
theorem sourceP270L8434S0O0 : source (270,8434,0,0) = some P270L8434S0O0.box := by decide +kernel
theorem sourceP270L8434S1O0 : source (270,8434,1,0) = some P270L8434S1O0.box := by decide +kernel
theorem sourceP270L8434S2O0 : source (270,8434,2,0) = some P270L8434S2O0.box := by decide +kernel
theorem sourceP270L8437S0O0 : source (270,8437,0,0) = some P270L8437S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8327,9,0) ∨ k = (270,8335,0,0) ∨ k = (270,8335,1,0) ∨ k = (270,8335,2,0) ∨ k = (270,8335,3,0) ∨ k = (270,8335,8,0) ∨ k = (270,8367,1,0) ∨ k = (270,8375,0,0) ∨ k = (270,8375,1,0) ∨ k = (270,8375,2,0) ∨ k = (270,8433,0,0) ∨ k = (270,8433,1,0) ∨ k = (270,8434,0,0) ∨ k = (270,8434,1,0) ∨ k = (270,8434,2,0) ∨ k = (270,8437,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8327S9O0.box = b := Option.some.inj (sourceP270L8327S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8327S9O0 p w inside
  · subst k
    have same : P270L8335S0O0.box = b := Option.some.inj (sourceP270L8335S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8335S0O0 p w inside
  · subst k
    have same : P270L8335S1O0.box = b := Option.some.inj (sourceP270L8335S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8335S1O0 p w inside
  · subst k
    have same : P270L8335S2O0.box = b := Option.some.inj (sourceP270L8335S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8335S2O0 p w inside
  · subst k
    have same : P270L8335S3O0.box = b := Option.some.inj (sourceP270L8335S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8335S3O0 p w inside
  · subst k
    have same : P270L8335S8O0.box = b := Option.some.inj (sourceP270L8335S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8335S8O0 p w inside
  · subst k
    have same : P270L8367S1O0.box = b := Option.some.inj (sourceP270L8367S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8367S1O0 p w inside
  · subst k
    have same : P270L8375S0O0.box = b := Option.some.inj (sourceP270L8375S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8375S0O0 p w inside
  · subst k
    have same : P270L8375S1O0.box = b := Option.some.inj (sourceP270L8375S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8375S1O0 p w inside
  · subst k
    have same : P270L8375S2O0.box = b := Option.some.inj (sourceP270L8375S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8375S2O0 p w inside
  · subst k
    have same : P270L8433S0O0.box = b := Option.some.inj (sourceP270L8433S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8433S0O0 p w inside
  · subst k
    have same : P270L8433S1O0.box = b := Option.some.inj (sourceP270L8433S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8433S1O0 p w inside
  · subst k
    have same : P270L8434S0O0.box = b := Option.some.inj (sourceP270L8434S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8434S0O0 p w inside
  · subst k
    have same : P270L8434S1O0.box = b := Option.some.inj (sourceP270L8434S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8434S1O0 p w inside
  · subst k
    have same : P270L8434S2O0.box = b := Option.some.inj (sourceP270L8434S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8434S2O0 p w inside
  · subst k
    have same : P270L8437S0O0.box = b := Option.some.inj (sourceP270L8437S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0027.rowP270L8437S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0027
