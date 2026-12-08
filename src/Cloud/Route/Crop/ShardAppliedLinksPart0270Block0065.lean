import Cloud.Route.Crop.AppliedLinksPart0270Block0065
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0065
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,20211,6,0),P270L20211S6O0.box),((270,20211,7,0),P270L20211S7O0.box),((270,20211,8,0),P270L20211S8O0.box),((270,20211,9,0),P270L20211S9O0.box),((270,20211,10,0),P270L20211S10O0.box),((270,20367,1,0),P270L20367S1O0.box),((270,20367,2,0),P270L20367S2O0.box),((270,20367,3,0),P270L20367S3O0.box),((270,20367,4,0),P270L20367S4O0.box),((270,20367,5,0),P270L20367S5O0.box),((270,20378,0,0),P270L20378S0O0.box),((270,20458,1,0),P270L20458S1O0.box),((270,20458,3,0),P270L20458S3O0.box),((270,20458,5,0),P270L20458S5O0.box),((270,20458,6,0),P270L20458S6O0.box),((270,21006,0,0),P270L21006S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L20211S6O0 : source (270,20211,6,0) = some P270L20211S6O0.box := by decide +kernel
theorem sourceP270L20211S7O0 : source (270,20211,7,0) = some P270L20211S7O0.box := by decide +kernel
theorem sourceP270L20211S8O0 : source (270,20211,8,0) = some P270L20211S8O0.box := by decide +kernel
theorem sourceP270L20211S9O0 : source (270,20211,9,0) = some P270L20211S9O0.box := by decide +kernel
theorem sourceP270L20211S10O0 : source (270,20211,10,0) = some P270L20211S10O0.box := by decide +kernel
theorem sourceP270L20367S1O0 : source (270,20367,1,0) = some P270L20367S1O0.box := by decide +kernel
theorem sourceP270L20367S2O0 : source (270,20367,2,0) = some P270L20367S2O0.box := by decide +kernel
theorem sourceP270L20367S3O0 : source (270,20367,3,0) = some P270L20367S3O0.box := by decide +kernel
theorem sourceP270L20367S4O0 : source (270,20367,4,0) = some P270L20367S4O0.box := by decide +kernel
theorem sourceP270L20367S5O0 : source (270,20367,5,0) = some P270L20367S5O0.box := by decide +kernel
theorem sourceP270L20378S0O0 : source (270,20378,0,0) = some P270L20378S0O0.box := by decide +kernel
theorem sourceP270L20458S1O0 : source (270,20458,1,0) = some P270L20458S1O0.box := by decide +kernel
theorem sourceP270L20458S3O0 : source (270,20458,3,0) = some P270L20458S3O0.box := by decide +kernel
theorem sourceP270L20458S5O0 : source (270,20458,5,0) = some P270L20458S5O0.box := by decide +kernel
theorem sourceP270L20458S6O0 : source (270,20458,6,0) = some P270L20458S6O0.box := by decide +kernel
theorem sourceP270L21006S0O0 : source (270,21006,0,0) = some P270L21006S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,20211,6,0) ∨ k = (270,20211,7,0) ∨ k = (270,20211,8,0) ∨ k = (270,20211,9,0) ∨ k = (270,20211,10,0) ∨ k = (270,20367,1,0) ∨ k = (270,20367,2,0) ∨ k = (270,20367,3,0) ∨ k = (270,20367,4,0) ∨ k = (270,20367,5,0) ∨ k = (270,20378,0,0) ∨ k = (270,20458,1,0) ∨ k = (270,20458,3,0) ∨ k = (270,20458,5,0) ∨ k = (270,20458,6,0) ∨ k = (270,21006,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L20211S6O0.box = b := Option.some.inj (sourceP270L20211S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20211S6O0 p w inside
  · subst k
    have same : P270L20211S7O0.box = b := Option.some.inj (sourceP270L20211S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20211S7O0 p w inside
  · subst k
    have same : P270L20211S8O0.box = b := Option.some.inj (sourceP270L20211S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20211S8O0 p w inside
  · subst k
    have same : P270L20211S9O0.box = b := Option.some.inj (sourceP270L20211S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20211S9O0 p w inside
  · subst k
    have same : P270L20211S10O0.box = b := Option.some.inj (sourceP270L20211S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20211S10O0 p w inside
  · subst k
    have same : P270L20367S1O0.box = b := Option.some.inj (sourceP270L20367S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20367S1O0 p w inside
  · subst k
    have same : P270L20367S2O0.box = b := Option.some.inj (sourceP270L20367S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20367S2O0 p w inside
  · subst k
    have same : P270L20367S3O0.box = b := Option.some.inj (sourceP270L20367S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20367S3O0 p w inside
  · subst k
    have same : P270L20367S4O0.box = b := Option.some.inj (sourceP270L20367S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20367S4O0 p w inside
  · subst k
    have same : P270L20367S5O0.box = b := Option.some.inj (sourceP270L20367S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20367S5O0 p w inside
  · subst k
    have same : P270L20378S0O0.box = b := Option.some.inj (sourceP270L20378S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20378S0O0 p w inside
  · subst k
    have same : P270L20458S1O0.box = b := Option.some.inj (sourceP270L20458S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20458S1O0 p w inside
  · subst k
    have same : P270L20458S3O0.box = b := Option.some.inj (sourceP270L20458S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20458S3O0 p w inside
  · subst k
    have same : P270L20458S5O0.box = b := Option.some.inj (sourceP270L20458S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20458S5O0 p w inside
  · subst k
    have same : P270L20458S6O0.box = b := Option.some.inj (sourceP270L20458S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L20458S6O0 p w inside
  · subst k
    have same : P270L21006S0O0.box = b := Option.some.inj (sourceP270L21006S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0065.rowP270L21006S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0065
