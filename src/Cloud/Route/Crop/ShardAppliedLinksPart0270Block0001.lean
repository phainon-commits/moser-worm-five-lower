import Cloud.Route.Crop.AppliedLinksPart0270Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,497,0,0),P270L497S0O0.box),((270,497,1,0),P270L497S1O0.box),((270,497,2,0),P270L497S2O0.box),((270,497,3,0),P270L497S3O0.box),((270,497,4,0),P270L497S4O0.box),((270,497,5,0),P270L497S5O0.box),((270,600,0,0),P270L600S0O0.box),((270,600,1,0),P270L600S1O0.box),((270,600,9,0),P270L600S9O0.box),((270,600,10,0),P270L600S10O0.box),((270,624,0,0),P270L624S0O0.box),((270,624,3,0),P270L624S3O0.box),((270,624,4,0),P270L624S4O0.box),((270,624,5,0),P270L624S5O0.box),((270,865,0,0),P270L865S0O0.box),((270,865,4,0),P270L865S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L497S0O0 : source (270,497,0,0) = some P270L497S0O0.box := by decide +kernel
theorem sourceP270L497S1O0 : source (270,497,1,0) = some P270L497S1O0.box := by decide +kernel
theorem sourceP270L497S2O0 : source (270,497,2,0) = some P270L497S2O0.box := by decide +kernel
theorem sourceP270L497S3O0 : source (270,497,3,0) = some P270L497S3O0.box := by decide +kernel
theorem sourceP270L497S4O0 : source (270,497,4,0) = some P270L497S4O0.box := by decide +kernel
theorem sourceP270L497S5O0 : source (270,497,5,0) = some P270L497S5O0.box := by decide +kernel
theorem sourceP270L600S0O0 : source (270,600,0,0) = some P270L600S0O0.box := by decide +kernel
theorem sourceP270L600S1O0 : source (270,600,1,0) = some P270L600S1O0.box := by decide +kernel
theorem sourceP270L600S9O0 : source (270,600,9,0) = some P270L600S9O0.box := by decide +kernel
theorem sourceP270L600S10O0 : source (270,600,10,0) = some P270L600S10O0.box := by decide +kernel
theorem sourceP270L624S0O0 : source (270,624,0,0) = some P270L624S0O0.box := by decide +kernel
theorem sourceP270L624S3O0 : source (270,624,3,0) = some P270L624S3O0.box := by decide +kernel
theorem sourceP270L624S4O0 : source (270,624,4,0) = some P270L624S4O0.box := by decide +kernel
theorem sourceP270L624S5O0 : source (270,624,5,0) = some P270L624S5O0.box := by decide +kernel
theorem sourceP270L865S0O0 : source (270,865,0,0) = some P270L865S0O0.box := by decide +kernel
theorem sourceP270L865S4O0 : source (270,865,4,0) = some P270L865S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,497,0,0) ∨ k = (270,497,1,0) ∨ k = (270,497,2,0) ∨ k = (270,497,3,0) ∨ k = (270,497,4,0) ∨ k = (270,497,5,0) ∨ k = (270,600,0,0) ∨ k = (270,600,1,0) ∨ k = (270,600,9,0) ∨ k = (270,600,10,0) ∨ k = (270,624,0,0) ∨ k = (270,624,3,0) ∨ k = (270,624,4,0) ∨ k = (270,624,5,0) ∨ k = (270,865,0,0) ∨ k = (270,865,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L497S0O0.box = b := Option.some.inj (sourceP270L497S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S0O0 p w inside
  · subst k
    have same : P270L497S1O0.box = b := Option.some.inj (sourceP270L497S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S1O0 p w inside
  · subst k
    have same : P270L497S2O0.box = b := Option.some.inj (sourceP270L497S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S2O0 p w inside
  · subst k
    have same : P270L497S3O0.box = b := Option.some.inj (sourceP270L497S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S3O0 p w inside
  · subst k
    have same : P270L497S4O0.box = b := Option.some.inj (sourceP270L497S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S4O0 p w inside
  · subst k
    have same : P270L497S5O0.box = b := Option.some.inj (sourceP270L497S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L497S5O0 p w inside
  · subst k
    have same : P270L600S0O0.box = b := Option.some.inj (sourceP270L600S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L600S0O0 p w inside
  · subst k
    have same : P270L600S1O0.box = b := Option.some.inj (sourceP270L600S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L600S1O0 p w inside
  · subst k
    have same : P270L600S9O0.box = b := Option.some.inj (sourceP270L600S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L600S9O0 p w inside
  · subst k
    have same : P270L600S10O0.box = b := Option.some.inj (sourceP270L600S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L600S10O0 p w inside
  · subst k
    have same : P270L624S0O0.box = b := Option.some.inj (sourceP270L624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L624S0O0 p w inside
  · subst k
    have same : P270L624S3O0.box = b := Option.some.inj (sourceP270L624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L624S3O0 p w inside
  · subst k
    have same : P270L624S4O0.box = b := Option.some.inj (sourceP270L624S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L624S4O0 p w inside
  · subst k
    have same : P270L624S5O0.box = b := Option.some.inj (sourceP270L624S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L624S5O0 p w inside
  · subst k
    have same : P270L865S0O0.box = b := Option.some.inj (sourceP270L865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L865S0O0 p w inside
  · subst k
    have same : P270L865S4O0.box = b := Option.some.inj (sourceP270L865S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0001.rowP270L865S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0001
