import Cloud.Route.Crop.AppliedLinksPart0270Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8022,3,0),P270L8022S3O0.box),((270,8022,4,0),P270L8022S4O0.box),((270,8022,10,0),P270L8022S10O0.box),((270,8022,13,0),P270L8022S13O0.box),((270,8027,0,0),P270L8027S0O0.box),((270,8027,1,0),P270L8027S1O0.box),((270,8027,4,0),P270L8027S4O0.box),((270,8029,6,0),P270L8029S6O0.box),((270,8032,0,0),P270L8032S0O0.box),((270,8032,1,0),P270L8032S1O0.box),((270,8043,1,0),P270L8043S1O0.box),((270,8043,5,0),P270L8043S5O0.box),((270,8043,9,0),P270L8043S9O0.box),((270,8043,10,0),P270L8043S10O0.box),((270,8043,11,0),P270L8043S11O0.box),((270,8043,13,0),P270L8043S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8022S3O0 : source (270,8022,3,0) = some P270L8022S3O0.box := by decide +kernel
theorem sourceP270L8022S4O0 : source (270,8022,4,0) = some P270L8022S4O0.box := by decide +kernel
theorem sourceP270L8022S10O0 : source (270,8022,10,0) = some P270L8022S10O0.box := by decide +kernel
theorem sourceP270L8022S13O0 : source (270,8022,13,0) = some P270L8022S13O0.box := by decide +kernel
theorem sourceP270L8027S0O0 : source (270,8027,0,0) = some P270L8027S0O0.box := by decide +kernel
theorem sourceP270L8027S1O0 : source (270,8027,1,0) = some P270L8027S1O0.box := by decide +kernel
theorem sourceP270L8027S4O0 : source (270,8027,4,0) = some P270L8027S4O0.box := by decide +kernel
theorem sourceP270L8029S6O0 : source (270,8029,6,0) = some P270L8029S6O0.box := by decide +kernel
theorem sourceP270L8032S0O0 : source (270,8032,0,0) = some P270L8032S0O0.box := by decide +kernel
theorem sourceP270L8032S1O0 : source (270,8032,1,0) = some P270L8032S1O0.box := by decide +kernel
theorem sourceP270L8043S1O0 : source (270,8043,1,0) = some P270L8043S1O0.box := by decide +kernel
theorem sourceP270L8043S5O0 : source (270,8043,5,0) = some P270L8043S5O0.box := by decide +kernel
theorem sourceP270L8043S9O0 : source (270,8043,9,0) = some P270L8043S9O0.box := by decide +kernel
theorem sourceP270L8043S10O0 : source (270,8043,10,0) = some P270L8043S10O0.box := by decide +kernel
theorem sourceP270L8043S11O0 : source (270,8043,11,0) = some P270L8043S11O0.box := by decide +kernel
theorem sourceP270L8043S13O0 : source (270,8043,13,0) = some P270L8043S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8022,3,0) ∨ k = (270,8022,4,0) ∨ k = (270,8022,10,0) ∨ k = (270,8022,13,0) ∨ k = (270,8027,0,0) ∨ k = (270,8027,1,0) ∨ k = (270,8027,4,0) ∨ k = (270,8029,6,0) ∨ k = (270,8032,0,0) ∨ k = (270,8032,1,0) ∨ k = (270,8043,1,0) ∨ k = (270,8043,5,0) ∨ k = (270,8043,9,0) ∨ k = (270,8043,10,0) ∨ k = (270,8043,11,0) ∨ k = (270,8043,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8022S3O0.box = b := Option.some.inj (sourceP270L8022S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8022S3O0 p w inside
  · subst k
    have same : P270L8022S4O0.box = b := Option.some.inj (sourceP270L8022S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8022S4O0 p w inside
  · subst k
    have same : P270L8022S10O0.box = b := Option.some.inj (sourceP270L8022S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8022S10O0 p w inside
  · subst k
    have same : P270L8022S13O0.box = b := Option.some.inj (sourceP270L8022S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8022S13O0 p w inside
  · subst k
    have same : P270L8027S0O0.box = b := Option.some.inj (sourceP270L8027S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8027S0O0 p w inside
  · subst k
    have same : P270L8027S1O0.box = b := Option.some.inj (sourceP270L8027S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8027S1O0 p w inside
  · subst k
    have same : P270L8027S4O0.box = b := Option.some.inj (sourceP270L8027S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8027S4O0 p w inside
  · subst k
    have same : P270L8029S6O0.box = b := Option.some.inj (sourceP270L8029S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8029S6O0 p w inside
  · subst k
    have same : P270L8032S0O0.box = b := Option.some.inj (sourceP270L8032S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8032S0O0 p w inside
  · subst k
    have same : P270L8032S1O0.box = b := Option.some.inj (sourceP270L8032S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8032S1O0 p w inside
  · subst k
    have same : P270L8043S1O0.box = b := Option.some.inj (sourceP270L8043S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S1O0 p w inside
  · subst k
    have same : P270L8043S5O0.box = b := Option.some.inj (sourceP270L8043S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S5O0 p w inside
  · subst k
    have same : P270L8043S9O0.box = b := Option.some.inj (sourceP270L8043S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S9O0 p w inside
  · subst k
    have same : P270L8043S10O0.box = b := Option.some.inj (sourceP270L8043S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S10O0 p w inside
  · subst k
    have same : P270L8043S11O0.box = b := Option.some.inj (sourceP270L8043S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S11O0 p w inside
  · subst k
    have same : P270L8043S13O0.box = b := Option.some.inj (sourceP270L8043S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0021.rowP270L8043S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0021
