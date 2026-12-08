import Cloud.Route.Crop.AppliedLinksPart0270Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,10064,12,0),P270L10064S12O0.box),((270,10064,14,0),P270L10064S14O0.box),((270,10064,16,0),P270L10064S16O0.box),((270,10064,17,0),P270L10064S17O0.box),((270,10069,3,0),P270L10069S3O0.box),((270,10069,4,0),P270L10069S4O0.box),((270,10081,2,0),P270L10081S2O0.box),((270,10084,6,0),P270L10084S6O0.box),((270,10084,7,0),P270L10084S7O0.box),((270,10084,8,0),P270L10084S8O0.box),((270,10084,9,0),P270L10084S9O0.box),((270,10084,10,0),P270L10084S10O0.box),((270,10084,11,0),P270L10084S11O0.box),((270,10088,10,0),P270L10088S10O0.box),((270,10088,14,0),P270L10088S14O0.box),((270,10088,17,0),P270L10088S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L10064S12O0 : source (270,10064,12,0) = some P270L10064S12O0.box := by decide +kernel
theorem sourceP270L10064S14O0 : source (270,10064,14,0) = some P270L10064S14O0.box := by decide +kernel
theorem sourceP270L10064S16O0 : source (270,10064,16,0) = some P270L10064S16O0.box := by decide +kernel
theorem sourceP270L10064S17O0 : source (270,10064,17,0) = some P270L10064S17O0.box := by decide +kernel
theorem sourceP270L10069S3O0 : source (270,10069,3,0) = some P270L10069S3O0.box := by decide +kernel
theorem sourceP270L10069S4O0 : source (270,10069,4,0) = some P270L10069S4O0.box := by decide +kernel
theorem sourceP270L10081S2O0 : source (270,10081,2,0) = some P270L10081S2O0.box := by decide +kernel
theorem sourceP270L10084S6O0 : source (270,10084,6,0) = some P270L10084S6O0.box := by decide +kernel
theorem sourceP270L10084S7O0 : source (270,10084,7,0) = some P270L10084S7O0.box := by decide +kernel
theorem sourceP270L10084S8O0 : source (270,10084,8,0) = some P270L10084S8O0.box := by decide +kernel
theorem sourceP270L10084S9O0 : source (270,10084,9,0) = some P270L10084S9O0.box := by decide +kernel
theorem sourceP270L10084S10O0 : source (270,10084,10,0) = some P270L10084S10O0.box := by decide +kernel
theorem sourceP270L10084S11O0 : source (270,10084,11,0) = some P270L10084S11O0.box := by decide +kernel
theorem sourceP270L10088S10O0 : source (270,10088,10,0) = some P270L10088S10O0.box := by decide +kernel
theorem sourceP270L10088S14O0 : source (270,10088,14,0) = some P270L10088S14O0.box := by decide +kernel
theorem sourceP270L10088S17O0 : source (270,10088,17,0) = some P270L10088S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,10064,12,0) ∨ k = (270,10064,14,0) ∨ k = (270,10064,16,0) ∨ k = (270,10064,17,0) ∨ k = (270,10069,3,0) ∨ k = (270,10069,4,0) ∨ k = (270,10081,2,0) ∨ k = (270,10084,6,0) ∨ k = (270,10084,7,0) ∨ k = (270,10084,8,0) ∨ k = (270,10084,9,0) ∨ k = (270,10084,10,0) ∨ k = (270,10084,11,0) ∨ k = (270,10088,10,0) ∨ k = (270,10088,14,0) ∨ k = (270,10088,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L10064S12O0.box = b := Option.some.inj (sourceP270L10064S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10064S12O0 p w inside
  · subst k
    have same : P270L10064S14O0.box = b := Option.some.inj (sourceP270L10064S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10064S14O0 p w inside
  · subst k
    have same : P270L10064S16O0.box = b := Option.some.inj (sourceP270L10064S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10064S16O0 p w inside
  · subst k
    have same : P270L10064S17O0.box = b := Option.some.inj (sourceP270L10064S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10064S17O0 p w inside
  · subst k
    have same : P270L10069S3O0.box = b := Option.some.inj (sourceP270L10069S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10069S3O0 p w inside
  · subst k
    have same : P270L10069S4O0.box = b := Option.some.inj (sourceP270L10069S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10069S4O0 p w inside
  · subst k
    have same : P270L10081S2O0.box = b := Option.some.inj (sourceP270L10081S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10081S2O0 p w inside
  · subst k
    have same : P270L10084S6O0.box = b := Option.some.inj (sourceP270L10084S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S6O0 p w inside
  · subst k
    have same : P270L10084S7O0.box = b := Option.some.inj (sourceP270L10084S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S7O0 p w inside
  · subst k
    have same : P270L10084S8O0.box = b := Option.some.inj (sourceP270L10084S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S8O0 p w inside
  · subst k
    have same : P270L10084S9O0.box = b := Option.some.inj (sourceP270L10084S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S9O0 p w inside
  · subst k
    have same : P270L10084S10O0.box = b := Option.some.inj (sourceP270L10084S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S10O0 p w inside
  · subst k
    have same : P270L10084S11O0.box = b := Option.some.inj (sourceP270L10084S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10084S11O0 p w inside
  · subst k
    have same : P270L10088S10O0.box = b := Option.some.inj (sourceP270L10088S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10088S10O0 p w inside
  · subst k
    have same : P270L10088S14O0.box = b := Option.some.inj (sourceP270L10088S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10088S14O0 p w inside
  · subst k
    have same : P270L10088S17O0.box = b := Option.some.inj (sourceP270L10088S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0047.rowP270L10088S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0047
