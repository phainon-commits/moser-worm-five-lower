import Cloud.Route.Crop.AppliedLinksPart0270Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7844,1,0),P270L7844S1O0.box),((270,7844,2,0),P270L7844S2O0.box),((270,7844,12,0),P270L7844S12O0.box),((270,7844,13,0),P270L7844S13O0.box),((270,7844,18,0),P270L7844S18O0.box),((270,7846,0,0),P270L7846S0O0.box),((270,7846,1,0),P270L7846S1O0.box),((270,7846,2,0),P270L7846S2O0.box),((270,7846,3,0),P270L7846S3O0.box),((270,7846,5,0),P270L7846S5O0.box),((270,7846,7,0),P270L7846S7O0.box),((270,7846,8,0),P270L7846S8O0.box),((270,7846,9,0),P270L7846S9O0.box),((270,7846,10,0),P270L7846S10O0.box),((270,7846,11,0),P270L7846S11O0.box),((270,7846,13,0),P270L7846S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7844S1O0 : source (270,7844,1,0) = some P270L7844S1O0.box := by decide +kernel
theorem sourceP270L7844S2O0 : source (270,7844,2,0) = some P270L7844S2O0.box := by decide +kernel
theorem sourceP270L7844S12O0 : source (270,7844,12,0) = some P270L7844S12O0.box := by decide +kernel
theorem sourceP270L7844S13O0 : source (270,7844,13,0) = some P270L7844S13O0.box := by decide +kernel
theorem sourceP270L7844S18O0 : source (270,7844,18,0) = some P270L7844S18O0.box := by decide +kernel
theorem sourceP270L7846S0O0 : source (270,7846,0,0) = some P270L7846S0O0.box := by decide +kernel
theorem sourceP270L7846S1O0 : source (270,7846,1,0) = some P270L7846S1O0.box := by decide +kernel
theorem sourceP270L7846S2O0 : source (270,7846,2,0) = some P270L7846S2O0.box := by decide +kernel
theorem sourceP270L7846S3O0 : source (270,7846,3,0) = some P270L7846S3O0.box := by decide +kernel
theorem sourceP270L7846S5O0 : source (270,7846,5,0) = some P270L7846S5O0.box := by decide +kernel
theorem sourceP270L7846S7O0 : source (270,7846,7,0) = some P270L7846S7O0.box := by decide +kernel
theorem sourceP270L7846S8O0 : source (270,7846,8,0) = some P270L7846S8O0.box := by decide +kernel
theorem sourceP270L7846S9O0 : source (270,7846,9,0) = some P270L7846S9O0.box := by decide +kernel
theorem sourceP270L7846S10O0 : source (270,7846,10,0) = some P270L7846S10O0.box := by decide +kernel
theorem sourceP270L7846S11O0 : source (270,7846,11,0) = some P270L7846S11O0.box := by decide +kernel
theorem sourceP270L7846S13O0 : source (270,7846,13,0) = some P270L7846S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7844,1,0) ∨ k = (270,7844,2,0) ∨ k = (270,7844,12,0) ∨ k = (270,7844,13,0) ∨ k = (270,7844,18,0) ∨ k = (270,7846,0,0) ∨ k = (270,7846,1,0) ∨ k = (270,7846,2,0) ∨ k = (270,7846,3,0) ∨ k = (270,7846,5,0) ∨ k = (270,7846,7,0) ∨ k = (270,7846,8,0) ∨ k = (270,7846,9,0) ∨ k = (270,7846,10,0) ∨ k = (270,7846,11,0) ∨ k = (270,7846,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7844S1O0.box = b := Option.some.inj (sourceP270L7844S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7844S1O0 p w inside
  · subst k
    have same : P270L7844S2O0.box = b := Option.some.inj (sourceP270L7844S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7844S2O0 p w inside
  · subst k
    have same : P270L7844S12O0.box = b := Option.some.inj (sourceP270L7844S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7844S12O0 p w inside
  · subst k
    have same : P270L7844S13O0.box = b := Option.some.inj (sourceP270L7844S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7844S13O0 p w inside
  · subst k
    have same : P270L7844S18O0.box = b := Option.some.inj (sourceP270L7844S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7844S18O0 p w inside
  · subst k
    have same : P270L7846S0O0.box = b := Option.some.inj (sourceP270L7846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S0O0 p w inside
  · subst k
    have same : P270L7846S1O0.box = b := Option.some.inj (sourceP270L7846S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S1O0 p w inside
  · subst k
    have same : P270L7846S2O0.box = b := Option.some.inj (sourceP270L7846S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S2O0 p w inside
  · subst k
    have same : P270L7846S3O0.box = b := Option.some.inj (sourceP270L7846S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S3O0 p w inside
  · subst k
    have same : P270L7846S5O0.box = b := Option.some.inj (sourceP270L7846S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S5O0 p w inside
  · subst k
    have same : P270L7846S7O0.box = b := Option.some.inj (sourceP270L7846S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S7O0 p w inside
  · subst k
    have same : P270L7846S8O0.box = b := Option.some.inj (sourceP270L7846S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S8O0 p w inside
  · subst k
    have same : P270L7846S9O0.box = b := Option.some.inj (sourceP270L7846S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S9O0 p w inside
  · subst k
    have same : P270L7846S10O0.box = b := Option.some.inj (sourceP270L7846S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S10O0 p w inside
  · subst k
    have same : P270L7846S11O0.box = b := Option.some.inj (sourceP270L7846S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S11O0 p w inside
  · subst k
    have same : P270L7846S13O0.box = b := Option.some.inj (sourceP270L7846S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0012.rowP270L7846S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0012
