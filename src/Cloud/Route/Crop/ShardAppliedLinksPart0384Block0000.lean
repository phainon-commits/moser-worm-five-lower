import Cloud.Route.Crop.AppliedLinksPart0384Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0384Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((384,62,0,0),P384L62S0O0.box),((384,62,1,0),P384L62S1O0.box),((384,664,1,0),P384L664S1O0.box),((384,664,2,0),P384L664S2O0.box),((384,664,3,0),P384L664S3O0.box),((384,664,4,0),P384L664S4O0.box),((384,664,5,0),P384L664S5O0.box),((384,664,6,0),P384L664S6O0.box),((384,664,7,0),P384L664S7O0.box),((384,664,8,0),P384L664S8O0.box),((384,664,9,0),P384L664S9O0.box),((384,664,10,0),P384L664S10O0.box),((384,664,11,0),P384L664S11O0.box),((384,964,0,0),P384L964S0O0.box),((384,964,1,0),P384L964S1O0.box),((384,988,0,0),P384L988S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP384L62S0O0 : source (384,62,0,0) = some P384L62S0O0.box := by decide +kernel
theorem sourceP384L62S1O0 : source (384,62,1,0) = some P384L62S1O0.box := by decide +kernel
theorem sourceP384L664S1O0 : source (384,664,1,0) = some P384L664S1O0.box := by decide +kernel
theorem sourceP384L664S2O0 : source (384,664,2,0) = some P384L664S2O0.box := by decide +kernel
theorem sourceP384L664S3O0 : source (384,664,3,0) = some P384L664S3O0.box := by decide +kernel
theorem sourceP384L664S4O0 : source (384,664,4,0) = some P384L664S4O0.box := by decide +kernel
theorem sourceP384L664S5O0 : source (384,664,5,0) = some P384L664S5O0.box := by decide +kernel
theorem sourceP384L664S6O0 : source (384,664,6,0) = some P384L664S6O0.box := by decide +kernel
theorem sourceP384L664S7O0 : source (384,664,7,0) = some P384L664S7O0.box := by decide +kernel
theorem sourceP384L664S8O0 : source (384,664,8,0) = some P384L664S8O0.box := by decide +kernel
theorem sourceP384L664S9O0 : source (384,664,9,0) = some P384L664S9O0.box := by decide +kernel
theorem sourceP384L664S10O0 : source (384,664,10,0) = some P384L664S10O0.box := by decide +kernel
theorem sourceP384L664S11O0 : source (384,664,11,0) = some P384L664S11O0.box := by decide +kernel
theorem sourceP384L964S0O0 : source (384,964,0,0) = some P384L964S0O0.box := by decide +kernel
theorem sourceP384L964S1O0 : source (384,964,1,0) = some P384L964S1O0.box := by decide +kernel
theorem sourceP384L988S0O0 : source (384,988,0,0) = some P384L988S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (384,62,0,0) ∨ k = (384,62,1,0) ∨ k = (384,664,1,0) ∨ k = (384,664,2,0) ∨ k = (384,664,3,0) ∨ k = (384,664,4,0) ∨ k = (384,664,5,0) ∨ k = (384,664,6,0) ∨ k = (384,664,7,0) ∨ k = (384,664,8,0) ∨ k = (384,664,9,0) ∨ k = (384,664,10,0) ∨ k = (384,664,11,0) ∨ k = (384,964,0,0) ∨ k = (384,964,1,0) ∨ k = (384,988,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0384.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P384L62S0O0.box = b := Option.some.inj (sourceP384L62S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L62S0O0 p w inside
  · subst k
    have same : P384L62S1O0.box = b := Option.some.inj (sourceP384L62S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L62S1O0 p w inside
  · subst k
    have same : P384L664S1O0.box = b := Option.some.inj (sourceP384L664S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S1O0 p w inside
  · subst k
    have same : P384L664S2O0.box = b := Option.some.inj (sourceP384L664S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S2O0 p w inside
  · subst k
    have same : P384L664S3O0.box = b := Option.some.inj (sourceP384L664S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S3O0 p w inside
  · subst k
    have same : P384L664S4O0.box = b := Option.some.inj (sourceP384L664S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S4O0 p w inside
  · subst k
    have same : P384L664S5O0.box = b := Option.some.inj (sourceP384L664S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S5O0 p w inside
  · subst k
    have same : P384L664S6O0.box = b := Option.some.inj (sourceP384L664S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S6O0 p w inside
  · subst k
    have same : P384L664S7O0.box = b := Option.some.inj (sourceP384L664S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S7O0 p w inside
  · subst k
    have same : P384L664S8O0.box = b := Option.some.inj (sourceP384L664S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S8O0 p w inside
  · subst k
    have same : P384L664S9O0.box = b := Option.some.inj (sourceP384L664S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S9O0 p w inside
  · subst k
    have same : P384L664S10O0.box = b := Option.some.inj (sourceP384L664S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S10O0 p w inside
  · subst k
    have same : P384L664S11O0.box = b := Option.some.inj (sourceP384L664S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L664S11O0 p w inside
  · subst k
    have same : P384L964S0O0.box = b := Option.some.inj (sourceP384L964S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L964S0O0 p w inside
  · subst k
    have same : P384L964S1O0.box = b := Option.some.inj (sourceP384L964S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L964S1O0 p w inside
  · subst k
    have same : P384L988S0O0.box = b := Option.some.inj (sourceP384L988S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0384Block0000.rowP384L988S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0384Block0000
