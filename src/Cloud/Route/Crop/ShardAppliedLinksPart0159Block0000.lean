import Cloud.Route.Crop.AppliedLinksPart0159Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((159,275,0,0),P159L275S0O0.box),((159,275,1,0),P159L275S1O0.box),((159,275,2,0),P159L275S2O0.box),((159,275,3,0),P159L275S3O0.box),((159,275,4,0),P159L275S4O0.box),((159,275,5,0),P159L275S5O0.box),((159,275,6,0),P159L275S6O0.box),((159,275,7,0),P159L275S7O0.box),((159,275,8,0),P159L275S8O0.box),((159,275,9,0),P159L275S9O0.box),((159,275,10,0),P159L275S10O0.box),((159,275,11,0),P159L275S11O0.box),((159,439,0,0),P159L439S0O0.box),((159,439,2,0),P159L439S2O0.box),((159,439,3,0),P159L439S3O0.box),((159,738,0,0),P159L738S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP159L275S0O0 : source (159,275,0,0) = some P159L275S0O0.box := by decide +kernel
theorem sourceP159L275S1O0 : source (159,275,1,0) = some P159L275S1O0.box := by decide +kernel
theorem sourceP159L275S2O0 : source (159,275,2,0) = some P159L275S2O0.box := by decide +kernel
theorem sourceP159L275S3O0 : source (159,275,3,0) = some P159L275S3O0.box := by decide +kernel
theorem sourceP159L275S4O0 : source (159,275,4,0) = some P159L275S4O0.box := by decide +kernel
theorem sourceP159L275S5O0 : source (159,275,5,0) = some P159L275S5O0.box := by decide +kernel
theorem sourceP159L275S6O0 : source (159,275,6,0) = some P159L275S6O0.box := by decide +kernel
theorem sourceP159L275S7O0 : source (159,275,7,0) = some P159L275S7O0.box := by decide +kernel
theorem sourceP159L275S8O0 : source (159,275,8,0) = some P159L275S8O0.box := by decide +kernel
theorem sourceP159L275S9O0 : source (159,275,9,0) = some P159L275S9O0.box := by decide +kernel
theorem sourceP159L275S10O0 : source (159,275,10,0) = some P159L275S10O0.box := by decide +kernel
theorem sourceP159L275S11O0 : source (159,275,11,0) = some P159L275S11O0.box := by decide +kernel
theorem sourceP159L439S0O0 : source (159,439,0,0) = some P159L439S0O0.box := by decide +kernel
theorem sourceP159L439S2O0 : source (159,439,2,0) = some P159L439S2O0.box := by decide +kernel
theorem sourceP159L439S3O0 : source (159,439,3,0) = some P159L439S3O0.box := by decide +kernel
theorem sourceP159L738S0O0 : source (159,738,0,0) = some P159L738S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (159,275,0,0) ∨ k = (159,275,1,0) ∨ k = (159,275,2,0) ∨ k = (159,275,3,0) ∨ k = (159,275,4,0) ∨ k = (159,275,5,0) ∨ k = (159,275,6,0) ∨ k = (159,275,7,0) ∨ k = (159,275,8,0) ∨ k = (159,275,9,0) ∨ k = (159,275,10,0) ∨ k = (159,275,11,0) ∨ k = (159,439,0,0) ∨ k = (159,439,2,0) ∨ k = (159,439,3,0) ∨ k = (159,738,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0159.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P159L275S0O0.box = b := Option.some.inj (sourceP159L275S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S0O0 p w inside
  · subst k
    have same : P159L275S1O0.box = b := Option.some.inj (sourceP159L275S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S1O0 p w inside
  · subst k
    have same : P159L275S2O0.box = b := Option.some.inj (sourceP159L275S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S2O0 p w inside
  · subst k
    have same : P159L275S3O0.box = b := Option.some.inj (sourceP159L275S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S3O0 p w inside
  · subst k
    have same : P159L275S4O0.box = b := Option.some.inj (sourceP159L275S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S4O0 p w inside
  · subst k
    have same : P159L275S5O0.box = b := Option.some.inj (sourceP159L275S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S5O0 p w inside
  · subst k
    have same : P159L275S6O0.box = b := Option.some.inj (sourceP159L275S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S6O0 p w inside
  · subst k
    have same : P159L275S7O0.box = b := Option.some.inj (sourceP159L275S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S7O0 p w inside
  · subst k
    have same : P159L275S8O0.box = b := Option.some.inj (sourceP159L275S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S8O0 p w inside
  · subst k
    have same : P159L275S9O0.box = b := Option.some.inj (sourceP159L275S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S9O0 p w inside
  · subst k
    have same : P159L275S10O0.box = b := Option.some.inj (sourceP159L275S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S10O0 p w inside
  · subst k
    have same : P159L275S11O0.box = b := Option.some.inj (sourceP159L275S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L275S11O0 p w inside
  · subst k
    have same : P159L439S0O0.box = b := Option.some.inj (sourceP159L439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L439S0O0 p w inside
  · subst k
    have same : P159L439S2O0.box = b := Option.some.inj (sourceP159L439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L439S2O0 p w inside
  · subst k
    have same : P159L439S3O0.box = b := Option.some.inj (sourceP159L439S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L439S3O0 p w inside
  · subst k
    have same : P159L738S0O0.box = b := Option.some.inj (sourceP159L738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0000.rowP159L738S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0000
