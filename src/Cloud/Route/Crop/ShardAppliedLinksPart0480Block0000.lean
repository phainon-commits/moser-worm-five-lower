import Cloud.Route.Crop.AppliedLinksPart0480Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0480Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((480,34,2,0),P480L34S2O0.box),((480,34,3,0),P480L34S3O0.box),((480,34,4,0),P480L34S4O0.box),((480,34,5,0),P480L34S5O0.box),((480,36,0,0),P480L36S0O0.box),((480,36,4,0),P480L36S4O0.box),((480,36,5,0),P480L36S5O0.box),((480,36,6,0),P480L36S6O0.box),((480,36,7,0),P480L36S7O0.box),((480,36,8,0),P480L36S8O0.box),((480,36,9,0),P480L36S9O0.box),((480,52,0,0),P480L52S0O0.box),((480,52,2,0),P480L52S2O0.box),((480,52,4,0),P480L52S4O0.box),((480,52,5,0),P480L52S5O0.box),((480,52,6,0),P480L52S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP480L34S2O0 : source (480,34,2,0) = some P480L34S2O0.box := by decide +kernel
theorem sourceP480L34S3O0 : source (480,34,3,0) = some P480L34S3O0.box := by decide +kernel
theorem sourceP480L34S4O0 : source (480,34,4,0) = some P480L34S4O0.box := by decide +kernel
theorem sourceP480L34S5O0 : source (480,34,5,0) = some P480L34S5O0.box := by decide +kernel
theorem sourceP480L36S0O0 : source (480,36,0,0) = some P480L36S0O0.box := by decide +kernel
theorem sourceP480L36S4O0 : source (480,36,4,0) = some P480L36S4O0.box := by decide +kernel
theorem sourceP480L36S5O0 : source (480,36,5,0) = some P480L36S5O0.box := by decide +kernel
theorem sourceP480L36S6O0 : source (480,36,6,0) = some P480L36S6O0.box := by decide +kernel
theorem sourceP480L36S7O0 : source (480,36,7,0) = some P480L36S7O0.box := by decide +kernel
theorem sourceP480L36S8O0 : source (480,36,8,0) = some P480L36S8O0.box := by decide +kernel
theorem sourceP480L36S9O0 : source (480,36,9,0) = some P480L36S9O0.box := by decide +kernel
theorem sourceP480L52S0O0 : source (480,52,0,0) = some P480L52S0O0.box := by decide +kernel
theorem sourceP480L52S2O0 : source (480,52,2,0) = some P480L52S2O0.box := by decide +kernel
theorem sourceP480L52S4O0 : source (480,52,4,0) = some P480L52S4O0.box := by decide +kernel
theorem sourceP480L52S5O0 : source (480,52,5,0) = some P480L52S5O0.box := by decide +kernel
theorem sourceP480L52S6O0 : source (480,52,6,0) = some P480L52S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (480,34,2,0) ∨ k = (480,34,3,0) ∨ k = (480,34,4,0) ∨ k = (480,34,5,0) ∨ k = (480,36,0,0) ∨ k = (480,36,4,0) ∨ k = (480,36,5,0) ∨ k = (480,36,6,0) ∨ k = (480,36,7,0) ∨ k = (480,36,8,0) ∨ k = (480,36,9,0) ∨ k = (480,52,0,0) ∨ k = (480,52,2,0) ∨ k = (480,52,4,0) ∨ k = (480,52,5,0) ∨ k = (480,52,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0480.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P480L34S2O0.box = b := Option.some.inj (sourceP480L34S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L34S2O0 p w inside
  · subst k
    have same : P480L34S3O0.box = b := Option.some.inj (sourceP480L34S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L34S3O0 p w inside
  · subst k
    have same : P480L34S4O0.box = b := Option.some.inj (sourceP480L34S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L34S4O0 p w inside
  · subst k
    have same : P480L34S5O0.box = b := Option.some.inj (sourceP480L34S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L34S5O0 p w inside
  · subst k
    have same : P480L36S0O0.box = b := Option.some.inj (sourceP480L36S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S0O0 p w inside
  · subst k
    have same : P480L36S4O0.box = b := Option.some.inj (sourceP480L36S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S4O0 p w inside
  · subst k
    have same : P480L36S5O0.box = b := Option.some.inj (sourceP480L36S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S5O0 p w inside
  · subst k
    have same : P480L36S6O0.box = b := Option.some.inj (sourceP480L36S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S6O0 p w inside
  · subst k
    have same : P480L36S7O0.box = b := Option.some.inj (sourceP480L36S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S7O0 p w inside
  · subst k
    have same : P480L36S8O0.box = b := Option.some.inj (sourceP480L36S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S8O0 p w inside
  · subst k
    have same : P480L36S9O0.box = b := Option.some.inj (sourceP480L36S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L36S9O0 p w inside
  · subst k
    have same : P480L52S0O0.box = b := Option.some.inj (sourceP480L52S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L52S0O0 p w inside
  · subst k
    have same : P480L52S2O0.box = b := Option.some.inj (sourceP480L52S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L52S2O0 p w inside
  · subst k
    have same : P480L52S4O0.box = b := Option.some.inj (sourceP480L52S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L52S4O0 p w inside
  · subst k
    have same : P480L52S5O0.box = b := Option.some.inj (sourceP480L52S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L52S5O0 p w inside
  · subst k
    have same : P480L52S6O0.box = b := Option.some.inj (sourceP480L52S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0480Block0000.rowP480L52S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0480Block0000
