import Cloud.Route.Crop.AppliedLinksPart0723Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0723Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((723,275,1,0),P723L275S1O0.box),((723,275,2,0),P723L275S2O0.box),((723,326,0,0),P723L326S0O0.box),((723,459,0,0),P723L459S0O0.box),((723,459,1,0),P723L459S1O0.box),((723,459,2,0),P723L459S2O0.box),((723,616,0,0),P723L616S0O0.box),((723,616,1,0),P723L616S1O0.box),((723,616,2,0),P723L616S2O0.box),((723,616,3,0),P723L616S3O0.box),((723,616,4,0),P723L616S4O0.box),((723,616,5,0),P723L616S5O0.box),((723,616,6,0),P723L616S6O0.box),((723,616,7,0),P723L616S7O0.box),((723,712,1,0),P723L712S1O0.box),((723,712,4,0),P723L712S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP723L275S1O0 : source (723,275,1,0) = some P723L275S1O0.box := by decide +kernel
theorem sourceP723L275S2O0 : source (723,275,2,0) = some P723L275S2O0.box := by decide +kernel
theorem sourceP723L326S0O0 : source (723,326,0,0) = some P723L326S0O0.box := by decide +kernel
theorem sourceP723L459S0O0 : source (723,459,0,0) = some P723L459S0O0.box := by decide +kernel
theorem sourceP723L459S1O0 : source (723,459,1,0) = some P723L459S1O0.box := by decide +kernel
theorem sourceP723L459S2O0 : source (723,459,2,0) = some P723L459S2O0.box := by decide +kernel
theorem sourceP723L616S0O0 : source (723,616,0,0) = some P723L616S0O0.box := by decide +kernel
theorem sourceP723L616S1O0 : source (723,616,1,0) = some P723L616S1O0.box := by decide +kernel
theorem sourceP723L616S2O0 : source (723,616,2,0) = some P723L616S2O0.box := by decide +kernel
theorem sourceP723L616S3O0 : source (723,616,3,0) = some P723L616S3O0.box := by decide +kernel
theorem sourceP723L616S4O0 : source (723,616,4,0) = some P723L616S4O0.box := by decide +kernel
theorem sourceP723L616S5O0 : source (723,616,5,0) = some P723L616S5O0.box := by decide +kernel
theorem sourceP723L616S6O0 : source (723,616,6,0) = some P723L616S6O0.box := by decide +kernel
theorem sourceP723L616S7O0 : source (723,616,7,0) = some P723L616S7O0.box := by decide +kernel
theorem sourceP723L712S1O0 : source (723,712,1,0) = some P723L712S1O0.box := by decide +kernel
theorem sourceP723L712S4O0 : source (723,712,4,0) = some P723L712S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (723,275,1,0) ∨ k = (723,275,2,0) ∨ k = (723,326,0,0) ∨ k = (723,459,0,0) ∨ k = (723,459,1,0) ∨ k = (723,459,2,0) ∨ k = (723,616,0,0) ∨ k = (723,616,1,0) ∨ k = (723,616,2,0) ∨ k = (723,616,3,0) ∨ k = (723,616,4,0) ∨ k = (723,616,5,0) ∨ k = (723,616,6,0) ∨ k = (723,616,7,0) ∨ k = (723,712,1,0) ∨ k = (723,712,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0723.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P723L275S1O0.box = b := Option.some.inj (sourceP723L275S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L275S1O0 p w inside
  · subst k
    have same : P723L275S2O0.box = b := Option.some.inj (sourceP723L275S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L275S2O0 p w inside
  · subst k
    have same : P723L326S0O0.box = b := Option.some.inj (sourceP723L326S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L326S0O0 p w inside
  · subst k
    have same : P723L459S0O0.box = b := Option.some.inj (sourceP723L459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L459S0O0 p w inside
  · subst k
    have same : P723L459S1O0.box = b := Option.some.inj (sourceP723L459S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L459S1O0 p w inside
  · subst k
    have same : P723L459S2O0.box = b := Option.some.inj (sourceP723L459S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L459S2O0 p w inside
  · subst k
    have same : P723L616S0O0.box = b := Option.some.inj (sourceP723L616S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S0O0 p w inside
  · subst k
    have same : P723L616S1O0.box = b := Option.some.inj (sourceP723L616S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S1O0 p w inside
  · subst k
    have same : P723L616S2O0.box = b := Option.some.inj (sourceP723L616S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S2O0 p w inside
  · subst k
    have same : P723L616S3O0.box = b := Option.some.inj (sourceP723L616S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S3O0 p w inside
  · subst k
    have same : P723L616S4O0.box = b := Option.some.inj (sourceP723L616S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S4O0 p w inside
  · subst k
    have same : P723L616S5O0.box = b := Option.some.inj (sourceP723L616S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S5O0 p w inside
  · subst k
    have same : P723L616S6O0.box = b := Option.some.inj (sourceP723L616S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S6O0 p w inside
  · subst k
    have same : P723L616S7O0.box = b := Option.some.inj (sourceP723L616S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L616S7O0 p w inside
  · subst k
    have same : P723L712S1O0.box = b := Option.some.inj (sourceP723L712S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L712S1O0 p w inside
  · subst k
    have same : P723L712S4O0.box = b := Option.some.inj (sourceP723L712S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0723Block0000.rowP723L712S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0723Block0000
