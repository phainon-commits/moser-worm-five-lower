import Cloud.Route.Crop.AppliedLinksPart0225Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((225,226,2,0),P225L226S2O0.box),((225,226,3,0),P225L226S3O0.box),((225,226,4,0),P225L226S4O0.box),((225,226,5,0),P225L226S5O0.box),((225,226,6,0),P225L226S6O0.box),((225,226,9,0),P225L226S9O0.box),((225,232,0,0),P225L232S0O0.box),((225,240,0,0),P225L240S0O0.box),((225,240,1,0),P225L240S1O0.box),((225,240,4,0),P225L240S4O0.box),((225,240,6,0),P225L240S6O0.box),((225,248,0,0),P225L248S0O0.box),((225,248,1,0),P225L248S1O0.box),((225,251,0,0),P225L251S0O0.box),((225,251,1,0),P225L251S1O0.box),((225,251,3,0),P225L251S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP225L226S2O0 : source (225,226,2,0) = some P225L226S2O0.box := by decide +kernel
theorem sourceP225L226S3O0 : source (225,226,3,0) = some P225L226S3O0.box := by decide +kernel
theorem sourceP225L226S4O0 : source (225,226,4,0) = some P225L226S4O0.box := by decide +kernel
theorem sourceP225L226S5O0 : source (225,226,5,0) = some P225L226S5O0.box := by decide +kernel
theorem sourceP225L226S6O0 : source (225,226,6,0) = some P225L226S6O0.box := by decide +kernel
theorem sourceP225L226S9O0 : source (225,226,9,0) = some P225L226S9O0.box := by decide +kernel
theorem sourceP225L232S0O0 : source (225,232,0,0) = some P225L232S0O0.box := by decide +kernel
theorem sourceP225L240S0O0 : source (225,240,0,0) = some P225L240S0O0.box := by decide +kernel
theorem sourceP225L240S1O0 : source (225,240,1,0) = some P225L240S1O0.box := by decide +kernel
theorem sourceP225L240S4O0 : source (225,240,4,0) = some P225L240S4O0.box := by decide +kernel
theorem sourceP225L240S6O0 : source (225,240,6,0) = some P225L240S6O0.box := by decide +kernel
theorem sourceP225L248S0O0 : source (225,248,0,0) = some P225L248S0O0.box := by decide +kernel
theorem sourceP225L248S1O0 : source (225,248,1,0) = some P225L248S1O0.box := by decide +kernel
theorem sourceP225L251S0O0 : source (225,251,0,0) = some P225L251S0O0.box := by decide +kernel
theorem sourceP225L251S1O0 : source (225,251,1,0) = some P225L251S1O0.box := by decide +kernel
theorem sourceP225L251S3O0 : source (225,251,3,0) = some P225L251S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (225,226,2,0) ∨ k = (225,226,3,0) ∨ k = (225,226,4,0) ∨ k = (225,226,5,0) ∨ k = (225,226,6,0) ∨ k = (225,226,9,0) ∨ k = (225,232,0,0) ∨ k = (225,240,0,0) ∨ k = (225,240,1,0) ∨ k = (225,240,4,0) ∨ k = (225,240,6,0) ∨ k = (225,248,0,0) ∨ k = (225,248,1,0) ∨ k = (225,251,0,0) ∨ k = (225,251,1,0) ∨ k = (225,251,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0225.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P225L226S2O0.box = b := Option.some.inj (sourceP225L226S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S2O0 p w inside
  · subst k
    have same : P225L226S3O0.box = b := Option.some.inj (sourceP225L226S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S3O0 p w inside
  · subst k
    have same : P225L226S4O0.box = b := Option.some.inj (sourceP225L226S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S4O0 p w inside
  · subst k
    have same : P225L226S5O0.box = b := Option.some.inj (sourceP225L226S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S5O0 p w inside
  · subst k
    have same : P225L226S6O0.box = b := Option.some.inj (sourceP225L226S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S6O0 p w inside
  · subst k
    have same : P225L226S9O0.box = b := Option.some.inj (sourceP225L226S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L226S9O0 p w inside
  · subst k
    have same : P225L232S0O0.box = b := Option.some.inj (sourceP225L232S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L232S0O0 p w inside
  · subst k
    have same : P225L240S0O0.box = b := Option.some.inj (sourceP225L240S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L240S0O0 p w inside
  · subst k
    have same : P225L240S1O0.box = b := Option.some.inj (sourceP225L240S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L240S1O0 p w inside
  · subst k
    have same : P225L240S4O0.box = b := Option.some.inj (sourceP225L240S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L240S4O0 p w inside
  · subst k
    have same : P225L240S6O0.box = b := Option.some.inj (sourceP225L240S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L240S6O0 p w inside
  · subst k
    have same : P225L248S0O0.box = b := Option.some.inj (sourceP225L248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L248S0O0 p w inside
  · subst k
    have same : P225L248S1O0.box = b := Option.some.inj (sourceP225L248S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L248S1O0 p w inside
  · subst k
    have same : P225L251S0O0.box = b := Option.some.inj (sourceP225L251S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L251S0O0 p w inside
  · subst k
    have same : P225L251S1O0.box = b := Option.some.inj (sourceP225L251S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L251S1O0 p w inside
  · subst k
    have same : P225L251S3O0.box = b := Option.some.inj (sourceP225L251S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0001.rowP225L251S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0001
