import Cloud.Route.Crop.AppliedLinksPart0225Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((225,474,1,0),P225L474S1O0.box),((225,474,2,0),P225L474S2O0.box),((225,474,3,0),P225L474S3O0.box),((225,474,8,0),P225L474S8O0.box),((225,474,9,0),P225L474S9O0.box),((225,482,0,0),P225L482S0O0.box),((225,482,1,0),P225L482S1O0.box),((225,482,2,0),P225L482S2O0.box),((225,482,3,0),P225L482S3O0.box),((225,674,1,0),P225L674S1O0.box),((225,674,4,0),P225L674S4O0.box),((225,674,5,0),P225L674S5O0.box),((225,674,7,0),P225L674S7O0.box),((225,1031,2,0),P225L1031S2O0.box),((225,1031,3,0),P225L1031S3O0.box),((225,1031,4,0),P225L1031S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP225L474S1O0 : source (225,474,1,0) = some P225L474S1O0.box := by decide +kernel
theorem sourceP225L474S2O0 : source (225,474,2,0) = some P225L474S2O0.box := by decide +kernel
theorem sourceP225L474S3O0 : source (225,474,3,0) = some P225L474S3O0.box := by decide +kernel
theorem sourceP225L474S8O0 : source (225,474,8,0) = some P225L474S8O0.box := by decide +kernel
theorem sourceP225L474S9O0 : source (225,474,9,0) = some P225L474S9O0.box := by decide +kernel
theorem sourceP225L482S0O0 : source (225,482,0,0) = some P225L482S0O0.box := by decide +kernel
theorem sourceP225L482S1O0 : source (225,482,1,0) = some P225L482S1O0.box := by decide +kernel
theorem sourceP225L482S2O0 : source (225,482,2,0) = some P225L482S2O0.box := by decide +kernel
theorem sourceP225L482S3O0 : source (225,482,3,0) = some P225L482S3O0.box := by decide +kernel
theorem sourceP225L674S1O0 : source (225,674,1,0) = some P225L674S1O0.box := by decide +kernel
theorem sourceP225L674S4O0 : source (225,674,4,0) = some P225L674S4O0.box := by decide +kernel
theorem sourceP225L674S5O0 : source (225,674,5,0) = some P225L674S5O0.box := by decide +kernel
theorem sourceP225L674S7O0 : source (225,674,7,0) = some P225L674S7O0.box := by decide +kernel
theorem sourceP225L1031S2O0 : source (225,1031,2,0) = some P225L1031S2O0.box := by decide +kernel
theorem sourceP225L1031S3O0 : source (225,1031,3,0) = some P225L1031S3O0.box := by decide +kernel
theorem sourceP225L1031S4O0 : source (225,1031,4,0) = some P225L1031S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (225,474,1,0) ∨ k = (225,474,2,0) ∨ k = (225,474,3,0) ∨ k = (225,474,8,0) ∨ k = (225,474,9,0) ∨ k = (225,482,0,0) ∨ k = (225,482,1,0) ∨ k = (225,482,2,0) ∨ k = (225,482,3,0) ∨ k = (225,674,1,0) ∨ k = (225,674,4,0) ∨ k = (225,674,5,0) ∨ k = (225,674,7,0) ∨ k = (225,1031,2,0) ∨ k = (225,1031,3,0) ∨ k = (225,1031,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0225.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P225L474S1O0.box = b := Option.some.inj (sourceP225L474S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L474S1O0 p w inside
  · subst k
    have same : P225L474S2O0.box = b := Option.some.inj (sourceP225L474S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L474S2O0 p w inside
  · subst k
    have same : P225L474S3O0.box = b := Option.some.inj (sourceP225L474S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L474S3O0 p w inside
  · subst k
    have same : P225L474S8O0.box = b := Option.some.inj (sourceP225L474S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L474S8O0 p w inside
  · subst k
    have same : P225L474S9O0.box = b := Option.some.inj (sourceP225L474S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L474S9O0 p w inside
  · subst k
    have same : P225L482S0O0.box = b := Option.some.inj (sourceP225L482S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L482S0O0 p w inside
  · subst k
    have same : P225L482S1O0.box = b := Option.some.inj (sourceP225L482S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L482S1O0 p w inside
  · subst k
    have same : P225L482S2O0.box = b := Option.some.inj (sourceP225L482S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L482S2O0 p w inside
  · subst k
    have same : P225L482S3O0.box = b := Option.some.inj (sourceP225L482S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L482S3O0 p w inside
  · subst k
    have same : P225L674S1O0.box = b := Option.some.inj (sourceP225L674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L674S1O0 p w inside
  · subst k
    have same : P225L674S4O0.box = b := Option.some.inj (sourceP225L674S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L674S4O0 p w inside
  · subst k
    have same : P225L674S5O0.box = b := Option.some.inj (sourceP225L674S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L674S5O0 p w inside
  · subst k
    have same : P225L674S7O0.box = b := Option.some.inj (sourceP225L674S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L674S7O0 p w inside
  · subst k
    have same : P225L1031S2O0.box = b := Option.some.inj (sourceP225L1031S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L1031S2O0 p w inside
  · subst k
    have same : P225L1031S3O0.box = b := Option.some.inj (sourceP225L1031S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L1031S3O0 p w inside
  · subst k
    have same : P225L1031S4O0.box = b := Option.some.inj (sourceP225L1031S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0225Block0005.rowP225L1031S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0225Block0005
