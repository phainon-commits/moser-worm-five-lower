import Cloud.Route.Crop.AppliedLinksPart0113Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,952,3,0),P113L952S3O0.box),((113,953,0,0),P113L953S0O0.box),((113,960,1,0),P113L960S1O0.box),((113,960,4,0),P113L960S4O0.box),((113,960,6,0),P113L960S6O0.box),((113,977,8,0),P113L977S8O0.box),((113,980,4,0),P113L980S4O0.box),((113,1043,0,0),P113L1043S0O0.box),((113,1060,1,0),P113L1060S1O0.box),((113,1065,8,0),P113L1065S8O0.box),((113,1065,9,0),P113L1065S9O0.box),((113,1066,1,0),P113L1066S1O0.box),((113,1066,3,0),P113L1066S3O0.box),((113,1083,1,0),P113L1083S1O0.box),((113,1083,2,0),P113L1083S2O0.box),((113,1083,3,0),P113L1083S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L952S3O0 : source (113,952,3,0) = some P113L952S3O0.box := by decide +kernel
theorem sourceP113L953S0O0 : source (113,953,0,0) = some P113L953S0O0.box := by decide +kernel
theorem sourceP113L960S1O0 : source (113,960,1,0) = some P113L960S1O0.box := by decide +kernel
theorem sourceP113L960S4O0 : source (113,960,4,0) = some P113L960S4O0.box := by decide +kernel
theorem sourceP113L960S6O0 : source (113,960,6,0) = some P113L960S6O0.box := by decide +kernel
theorem sourceP113L977S8O0 : source (113,977,8,0) = some P113L977S8O0.box := by decide +kernel
theorem sourceP113L980S4O0 : source (113,980,4,0) = some P113L980S4O0.box := by decide +kernel
theorem sourceP113L1043S0O0 : source (113,1043,0,0) = some P113L1043S0O0.box := by decide +kernel
theorem sourceP113L1060S1O0 : source (113,1060,1,0) = some P113L1060S1O0.box := by decide +kernel
theorem sourceP113L1065S8O0 : source (113,1065,8,0) = some P113L1065S8O0.box := by decide +kernel
theorem sourceP113L1065S9O0 : source (113,1065,9,0) = some P113L1065S9O0.box := by decide +kernel
theorem sourceP113L1066S1O0 : source (113,1066,1,0) = some P113L1066S1O0.box := by decide +kernel
theorem sourceP113L1066S3O0 : source (113,1066,3,0) = some P113L1066S3O0.box := by decide +kernel
theorem sourceP113L1083S1O0 : source (113,1083,1,0) = some P113L1083S1O0.box := by decide +kernel
theorem sourceP113L1083S2O0 : source (113,1083,2,0) = some P113L1083S2O0.box := by decide +kernel
theorem sourceP113L1083S3O0 : source (113,1083,3,0) = some P113L1083S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,952,3,0) ∨ k = (113,953,0,0) ∨ k = (113,960,1,0) ∨ k = (113,960,4,0) ∨ k = (113,960,6,0) ∨ k = (113,977,8,0) ∨ k = (113,980,4,0) ∨ k = (113,1043,0,0) ∨ k = (113,1060,1,0) ∨ k = (113,1065,8,0) ∨ k = (113,1065,9,0) ∨ k = (113,1066,1,0) ∨ k = (113,1066,3,0) ∨ k = (113,1083,1,0) ∨ k = (113,1083,2,0) ∨ k = (113,1083,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L952S3O0.box = b := Option.some.inj (sourceP113L952S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L952S3O0 p w inside
  · subst k
    have same : P113L953S0O0.box = b := Option.some.inj (sourceP113L953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L953S0O0 p w inside
  · subst k
    have same : P113L960S1O0.box = b := Option.some.inj (sourceP113L960S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L960S1O0 p w inside
  · subst k
    have same : P113L960S4O0.box = b := Option.some.inj (sourceP113L960S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L960S4O0 p w inside
  · subst k
    have same : P113L960S6O0.box = b := Option.some.inj (sourceP113L960S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L960S6O0 p w inside
  · subst k
    have same : P113L977S8O0.box = b := Option.some.inj (sourceP113L977S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L977S8O0 p w inside
  · subst k
    have same : P113L980S4O0.box = b := Option.some.inj (sourceP113L980S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L980S4O0 p w inside
  · subst k
    have same : P113L1043S0O0.box = b := Option.some.inj (sourceP113L1043S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1043S0O0 p w inside
  · subst k
    have same : P113L1060S1O0.box = b := Option.some.inj (sourceP113L1060S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1060S1O0 p w inside
  · subst k
    have same : P113L1065S8O0.box = b := Option.some.inj (sourceP113L1065S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1065S8O0 p w inside
  · subst k
    have same : P113L1065S9O0.box = b := Option.some.inj (sourceP113L1065S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1065S9O0 p w inside
  · subst k
    have same : P113L1066S1O0.box = b := Option.some.inj (sourceP113L1066S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1066S1O0 p w inside
  · subst k
    have same : P113L1066S3O0.box = b := Option.some.inj (sourceP113L1066S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1066S3O0 p w inside
  · subst k
    have same : P113L1083S1O0.box = b := Option.some.inj (sourceP113L1083S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1083S1O0 p w inside
  · subst k
    have same : P113L1083S2O0.box = b := Option.some.inj (sourceP113L1083S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1083S2O0 p w inside
  · subst k
    have same : P113L1083S3O0.box = b := Option.some.inj (sourceP113L1083S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0009.rowP113L1083S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0009
