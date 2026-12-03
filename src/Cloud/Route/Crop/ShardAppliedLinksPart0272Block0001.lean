import Cloud.Route.Crop.AppliedLinksPart0272Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0272Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((272,322,1,0),P272L322S1O0.box),((272,322,2,0),P272L322S2O0.box),((272,322,3,0),P272L322S3O0.box),((272,333,2,0),P272L333S2O0.box),((272,333,3,0),P272L333S3O0.box),((272,333,5,0),P272L333S5O0.box),((272,333,7,0),P272L333S7O0.box),((272,333,8,0),P272L333S8O0.box),((272,356,0,0),P272L356S0O0.box),((272,364,0,0),P272L364S0O0.box),((272,364,1,0),P272L364S1O0.box),((272,364,2,0),P272L364S2O0.box),((272,364,4,0),P272L364S4O0.box),((272,364,6,0),P272L364S6O0.box),((272,642,1,0),P272L642S1O0.box),((272,642,2,0),P272L642S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP272L322S1O0 : source (272,322,1,0) = some P272L322S1O0.box := by decide +kernel
theorem sourceP272L322S2O0 : source (272,322,2,0) = some P272L322S2O0.box := by decide +kernel
theorem sourceP272L322S3O0 : source (272,322,3,0) = some P272L322S3O0.box := by decide +kernel
theorem sourceP272L333S2O0 : source (272,333,2,0) = some P272L333S2O0.box := by decide +kernel
theorem sourceP272L333S3O0 : source (272,333,3,0) = some P272L333S3O0.box := by decide +kernel
theorem sourceP272L333S5O0 : source (272,333,5,0) = some P272L333S5O0.box := by decide +kernel
theorem sourceP272L333S7O0 : source (272,333,7,0) = some P272L333S7O0.box := by decide +kernel
theorem sourceP272L333S8O0 : source (272,333,8,0) = some P272L333S8O0.box := by decide +kernel
theorem sourceP272L356S0O0 : source (272,356,0,0) = some P272L356S0O0.box := by decide +kernel
theorem sourceP272L364S0O0 : source (272,364,0,0) = some P272L364S0O0.box := by decide +kernel
theorem sourceP272L364S1O0 : source (272,364,1,0) = some P272L364S1O0.box := by decide +kernel
theorem sourceP272L364S2O0 : source (272,364,2,0) = some P272L364S2O0.box := by decide +kernel
theorem sourceP272L364S4O0 : source (272,364,4,0) = some P272L364S4O0.box := by decide +kernel
theorem sourceP272L364S6O0 : source (272,364,6,0) = some P272L364S6O0.box := by decide +kernel
theorem sourceP272L642S1O0 : source (272,642,1,0) = some P272L642S1O0.box := by decide +kernel
theorem sourceP272L642S2O0 : source (272,642,2,0) = some P272L642S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (272,322,1,0) ∨ k = (272,322,2,0) ∨ k = (272,322,3,0) ∨ k = (272,333,2,0) ∨ k = (272,333,3,0) ∨ k = (272,333,5,0) ∨ k = (272,333,7,0) ∨ k = (272,333,8,0) ∨ k = (272,356,0,0) ∨ k = (272,364,0,0) ∨ k = (272,364,1,0) ∨ k = (272,364,2,0) ∨ k = (272,364,4,0) ∨ k = (272,364,6,0) ∨ k = (272,642,1,0) ∨ k = (272,642,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0272.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P272L322S1O0.box = b := Option.some.inj (sourceP272L322S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L322S1O0 p w inside
  · subst k
    have same : P272L322S2O0.box = b := Option.some.inj (sourceP272L322S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L322S2O0 p w inside
  · subst k
    have same : P272L322S3O0.box = b := Option.some.inj (sourceP272L322S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L322S3O0 p w inside
  · subst k
    have same : P272L333S2O0.box = b := Option.some.inj (sourceP272L333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L333S2O0 p w inside
  · subst k
    have same : P272L333S3O0.box = b := Option.some.inj (sourceP272L333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L333S3O0 p w inside
  · subst k
    have same : P272L333S5O0.box = b := Option.some.inj (sourceP272L333S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L333S5O0 p w inside
  · subst k
    have same : P272L333S7O0.box = b := Option.some.inj (sourceP272L333S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L333S7O0 p w inside
  · subst k
    have same : P272L333S8O0.box = b := Option.some.inj (sourceP272L333S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L333S8O0 p w inside
  · subst k
    have same : P272L356S0O0.box = b := Option.some.inj (sourceP272L356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L356S0O0 p w inside
  · subst k
    have same : P272L364S0O0.box = b := Option.some.inj (sourceP272L364S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L364S0O0 p w inside
  · subst k
    have same : P272L364S1O0.box = b := Option.some.inj (sourceP272L364S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L364S1O0 p w inside
  · subst k
    have same : P272L364S2O0.box = b := Option.some.inj (sourceP272L364S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L364S2O0 p w inside
  · subst k
    have same : P272L364S4O0.box = b := Option.some.inj (sourceP272L364S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L364S4O0 p w inside
  · subst k
    have same : P272L364S6O0.box = b := Option.some.inj (sourceP272L364S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L364S6O0 p w inside
  · subst k
    have same : P272L642S1O0.box = b := Option.some.inj (sourceP272L642S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L642S1O0 p w inside
  · subst k
    have same : P272L642S2O0.box = b := Option.some.inj (sourceP272L642S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0272Block0001.rowP272L642S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0272Block0001
