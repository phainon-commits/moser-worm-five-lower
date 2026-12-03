import Cloud.Route.Crop.AppliedLinksPart0386Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((386,431,0,0),P386L431S0O0.box),((386,431,1,0),P386L431S1O0.box),((386,431,2,0),P386L431S2O0.box),((386,724,0,0),P386L724S0O0.box),((386,967,0,0),P386L967S0O0.box),((386,967,1,0),P386L967S1O0.box),((386,967,3,0),P386L967S3O0.box),((386,967,4,0),P386L967S4O0.box),((386,967,5,0),P386L967S5O0.box),((386,967,6,0),P386L967S6O0.box),((386,967,7,0),P386L967S7O0.box),((386,967,8,0),P386L967S8O0.box),((386,967,9,0),P386L967S9O0.box),((386,967,10,0),P386L967S10O0.box),((386,979,0,0),P386L979S0O0.box),((386,979,1,0),P386L979S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP386L431S0O0 : source (386,431,0,0) = some P386L431S0O0.box := by decide +kernel
theorem sourceP386L431S1O0 : source (386,431,1,0) = some P386L431S1O0.box := by decide +kernel
theorem sourceP386L431S2O0 : source (386,431,2,0) = some P386L431S2O0.box := by decide +kernel
theorem sourceP386L724S0O0 : source (386,724,0,0) = some P386L724S0O0.box := by decide +kernel
theorem sourceP386L967S0O0 : source (386,967,0,0) = some P386L967S0O0.box := by decide +kernel
theorem sourceP386L967S1O0 : source (386,967,1,0) = some P386L967S1O0.box := by decide +kernel
theorem sourceP386L967S3O0 : source (386,967,3,0) = some P386L967S3O0.box := by decide +kernel
theorem sourceP386L967S4O0 : source (386,967,4,0) = some P386L967S4O0.box := by decide +kernel
theorem sourceP386L967S5O0 : source (386,967,5,0) = some P386L967S5O0.box := by decide +kernel
theorem sourceP386L967S6O0 : source (386,967,6,0) = some P386L967S6O0.box := by decide +kernel
theorem sourceP386L967S7O0 : source (386,967,7,0) = some P386L967S7O0.box := by decide +kernel
theorem sourceP386L967S8O0 : source (386,967,8,0) = some P386L967S8O0.box := by decide +kernel
theorem sourceP386L967S9O0 : source (386,967,9,0) = some P386L967S9O0.box := by decide +kernel
theorem sourceP386L967S10O0 : source (386,967,10,0) = some P386L967S10O0.box := by decide +kernel
theorem sourceP386L979S0O0 : source (386,979,0,0) = some P386L979S0O0.box := by decide +kernel
theorem sourceP386L979S1O0 : source (386,979,1,0) = some P386L979S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (386,431,0,0) ∨ k = (386,431,1,0) ∨ k = (386,431,2,0) ∨ k = (386,724,0,0) ∨ k = (386,967,0,0) ∨ k = (386,967,1,0) ∨ k = (386,967,3,0) ∨ k = (386,967,4,0) ∨ k = (386,967,5,0) ∨ k = (386,967,6,0) ∨ k = (386,967,7,0) ∨ k = (386,967,8,0) ∨ k = (386,967,9,0) ∨ k = (386,967,10,0) ∨ k = (386,979,0,0) ∨ k = (386,979,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0386.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P386L431S0O0.box = b := Option.some.inj (sourceP386L431S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L431S0O0 p w inside
  · subst k
    have same : P386L431S1O0.box = b := Option.some.inj (sourceP386L431S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L431S1O0 p w inside
  · subst k
    have same : P386L431S2O0.box = b := Option.some.inj (sourceP386L431S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L431S2O0 p w inside
  · subst k
    have same : P386L724S0O0.box = b := Option.some.inj (sourceP386L724S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L724S0O0 p w inside
  · subst k
    have same : P386L967S0O0.box = b := Option.some.inj (sourceP386L967S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S0O0 p w inside
  · subst k
    have same : P386L967S1O0.box = b := Option.some.inj (sourceP386L967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S1O0 p w inside
  · subst k
    have same : P386L967S3O0.box = b := Option.some.inj (sourceP386L967S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S3O0 p w inside
  · subst k
    have same : P386L967S4O0.box = b := Option.some.inj (sourceP386L967S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S4O0 p w inside
  · subst k
    have same : P386L967S5O0.box = b := Option.some.inj (sourceP386L967S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S5O0 p w inside
  · subst k
    have same : P386L967S6O0.box = b := Option.some.inj (sourceP386L967S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S6O0 p w inside
  · subst k
    have same : P386L967S7O0.box = b := Option.some.inj (sourceP386L967S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S7O0 p w inside
  · subst k
    have same : P386L967S8O0.box = b := Option.some.inj (sourceP386L967S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S8O0 p w inside
  · subst k
    have same : P386L967S9O0.box = b := Option.some.inj (sourceP386L967S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S9O0 p w inside
  · subst k
    have same : P386L967S10O0.box = b := Option.some.inj (sourceP386L967S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L967S10O0 p w inside
  · subst k
    have same : P386L979S0O0.box = b := Option.some.inj (sourceP386L979S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L979S0O0 p w inside
  · subst k
    have same : P386L979S1O0.box = b := Option.some.inj (sourceP386L979S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0386Block0000.rowP386L979S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0386Block0000
