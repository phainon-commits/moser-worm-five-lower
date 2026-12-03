import Cloud.Route.Crop.AppliedLinksPart0286Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0286Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((286,66,2,0),P286L66S2O0.box),((286,331,0,0),P286L331S0O0.box),((286,331,1,0),P286L331S1O0.box),((286,582,0,0),P286L582S0O0.box),((286,743,0,0),P286L743S0O0.box),((286,743,1,0),P286L743S1O0.box),((286,1050,0,0),P286L1050S0O0.box),((286,1117,0,0),P286L1117S0O0.box),((286,1117,1,0),P286L1117S1O0.box),((286,1223,0,0),P286L1223S0O0.box),((286,1223,1,0),P286L1223S1O0.box),((286,1223,2,0),P286L1223S2O0.box),((286,1223,4,0),P286L1223S4O0.box),((286,1598,0,0),P286L1598S0O0.box),((286,2373,1,0),P286L2373S1O0.box),((286,2376,1,0),P286L2376S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP286L66S2O0 : source (286,66,2,0) = some P286L66S2O0.box := by decide +kernel
theorem sourceP286L331S0O0 : source (286,331,0,0) = some P286L331S0O0.box := by decide +kernel
theorem sourceP286L331S1O0 : source (286,331,1,0) = some P286L331S1O0.box := by decide +kernel
theorem sourceP286L582S0O0 : source (286,582,0,0) = some P286L582S0O0.box := by decide +kernel
theorem sourceP286L743S0O0 : source (286,743,0,0) = some P286L743S0O0.box := by decide +kernel
theorem sourceP286L743S1O0 : source (286,743,1,0) = some P286L743S1O0.box := by decide +kernel
theorem sourceP286L1050S0O0 : source (286,1050,0,0) = some P286L1050S0O0.box := by decide +kernel
theorem sourceP286L1117S0O0 : source (286,1117,0,0) = some P286L1117S0O0.box := by decide +kernel
theorem sourceP286L1117S1O0 : source (286,1117,1,0) = some P286L1117S1O0.box := by decide +kernel
theorem sourceP286L1223S0O0 : source (286,1223,0,0) = some P286L1223S0O0.box := by decide +kernel
theorem sourceP286L1223S1O0 : source (286,1223,1,0) = some P286L1223S1O0.box := by decide +kernel
theorem sourceP286L1223S2O0 : source (286,1223,2,0) = some P286L1223S2O0.box := by decide +kernel
theorem sourceP286L1223S4O0 : source (286,1223,4,0) = some P286L1223S4O0.box := by decide +kernel
theorem sourceP286L1598S0O0 : source (286,1598,0,0) = some P286L1598S0O0.box := by decide +kernel
theorem sourceP286L2373S1O0 : source (286,2373,1,0) = some P286L2373S1O0.box := by decide +kernel
theorem sourceP286L2376S1O0 : source (286,2376,1,0) = some P286L2376S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (286,66,2,0) ∨ k = (286,331,0,0) ∨ k = (286,331,1,0) ∨ k = (286,582,0,0) ∨ k = (286,743,0,0) ∨ k = (286,743,1,0) ∨ k = (286,1050,0,0) ∨ k = (286,1117,0,0) ∨ k = (286,1117,1,0) ∨ k = (286,1223,0,0) ∨ k = (286,1223,1,0) ∨ k = (286,1223,2,0) ∨ k = (286,1223,4,0) ∨ k = (286,1598,0,0) ∨ k = (286,2373,1,0) ∨ k = (286,2376,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0286.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P286L66S2O0.box = b := Option.some.inj (sourceP286L66S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L66S2O0 p w inside
  · subst k
    have same : P286L331S0O0.box = b := Option.some.inj (sourceP286L331S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L331S0O0 p w inside
  · subst k
    have same : P286L331S1O0.box = b := Option.some.inj (sourceP286L331S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L331S1O0 p w inside
  · subst k
    have same : P286L582S0O0.box = b := Option.some.inj (sourceP286L582S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L582S0O0 p w inside
  · subst k
    have same : P286L743S0O0.box = b := Option.some.inj (sourceP286L743S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L743S0O0 p w inside
  · subst k
    have same : P286L743S1O0.box = b := Option.some.inj (sourceP286L743S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L743S1O0 p w inside
  · subst k
    have same : P286L1050S0O0.box = b := Option.some.inj (sourceP286L1050S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1050S0O0 p w inside
  · subst k
    have same : P286L1117S0O0.box = b := Option.some.inj (sourceP286L1117S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1117S0O0 p w inside
  · subst k
    have same : P286L1117S1O0.box = b := Option.some.inj (sourceP286L1117S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1117S1O0 p w inside
  · subst k
    have same : P286L1223S0O0.box = b := Option.some.inj (sourceP286L1223S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1223S0O0 p w inside
  · subst k
    have same : P286L1223S1O0.box = b := Option.some.inj (sourceP286L1223S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1223S1O0 p w inside
  · subst k
    have same : P286L1223S2O0.box = b := Option.some.inj (sourceP286L1223S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1223S2O0 p w inside
  · subst k
    have same : P286L1223S4O0.box = b := Option.some.inj (sourceP286L1223S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1223S4O0 p w inside
  · subst k
    have same : P286L1598S0O0.box = b := Option.some.inj (sourceP286L1598S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L1598S0O0 p w inside
  · subst k
    have same : P286L2373S1O0.box = b := Option.some.inj (sourceP286L2373S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L2373S1O0 p w inside
  · subst k
    have same : P286L2376S1O0.box = b := Option.some.inj (sourceP286L2376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0286Block0000.rowP286L2376S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0286Block0000
