import Cloud.Route.Crop.AppliedLinksPart0783Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2083,2,0),P783L2083S2O0.box),((783,2083,3,0),P783L2083S3O0.box),((783,2110,0,0),P783L2110S0O0.box),((783,2110,1,0),P783L2110S1O0.box),((783,2110,2,0),P783L2110S2O0.box),((783,2235,0,0),P783L2235S0O0.box),((783,2235,3,0),P783L2235S3O0.box),((783,2243,3,0),P783L2243S3O0.box),((783,2243,5,0),P783L2243S5O0.box),((783,2243,7,0),P783L2243S7O0.box),((783,2243,9,0),P783L2243S9O0.box),((783,2243,10,0),P783L2243S10O0.box),((783,2289,0,0),P783L2289S0O0.box),((783,2296,0,0),P783L2296S0O0.box),((783,2296,3,0),P783L2296S3O0.box),((783,2296,4,0),P783L2296S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2083S2O0 : source (783,2083,2,0) = some P783L2083S2O0.box := by decide +kernel
theorem sourceP783L2083S3O0 : source (783,2083,3,0) = some P783L2083S3O0.box := by decide +kernel
theorem sourceP783L2110S0O0 : source (783,2110,0,0) = some P783L2110S0O0.box := by decide +kernel
theorem sourceP783L2110S1O0 : source (783,2110,1,0) = some P783L2110S1O0.box := by decide +kernel
theorem sourceP783L2110S2O0 : source (783,2110,2,0) = some P783L2110S2O0.box := by decide +kernel
theorem sourceP783L2235S0O0 : source (783,2235,0,0) = some P783L2235S0O0.box := by decide +kernel
theorem sourceP783L2235S3O0 : source (783,2235,3,0) = some P783L2235S3O0.box := by decide +kernel
theorem sourceP783L2243S3O0 : source (783,2243,3,0) = some P783L2243S3O0.box := by decide +kernel
theorem sourceP783L2243S5O0 : source (783,2243,5,0) = some P783L2243S5O0.box := by decide +kernel
theorem sourceP783L2243S7O0 : source (783,2243,7,0) = some P783L2243S7O0.box := by decide +kernel
theorem sourceP783L2243S9O0 : source (783,2243,9,0) = some P783L2243S9O0.box := by decide +kernel
theorem sourceP783L2243S10O0 : source (783,2243,10,0) = some P783L2243S10O0.box := by decide +kernel
theorem sourceP783L2289S0O0 : source (783,2289,0,0) = some P783L2289S0O0.box := by decide +kernel
theorem sourceP783L2296S0O0 : source (783,2296,0,0) = some P783L2296S0O0.box := by decide +kernel
theorem sourceP783L2296S3O0 : source (783,2296,3,0) = some P783L2296S3O0.box := by decide +kernel
theorem sourceP783L2296S4O0 : source (783,2296,4,0) = some P783L2296S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2083,2,0) ∨ k = (783,2083,3,0) ∨ k = (783,2110,0,0) ∨ k = (783,2110,1,0) ∨ k = (783,2110,2,0) ∨ k = (783,2235,0,0) ∨ k = (783,2235,3,0) ∨ k = (783,2243,3,0) ∨ k = (783,2243,5,0) ∨ k = (783,2243,7,0) ∨ k = (783,2243,9,0) ∨ k = (783,2243,10,0) ∨ k = (783,2289,0,0) ∨ k = (783,2296,0,0) ∨ k = (783,2296,3,0) ∨ k = (783,2296,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2083S2O0.box = b := Option.some.inj (sourceP783L2083S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2083S2O0 p w inside
  · subst k
    have same : P783L2083S3O0.box = b := Option.some.inj (sourceP783L2083S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2083S3O0 p w inside
  · subst k
    have same : P783L2110S0O0.box = b := Option.some.inj (sourceP783L2110S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2110S0O0 p w inside
  · subst k
    have same : P783L2110S1O0.box = b := Option.some.inj (sourceP783L2110S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2110S1O0 p w inside
  · subst k
    have same : P783L2110S2O0.box = b := Option.some.inj (sourceP783L2110S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2110S2O0 p w inside
  · subst k
    have same : P783L2235S0O0.box = b := Option.some.inj (sourceP783L2235S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2235S0O0 p w inside
  · subst k
    have same : P783L2235S3O0.box = b := Option.some.inj (sourceP783L2235S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2235S3O0 p w inside
  · subst k
    have same : P783L2243S3O0.box = b := Option.some.inj (sourceP783L2243S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2243S3O0 p w inside
  · subst k
    have same : P783L2243S5O0.box = b := Option.some.inj (sourceP783L2243S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2243S5O0 p w inside
  · subst k
    have same : P783L2243S7O0.box = b := Option.some.inj (sourceP783L2243S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2243S7O0 p w inside
  · subst k
    have same : P783L2243S9O0.box = b := Option.some.inj (sourceP783L2243S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2243S9O0 p w inside
  · subst k
    have same : P783L2243S10O0.box = b := Option.some.inj (sourceP783L2243S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2243S10O0 p w inside
  · subst k
    have same : P783L2289S0O0.box = b := Option.some.inj (sourceP783L2289S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2289S0O0 p w inside
  · subst k
    have same : P783L2296S0O0.box = b := Option.some.inj (sourceP783L2296S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2296S0O0 p w inside
  · subst k
    have same : P783L2296S3O0.box = b := Option.some.inj (sourceP783L2296S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2296S3O0 p w inside
  · subst k
    have same : P783L2296S4O0.box = b := Option.some.inj (sourceP783L2296S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0025.rowP783L2296S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0025
