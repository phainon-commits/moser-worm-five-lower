import Cloud.Route.Crop.AppliedLinksPart0783Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1873,8,0),P783L1873S8O0.box),((783,1873,9,0),P783L1873S9O0.box),((783,1873,10,0),P783L1873S10O0.box),((783,1873,11,0),P783L1873S11O0.box),((783,1873,12,0),P783L1873S12O0.box),((783,1873,13,0),P783L1873S13O0.box),((783,1873,14,0),P783L1873S14O0.box),((783,1945,0,0),P783L1945S0O0.box),((783,1945,1,0),P783L1945S1O0.box),((783,1945,2,0),P783L1945S2O0.box),((783,1945,3,0),P783L1945S3O0.box),((783,1945,4,0),P783L1945S4O0.box),((783,1945,11,0),P783L1945S11O0.box),((783,1980,0,0),P783L1980S0O0.box),((783,1980,1,0),P783L1980S1O0.box),((783,1980,2,0),P783L1980S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1873S8O0 : source (783,1873,8,0) = some P783L1873S8O0.box := by decide +kernel
theorem sourceP783L1873S9O0 : source (783,1873,9,0) = some P783L1873S9O0.box := by decide +kernel
theorem sourceP783L1873S10O0 : source (783,1873,10,0) = some P783L1873S10O0.box := by decide +kernel
theorem sourceP783L1873S11O0 : source (783,1873,11,0) = some P783L1873S11O0.box := by decide +kernel
theorem sourceP783L1873S12O0 : source (783,1873,12,0) = some P783L1873S12O0.box := by decide +kernel
theorem sourceP783L1873S13O0 : source (783,1873,13,0) = some P783L1873S13O0.box := by decide +kernel
theorem sourceP783L1873S14O0 : source (783,1873,14,0) = some P783L1873S14O0.box := by decide +kernel
theorem sourceP783L1945S0O0 : source (783,1945,0,0) = some P783L1945S0O0.box := by decide +kernel
theorem sourceP783L1945S1O0 : source (783,1945,1,0) = some P783L1945S1O0.box := by decide +kernel
theorem sourceP783L1945S2O0 : source (783,1945,2,0) = some P783L1945S2O0.box := by decide +kernel
theorem sourceP783L1945S3O0 : source (783,1945,3,0) = some P783L1945S3O0.box := by decide +kernel
theorem sourceP783L1945S4O0 : source (783,1945,4,0) = some P783L1945S4O0.box := by decide +kernel
theorem sourceP783L1945S11O0 : source (783,1945,11,0) = some P783L1945S11O0.box := by decide +kernel
theorem sourceP783L1980S0O0 : source (783,1980,0,0) = some P783L1980S0O0.box := by decide +kernel
theorem sourceP783L1980S1O0 : source (783,1980,1,0) = some P783L1980S1O0.box := by decide +kernel
theorem sourceP783L1980S2O0 : source (783,1980,2,0) = some P783L1980S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1873,8,0) ∨ k = (783,1873,9,0) ∨ k = (783,1873,10,0) ∨ k = (783,1873,11,0) ∨ k = (783,1873,12,0) ∨ k = (783,1873,13,0) ∨ k = (783,1873,14,0) ∨ k = (783,1945,0,0) ∨ k = (783,1945,1,0) ∨ k = (783,1945,2,0) ∨ k = (783,1945,3,0) ∨ k = (783,1945,4,0) ∨ k = (783,1945,11,0) ∨ k = (783,1980,0,0) ∨ k = (783,1980,1,0) ∨ k = (783,1980,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1873S8O0.box = b := Option.some.inj (sourceP783L1873S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S8O0 p w inside
  · subst k
    have same : P783L1873S9O0.box = b := Option.some.inj (sourceP783L1873S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S9O0 p w inside
  · subst k
    have same : P783L1873S10O0.box = b := Option.some.inj (sourceP783L1873S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S10O0 p w inside
  · subst k
    have same : P783L1873S11O0.box = b := Option.some.inj (sourceP783L1873S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S11O0 p w inside
  · subst k
    have same : P783L1873S12O0.box = b := Option.some.inj (sourceP783L1873S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S12O0 p w inside
  · subst k
    have same : P783L1873S13O0.box = b := Option.some.inj (sourceP783L1873S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S13O0 p w inside
  · subst k
    have same : P783L1873S14O0.box = b := Option.some.inj (sourceP783L1873S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1873S14O0 p w inside
  · subst k
    have same : P783L1945S0O0.box = b := Option.some.inj (sourceP783L1945S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S0O0 p w inside
  · subst k
    have same : P783L1945S1O0.box = b := Option.some.inj (sourceP783L1945S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S1O0 p w inside
  · subst k
    have same : P783L1945S2O0.box = b := Option.some.inj (sourceP783L1945S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S2O0 p w inside
  · subst k
    have same : P783L1945S3O0.box = b := Option.some.inj (sourceP783L1945S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S3O0 p w inside
  · subst k
    have same : P783L1945S4O0.box = b := Option.some.inj (sourceP783L1945S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S4O0 p w inside
  · subst k
    have same : P783L1945S11O0.box = b := Option.some.inj (sourceP783L1945S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1945S11O0 p w inside
  · subst k
    have same : P783L1980S0O0.box = b := Option.some.inj (sourceP783L1980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1980S0O0 p w inside
  · subst k
    have same : P783L1980S1O0.box = b := Option.some.inj (sourceP783L1980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1980S1O0 p w inside
  · subst k
    have same : P783L1980S2O0.box = b := Option.some.inj (sourceP783L1980S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0020.rowP783L1980S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0020
