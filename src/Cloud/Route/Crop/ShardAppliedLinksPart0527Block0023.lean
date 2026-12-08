import Cloud.Route.Crop.AppliedLinksPart0527Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2292,10,0),P527L2292S10O0.box),((527,2292,11,0),P527L2292S11O0.box),((527,2301,6,0),P527L2301S6O0.box),((527,2301,7,0),P527L2301S7O0.box),((527,2301,10,0),P527L2301S10O0.box),((527,2301,11,0),P527L2301S11O0.box),((527,2303,12,0),P527L2303S12O0.box),((527,2303,13,0),P527L2303S13O0.box),((527,2304,4,0),P527L2304S4O0.box),((527,2304,5,0),P527L2304S5O0.box),((527,2305,2,0),P527L2305S2O0.box),((527,2305,3,0),P527L2305S3O0.box),((527,2311,1,0),P527L2311S1O0.box),((527,2315,2,0),P527L2315S2O0.box),((527,2318,0,0),P527L2318S0O0.box),((527,2318,1,0),P527L2318S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2292S10O0 : source (527,2292,10,0) = some P527L2292S10O0.box := by decide +kernel
theorem sourceP527L2292S11O0 : source (527,2292,11,0) = some P527L2292S11O0.box := by decide +kernel
theorem sourceP527L2301S6O0 : source (527,2301,6,0) = some P527L2301S6O0.box := by decide +kernel
theorem sourceP527L2301S7O0 : source (527,2301,7,0) = some P527L2301S7O0.box := by decide +kernel
theorem sourceP527L2301S10O0 : source (527,2301,10,0) = some P527L2301S10O0.box := by decide +kernel
theorem sourceP527L2301S11O0 : source (527,2301,11,0) = some P527L2301S11O0.box := by decide +kernel
theorem sourceP527L2303S12O0 : source (527,2303,12,0) = some P527L2303S12O0.box := by decide +kernel
theorem sourceP527L2303S13O0 : source (527,2303,13,0) = some P527L2303S13O0.box := by decide +kernel
theorem sourceP527L2304S4O0 : source (527,2304,4,0) = some P527L2304S4O0.box := by decide +kernel
theorem sourceP527L2304S5O0 : source (527,2304,5,0) = some P527L2304S5O0.box := by decide +kernel
theorem sourceP527L2305S2O0 : source (527,2305,2,0) = some P527L2305S2O0.box := by decide +kernel
theorem sourceP527L2305S3O0 : source (527,2305,3,0) = some P527L2305S3O0.box := by decide +kernel
theorem sourceP527L2311S1O0 : source (527,2311,1,0) = some P527L2311S1O0.box := by decide +kernel
theorem sourceP527L2315S2O0 : source (527,2315,2,0) = some P527L2315S2O0.box := by decide +kernel
theorem sourceP527L2318S0O0 : source (527,2318,0,0) = some P527L2318S0O0.box := by decide +kernel
theorem sourceP527L2318S1O0 : source (527,2318,1,0) = some P527L2318S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2292,10,0) ∨ k = (527,2292,11,0) ∨ k = (527,2301,6,0) ∨ k = (527,2301,7,0) ∨ k = (527,2301,10,0) ∨ k = (527,2301,11,0) ∨ k = (527,2303,12,0) ∨ k = (527,2303,13,0) ∨ k = (527,2304,4,0) ∨ k = (527,2304,5,0) ∨ k = (527,2305,2,0) ∨ k = (527,2305,3,0) ∨ k = (527,2311,1,0) ∨ k = (527,2315,2,0) ∨ k = (527,2318,0,0) ∨ k = (527,2318,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2292S10O0.box = b := Option.some.inj (sourceP527L2292S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2292S10O0 p w inside
  · subst k
    have same : P527L2292S11O0.box = b := Option.some.inj (sourceP527L2292S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2292S11O0 p w inside
  · subst k
    have same : P527L2301S6O0.box = b := Option.some.inj (sourceP527L2301S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2301S6O0 p w inside
  · subst k
    have same : P527L2301S7O0.box = b := Option.some.inj (sourceP527L2301S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2301S7O0 p w inside
  · subst k
    have same : P527L2301S10O0.box = b := Option.some.inj (sourceP527L2301S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2301S10O0 p w inside
  · subst k
    have same : P527L2301S11O0.box = b := Option.some.inj (sourceP527L2301S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2301S11O0 p w inside
  · subst k
    have same : P527L2303S12O0.box = b := Option.some.inj (sourceP527L2303S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2303S12O0 p w inside
  · subst k
    have same : P527L2303S13O0.box = b := Option.some.inj (sourceP527L2303S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2303S13O0 p w inside
  · subst k
    have same : P527L2304S4O0.box = b := Option.some.inj (sourceP527L2304S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2304S4O0 p w inside
  · subst k
    have same : P527L2304S5O0.box = b := Option.some.inj (sourceP527L2304S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2304S5O0 p w inside
  · subst k
    have same : P527L2305S2O0.box = b := Option.some.inj (sourceP527L2305S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2305S2O0 p w inside
  · subst k
    have same : P527L2305S3O0.box = b := Option.some.inj (sourceP527L2305S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2305S3O0 p w inside
  · subst k
    have same : P527L2311S1O0.box = b := Option.some.inj (sourceP527L2311S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2311S1O0 p w inside
  · subst k
    have same : P527L2315S2O0.box = b := Option.some.inj (sourceP527L2315S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2315S2O0 p w inside
  · subst k
    have same : P527L2318S0O0.box = b := Option.some.inj (sourceP527L2318S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2318S0O0 p w inside
  · subst k
    have same : P527L2318S1O0.box = b := Option.some.inj (sourceP527L2318S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0023.rowP527L2318S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0023
