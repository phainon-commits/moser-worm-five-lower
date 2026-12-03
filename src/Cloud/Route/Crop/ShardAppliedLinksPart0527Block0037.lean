import Cloud.Route.Crop.AppliedLinksPart0527Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2658,0,0),P527L2658S0O0.box),((527,2658,1,0),P527L2658S1O0.box),((527,2658,2,0),P527L2658S2O0.box),((527,2662,0,0),P527L2662S0O0.box),((527,2662,1,0),P527L2662S1O0.box),((527,2662,9,0),P527L2662S9O0.box),((527,2662,10,0),P527L2662S10O0.box),((527,2666,5,0),P527L2666S5O0.box),((527,2668,0,0),P527L2668S0O0.box),((527,2668,10,0),P527L2668S10O0.box),((527,2668,11,0),P527L2668S11O0.box),((527,2668,12,0),P527L2668S12O0.box),((527,2670,0,0),P527L2670S0O0.box),((527,2670,1,0),P527L2670S1O0.box),((527,2670,3,0),P527L2670S3O0.box),((527,2670,5,0),P527L2670S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2658S0O0 : source (527,2658,0,0) = some P527L2658S0O0.box := by decide +kernel
theorem sourceP527L2658S1O0 : source (527,2658,1,0) = some P527L2658S1O0.box := by decide +kernel
theorem sourceP527L2658S2O0 : source (527,2658,2,0) = some P527L2658S2O0.box := by decide +kernel
theorem sourceP527L2662S0O0 : source (527,2662,0,0) = some P527L2662S0O0.box := by decide +kernel
theorem sourceP527L2662S1O0 : source (527,2662,1,0) = some P527L2662S1O0.box := by decide +kernel
theorem sourceP527L2662S9O0 : source (527,2662,9,0) = some P527L2662S9O0.box := by decide +kernel
theorem sourceP527L2662S10O0 : source (527,2662,10,0) = some P527L2662S10O0.box := by decide +kernel
theorem sourceP527L2666S5O0 : source (527,2666,5,0) = some P527L2666S5O0.box := by decide +kernel
theorem sourceP527L2668S0O0 : source (527,2668,0,0) = some P527L2668S0O0.box := by decide +kernel
theorem sourceP527L2668S10O0 : source (527,2668,10,0) = some P527L2668S10O0.box := by decide +kernel
theorem sourceP527L2668S11O0 : source (527,2668,11,0) = some P527L2668S11O0.box := by decide +kernel
theorem sourceP527L2668S12O0 : source (527,2668,12,0) = some P527L2668S12O0.box := by decide +kernel
theorem sourceP527L2670S0O0 : source (527,2670,0,0) = some P527L2670S0O0.box := by decide +kernel
theorem sourceP527L2670S1O0 : source (527,2670,1,0) = some P527L2670S1O0.box := by decide +kernel
theorem sourceP527L2670S3O0 : source (527,2670,3,0) = some P527L2670S3O0.box := by decide +kernel
theorem sourceP527L2670S5O0 : source (527,2670,5,0) = some P527L2670S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2658,0,0) ∨ k = (527,2658,1,0) ∨ k = (527,2658,2,0) ∨ k = (527,2662,0,0) ∨ k = (527,2662,1,0) ∨ k = (527,2662,9,0) ∨ k = (527,2662,10,0) ∨ k = (527,2666,5,0) ∨ k = (527,2668,0,0) ∨ k = (527,2668,10,0) ∨ k = (527,2668,11,0) ∨ k = (527,2668,12,0) ∨ k = (527,2670,0,0) ∨ k = (527,2670,1,0) ∨ k = (527,2670,3,0) ∨ k = (527,2670,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2658S0O0.box = b := Option.some.inj (sourceP527L2658S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2658S0O0 p w inside
  · subst k
    have same : P527L2658S1O0.box = b := Option.some.inj (sourceP527L2658S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2658S1O0 p w inside
  · subst k
    have same : P527L2658S2O0.box = b := Option.some.inj (sourceP527L2658S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2658S2O0 p w inside
  · subst k
    have same : P527L2662S0O0.box = b := Option.some.inj (sourceP527L2662S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2662S0O0 p w inside
  · subst k
    have same : P527L2662S1O0.box = b := Option.some.inj (sourceP527L2662S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2662S1O0 p w inside
  · subst k
    have same : P527L2662S9O0.box = b := Option.some.inj (sourceP527L2662S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2662S9O0 p w inside
  · subst k
    have same : P527L2662S10O0.box = b := Option.some.inj (sourceP527L2662S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2662S10O0 p w inside
  · subst k
    have same : P527L2666S5O0.box = b := Option.some.inj (sourceP527L2666S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2666S5O0 p w inside
  · subst k
    have same : P527L2668S0O0.box = b := Option.some.inj (sourceP527L2668S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2668S0O0 p w inside
  · subst k
    have same : P527L2668S10O0.box = b := Option.some.inj (sourceP527L2668S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2668S10O0 p w inside
  · subst k
    have same : P527L2668S11O0.box = b := Option.some.inj (sourceP527L2668S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2668S11O0 p w inside
  · subst k
    have same : P527L2668S12O0.box = b := Option.some.inj (sourceP527L2668S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2668S12O0 p w inside
  · subst k
    have same : P527L2670S0O0.box = b := Option.some.inj (sourceP527L2670S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2670S0O0 p w inside
  · subst k
    have same : P527L2670S1O0.box = b := Option.some.inj (sourceP527L2670S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2670S1O0 p w inside
  · subst k
    have same : P527L2670S3O0.box = b := Option.some.inj (sourceP527L2670S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2670S3O0 p w inside
  · subst k
    have same : P527L2670S5O0.box = b := Option.some.inj (sourceP527L2670S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0037.rowP527L2670S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0037
