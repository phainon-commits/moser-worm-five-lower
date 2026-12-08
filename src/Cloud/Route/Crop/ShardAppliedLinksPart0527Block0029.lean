import Cloud.Route.Crop.AppliedLinksPart0527Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2483,0,0),P527L2483S0O0.box),((527,2483,1,0),P527L2483S1O0.box),((527,2483,3,0),P527L2483S3O0.box),((527,2483,4,0),P527L2483S4O0.box),((527,2484,0,0),P527L2484S0O0.box),((527,2484,1,0),P527L2484S1O0.box),((527,2484,10,0),P527L2484S10O0.box),((527,2487,5,0),P527L2487S5O0.box),((527,2488,0,0),P527L2488S0O0.box),((527,2488,1,0),P527L2488S1O0.box),((527,2489,0,0),P527L2489S0O0.box),((527,2490,0,0),P527L2490S0O0.box),((527,2491,0,0),P527L2491S0O0.box),((527,2491,1,0),P527L2491S1O0.box),((527,2491,3,0),P527L2491S3O0.box),((527,2491,6,0),P527L2491S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2483S0O0 : source (527,2483,0,0) = some P527L2483S0O0.box := by decide +kernel
theorem sourceP527L2483S1O0 : source (527,2483,1,0) = some P527L2483S1O0.box := by decide +kernel
theorem sourceP527L2483S3O0 : source (527,2483,3,0) = some P527L2483S3O0.box := by decide +kernel
theorem sourceP527L2483S4O0 : source (527,2483,4,0) = some P527L2483S4O0.box := by decide +kernel
theorem sourceP527L2484S0O0 : source (527,2484,0,0) = some P527L2484S0O0.box := by decide +kernel
theorem sourceP527L2484S1O0 : source (527,2484,1,0) = some P527L2484S1O0.box := by decide +kernel
theorem sourceP527L2484S10O0 : source (527,2484,10,0) = some P527L2484S10O0.box := by decide +kernel
theorem sourceP527L2487S5O0 : source (527,2487,5,0) = some P527L2487S5O0.box := by decide +kernel
theorem sourceP527L2488S0O0 : source (527,2488,0,0) = some P527L2488S0O0.box := by decide +kernel
theorem sourceP527L2488S1O0 : source (527,2488,1,0) = some P527L2488S1O0.box := by decide +kernel
theorem sourceP527L2489S0O0 : source (527,2489,0,0) = some P527L2489S0O0.box := by decide +kernel
theorem sourceP527L2490S0O0 : source (527,2490,0,0) = some P527L2490S0O0.box := by decide +kernel
theorem sourceP527L2491S0O0 : source (527,2491,0,0) = some P527L2491S0O0.box := by decide +kernel
theorem sourceP527L2491S1O0 : source (527,2491,1,0) = some P527L2491S1O0.box := by decide +kernel
theorem sourceP527L2491S3O0 : source (527,2491,3,0) = some P527L2491S3O0.box := by decide +kernel
theorem sourceP527L2491S6O0 : source (527,2491,6,0) = some P527L2491S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2483,0,0) ∨ k = (527,2483,1,0) ∨ k = (527,2483,3,0) ∨ k = (527,2483,4,0) ∨ k = (527,2484,0,0) ∨ k = (527,2484,1,0) ∨ k = (527,2484,10,0) ∨ k = (527,2487,5,0) ∨ k = (527,2488,0,0) ∨ k = (527,2488,1,0) ∨ k = (527,2489,0,0) ∨ k = (527,2490,0,0) ∨ k = (527,2491,0,0) ∨ k = (527,2491,1,0) ∨ k = (527,2491,3,0) ∨ k = (527,2491,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2483S0O0.box = b := Option.some.inj (sourceP527L2483S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2483S0O0 p w inside
  · subst k
    have same : P527L2483S1O0.box = b := Option.some.inj (sourceP527L2483S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2483S1O0 p w inside
  · subst k
    have same : P527L2483S3O0.box = b := Option.some.inj (sourceP527L2483S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2483S3O0 p w inside
  · subst k
    have same : P527L2483S4O0.box = b := Option.some.inj (sourceP527L2483S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2483S4O0 p w inside
  · subst k
    have same : P527L2484S0O0.box = b := Option.some.inj (sourceP527L2484S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2484S0O0 p w inside
  · subst k
    have same : P527L2484S1O0.box = b := Option.some.inj (sourceP527L2484S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2484S1O0 p w inside
  · subst k
    have same : P527L2484S10O0.box = b := Option.some.inj (sourceP527L2484S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2484S10O0 p w inside
  · subst k
    have same : P527L2487S5O0.box = b := Option.some.inj (sourceP527L2487S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2487S5O0 p w inside
  · subst k
    have same : P527L2488S0O0.box = b := Option.some.inj (sourceP527L2488S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2488S0O0 p w inside
  · subst k
    have same : P527L2488S1O0.box = b := Option.some.inj (sourceP527L2488S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2488S1O0 p w inside
  · subst k
    have same : P527L2489S0O0.box = b := Option.some.inj (sourceP527L2489S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2489S0O0 p w inside
  · subst k
    have same : P527L2490S0O0.box = b := Option.some.inj (sourceP527L2490S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2490S0O0 p w inside
  · subst k
    have same : P527L2491S0O0.box = b := Option.some.inj (sourceP527L2491S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2491S0O0 p w inside
  · subst k
    have same : P527L2491S1O0.box = b := Option.some.inj (sourceP527L2491S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2491S1O0 p w inside
  · subst k
    have same : P527L2491S3O0.box = b := Option.some.inj (sourceP527L2491S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2491S3O0 p w inside
  · subst k
    have same : P527L2491S6O0.box = b := Option.some.inj (sourceP527L2491S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0029.rowP527L2491S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0029
