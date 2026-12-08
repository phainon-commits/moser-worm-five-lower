import Cloud.Route.Crop.AppliedLinksPart0768Block0146
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0146
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27673,23,0),P768L27673S23O0.box),((768,27673,30,0),P768L27673S30O0.box),((768,27673,31,0),P768L27673S31O0.box),((768,27674,1,0),P768L27674S1O0.box),((768,27674,2,0),P768L27674S2O0.box),((768,27674,3,0),P768L27674S3O0.box),((768,27674,4,0),P768L27674S4O0.box),((768,27674,5,0),P768L27674S5O0.box),((768,27676,2,0),P768L27676S2O0.box),((768,27676,3,0),P768L27676S3O0.box),((768,27677,1,0),P768L27677S1O0.box),((768,27677,2,0),P768L27677S2O0.box),((768,27677,3,0),P768L27677S3O0.box),((768,27677,4,0),P768L27677S4O0.box),((768,27677,7,0),P768L27677S7O0.box),((768,27677,8,0),P768L27677S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27673S23O0 : source (768,27673,23,0) = some P768L27673S23O0.box := by decide +kernel
theorem sourceP768L27673S30O0 : source (768,27673,30,0) = some P768L27673S30O0.box := by decide +kernel
theorem sourceP768L27673S31O0 : source (768,27673,31,0) = some P768L27673S31O0.box := by decide +kernel
theorem sourceP768L27674S1O0 : source (768,27674,1,0) = some P768L27674S1O0.box := by decide +kernel
theorem sourceP768L27674S2O0 : source (768,27674,2,0) = some P768L27674S2O0.box := by decide +kernel
theorem sourceP768L27674S3O0 : source (768,27674,3,0) = some P768L27674S3O0.box := by decide +kernel
theorem sourceP768L27674S4O0 : source (768,27674,4,0) = some P768L27674S4O0.box := by decide +kernel
theorem sourceP768L27674S5O0 : source (768,27674,5,0) = some P768L27674S5O0.box := by decide +kernel
theorem sourceP768L27676S2O0 : source (768,27676,2,0) = some P768L27676S2O0.box := by decide +kernel
theorem sourceP768L27676S3O0 : source (768,27676,3,0) = some P768L27676S3O0.box := by decide +kernel
theorem sourceP768L27677S1O0 : source (768,27677,1,0) = some P768L27677S1O0.box := by decide +kernel
theorem sourceP768L27677S2O0 : source (768,27677,2,0) = some P768L27677S2O0.box := by decide +kernel
theorem sourceP768L27677S3O0 : source (768,27677,3,0) = some P768L27677S3O0.box := by decide +kernel
theorem sourceP768L27677S4O0 : source (768,27677,4,0) = some P768L27677S4O0.box := by decide +kernel
theorem sourceP768L27677S7O0 : source (768,27677,7,0) = some P768L27677S7O0.box := by decide +kernel
theorem sourceP768L27677S8O0 : source (768,27677,8,0) = some P768L27677S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27673,23,0) ∨ k = (768,27673,30,0) ∨ k = (768,27673,31,0) ∨ k = (768,27674,1,0) ∨ k = (768,27674,2,0) ∨ k = (768,27674,3,0) ∨ k = (768,27674,4,0) ∨ k = (768,27674,5,0) ∨ k = (768,27676,2,0) ∨ k = (768,27676,3,0) ∨ k = (768,27677,1,0) ∨ k = (768,27677,2,0) ∨ k = (768,27677,3,0) ∨ k = (768,27677,4,0) ∨ k = (768,27677,7,0) ∨ k = (768,27677,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27673S23O0.box = b := Option.some.inj (sourceP768L27673S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27673S23O0 p w inside
  · subst k
    have same : P768L27673S30O0.box = b := Option.some.inj (sourceP768L27673S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27673S30O0 p w inside
  · subst k
    have same : P768L27673S31O0.box = b := Option.some.inj (sourceP768L27673S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27673S31O0 p w inside
  · subst k
    have same : P768L27674S1O0.box = b := Option.some.inj (sourceP768L27674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27674S1O0 p w inside
  · subst k
    have same : P768L27674S2O0.box = b := Option.some.inj (sourceP768L27674S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27674S2O0 p w inside
  · subst k
    have same : P768L27674S3O0.box = b := Option.some.inj (sourceP768L27674S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27674S3O0 p w inside
  · subst k
    have same : P768L27674S4O0.box = b := Option.some.inj (sourceP768L27674S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27674S4O0 p w inside
  · subst k
    have same : P768L27674S5O0.box = b := Option.some.inj (sourceP768L27674S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27674S5O0 p w inside
  · subst k
    have same : P768L27676S2O0.box = b := Option.some.inj (sourceP768L27676S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27676S2O0 p w inside
  · subst k
    have same : P768L27676S3O0.box = b := Option.some.inj (sourceP768L27676S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27676S3O0 p w inside
  · subst k
    have same : P768L27677S1O0.box = b := Option.some.inj (sourceP768L27677S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S1O0 p w inside
  · subst k
    have same : P768L27677S2O0.box = b := Option.some.inj (sourceP768L27677S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S2O0 p w inside
  · subst k
    have same : P768L27677S3O0.box = b := Option.some.inj (sourceP768L27677S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S3O0 p w inside
  · subst k
    have same : P768L27677S4O0.box = b := Option.some.inj (sourceP768L27677S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S4O0 p w inside
  · subst k
    have same : P768L27677S7O0.box = b := Option.some.inj (sourceP768L27677S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S7O0 p w inside
  · subst k
    have same : P768L27677S8O0.box = b := Option.some.inj (sourceP768L27677S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0146.rowP768L27677S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0146
