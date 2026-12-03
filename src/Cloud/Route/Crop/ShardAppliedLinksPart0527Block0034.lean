import Cloud.Route.Crop.AppliedLinksPart0527Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2613,26,0),P527L2613S26O0.box),((527,2613,27,0),P527L2613S27O0.box),((527,2613,28,0),P527L2613S28O0.box),((527,2613,29,0),P527L2613S29O0.box),((527,2613,30,0),P527L2613S30O0.box),((527,2624,2,0),P527L2624S2O0.box),((527,2624,12,0),P527L2624S12O0.box),((527,2624,18,0),P527L2624S18O0.box),((527,2624,19,0),P527L2624S19O0.box),((527,2624,27,0),P527L2624S27O0.box),((527,2624,28,0),P527L2624S28O0.box),((527,2624,29,0),P527L2624S29O0.box),((527,2624,30,0),P527L2624S30O0.box),((527,2626,0,0),P527L2626S0O0.box),((527,2626,3,0),P527L2626S3O0.box),((527,2626,10,0),P527L2626S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2613S26O0 : source (527,2613,26,0) = some P527L2613S26O0.box := by decide +kernel
theorem sourceP527L2613S27O0 : source (527,2613,27,0) = some P527L2613S27O0.box := by decide +kernel
theorem sourceP527L2613S28O0 : source (527,2613,28,0) = some P527L2613S28O0.box := by decide +kernel
theorem sourceP527L2613S29O0 : source (527,2613,29,0) = some P527L2613S29O0.box := by decide +kernel
theorem sourceP527L2613S30O0 : source (527,2613,30,0) = some P527L2613S30O0.box := by decide +kernel
theorem sourceP527L2624S2O0 : source (527,2624,2,0) = some P527L2624S2O0.box := by decide +kernel
theorem sourceP527L2624S12O0 : source (527,2624,12,0) = some P527L2624S12O0.box := by decide +kernel
theorem sourceP527L2624S18O0 : source (527,2624,18,0) = some P527L2624S18O0.box := by decide +kernel
theorem sourceP527L2624S19O0 : source (527,2624,19,0) = some P527L2624S19O0.box := by decide +kernel
theorem sourceP527L2624S27O0 : source (527,2624,27,0) = some P527L2624S27O0.box := by decide +kernel
theorem sourceP527L2624S28O0 : source (527,2624,28,0) = some P527L2624S28O0.box := by decide +kernel
theorem sourceP527L2624S29O0 : source (527,2624,29,0) = some P527L2624S29O0.box := by decide +kernel
theorem sourceP527L2624S30O0 : source (527,2624,30,0) = some P527L2624S30O0.box := by decide +kernel
theorem sourceP527L2626S0O0 : source (527,2626,0,0) = some P527L2626S0O0.box := by decide +kernel
theorem sourceP527L2626S3O0 : source (527,2626,3,0) = some P527L2626S3O0.box := by decide +kernel
theorem sourceP527L2626S10O0 : source (527,2626,10,0) = some P527L2626S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2613,26,0) ∨ k = (527,2613,27,0) ∨ k = (527,2613,28,0) ∨ k = (527,2613,29,0) ∨ k = (527,2613,30,0) ∨ k = (527,2624,2,0) ∨ k = (527,2624,12,0) ∨ k = (527,2624,18,0) ∨ k = (527,2624,19,0) ∨ k = (527,2624,27,0) ∨ k = (527,2624,28,0) ∨ k = (527,2624,29,0) ∨ k = (527,2624,30,0) ∨ k = (527,2626,0,0) ∨ k = (527,2626,3,0) ∨ k = (527,2626,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2613S26O0.box = b := Option.some.inj (sourceP527L2613S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2613S26O0 p w inside
  · subst k
    have same : P527L2613S27O0.box = b := Option.some.inj (sourceP527L2613S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2613S27O0 p w inside
  · subst k
    have same : P527L2613S28O0.box = b := Option.some.inj (sourceP527L2613S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2613S28O0 p w inside
  · subst k
    have same : P527L2613S29O0.box = b := Option.some.inj (sourceP527L2613S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2613S29O0 p w inside
  · subst k
    have same : P527L2613S30O0.box = b := Option.some.inj (sourceP527L2613S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2613S30O0 p w inside
  · subst k
    have same : P527L2624S2O0.box = b := Option.some.inj (sourceP527L2624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S2O0 p w inside
  · subst k
    have same : P527L2624S12O0.box = b := Option.some.inj (sourceP527L2624S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S12O0 p w inside
  · subst k
    have same : P527L2624S18O0.box = b := Option.some.inj (sourceP527L2624S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S18O0 p w inside
  · subst k
    have same : P527L2624S19O0.box = b := Option.some.inj (sourceP527L2624S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S19O0 p w inside
  · subst k
    have same : P527L2624S27O0.box = b := Option.some.inj (sourceP527L2624S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S27O0 p w inside
  · subst k
    have same : P527L2624S28O0.box = b := Option.some.inj (sourceP527L2624S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S28O0 p w inside
  · subst k
    have same : P527L2624S29O0.box = b := Option.some.inj (sourceP527L2624S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S29O0 p w inside
  · subst k
    have same : P527L2624S30O0.box = b := Option.some.inj (sourceP527L2624S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2624S30O0 p w inside
  · subst k
    have same : P527L2626S0O0.box = b := Option.some.inj (sourceP527L2626S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2626S0O0 p w inside
  · subst k
    have same : P527L2626S3O0.box = b := Option.some.inj (sourceP527L2626S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2626S3O0 p w inside
  · subst k
    have same : P527L2626S10O0.box = b := Option.some.inj (sourceP527L2626S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0034.rowP527L2626S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0034
