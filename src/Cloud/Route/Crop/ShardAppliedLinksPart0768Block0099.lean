import Cloud.Route.Crop.AppliedLinksPart0768Block0099
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0099
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27490,8,0),P768L27490S8O0.box),((768,27490,9,0),P768L27490S9O0.box),((768,27490,10,0),P768L27490S10O0.box),((768,27490,14,0),P768L27490S14O0.box),((768,27490,15,0),P768L27490S15O0.box),((768,27490,18,0),P768L27490S18O0.box),((768,27490,22,0),P768L27490S22O0.box),((768,27490,23,0),P768L27490S23O0.box),((768,27490,26,0),P768L27490S26O0.box),((768,27490,27,0),P768L27490S27O0.box),((768,27490,28,0),P768L27490S28O0.box),((768,27490,29,0),P768L27490S29O0.box),((768,27490,30,0),P768L27490S30O0.box),((768,27490,31,0),P768L27490S31O0.box),((768,27490,32,0),P768L27490S32O0.box),((768,27490,33,0),P768L27490S33O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27490S8O0 : source (768,27490,8,0) = some P768L27490S8O0.box := by decide +kernel
theorem sourceP768L27490S9O0 : source (768,27490,9,0) = some P768L27490S9O0.box := by decide +kernel
theorem sourceP768L27490S10O0 : source (768,27490,10,0) = some P768L27490S10O0.box := by decide +kernel
theorem sourceP768L27490S14O0 : source (768,27490,14,0) = some P768L27490S14O0.box := by decide +kernel
theorem sourceP768L27490S15O0 : source (768,27490,15,0) = some P768L27490S15O0.box := by decide +kernel
theorem sourceP768L27490S18O0 : source (768,27490,18,0) = some P768L27490S18O0.box := by decide +kernel
theorem sourceP768L27490S22O0 : source (768,27490,22,0) = some P768L27490S22O0.box := by decide +kernel
theorem sourceP768L27490S23O0 : source (768,27490,23,0) = some P768L27490S23O0.box := by decide +kernel
theorem sourceP768L27490S26O0 : source (768,27490,26,0) = some P768L27490S26O0.box := by decide +kernel
theorem sourceP768L27490S27O0 : source (768,27490,27,0) = some P768L27490S27O0.box := by decide +kernel
theorem sourceP768L27490S28O0 : source (768,27490,28,0) = some P768L27490S28O0.box := by decide +kernel
theorem sourceP768L27490S29O0 : source (768,27490,29,0) = some P768L27490S29O0.box := by decide +kernel
theorem sourceP768L27490S30O0 : source (768,27490,30,0) = some P768L27490S30O0.box := by decide +kernel
theorem sourceP768L27490S31O0 : source (768,27490,31,0) = some P768L27490S31O0.box := by decide +kernel
theorem sourceP768L27490S32O0 : source (768,27490,32,0) = some P768L27490S32O0.box := by decide +kernel
theorem sourceP768L27490S33O0 : source (768,27490,33,0) = some P768L27490S33O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27490,8,0) ∨ k = (768,27490,9,0) ∨ k = (768,27490,10,0) ∨ k = (768,27490,14,0) ∨ k = (768,27490,15,0) ∨ k = (768,27490,18,0) ∨ k = (768,27490,22,0) ∨ k = (768,27490,23,0) ∨ k = (768,27490,26,0) ∨ k = (768,27490,27,0) ∨ k = (768,27490,28,0) ∨ k = (768,27490,29,0) ∨ k = (768,27490,30,0) ∨ k = (768,27490,31,0) ∨ k = (768,27490,32,0) ∨ k = (768,27490,33,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27490S8O0.box = b := Option.some.inj (sourceP768L27490S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S8O0 p w inside
  · subst k
    have same : P768L27490S9O0.box = b := Option.some.inj (sourceP768L27490S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S9O0 p w inside
  · subst k
    have same : P768L27490S10O0.box = b := Option.some.inj (sourceP768L27490S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S10O0 p w inside
  · subst k
    have same : P768L27490S14O0.box = b := Option.some.inj (sourceP768L27490S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S14O0 p w inside
  · subst k
    have same : P768L27490S15O0.box = b := Option.some.inj (sourceP768L27490S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S15O0 p w inside
  · subst k
    have same : P768L27490S18O0.box = b := Option.some.inj (sourceP768L27490S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S18O0 p w inside
  · subst k
    have same : P768L27490S22O0.box = b := Option.some.inj (sourceP768L27490S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S22O0 p w inside
  · subst k
    have same : P768L27490S23O0.box = b := Option.some.inj (sourceP768L27490S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S23O0 p w inside
  · subst k
    have same : P768L27490S26O0.box = b := Option.some.inj (sourceP768L27490S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S26O0 p w inside
  · subst k
    have same : P768L27490S27O0.box = b := Option.some.inj (sourceP768L27490S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S27O0 p w inside
  · subst k
    have same : P768L27490S28O0.box = b := Option.some.inj (sourceP768L27490S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S28O0 p w inside
  · subst k
    have same : P768L27490S29O0.box = b := Option.some.inj (sourceP768L27490S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S29O0 p w inside
  · subst k
    have same : P768L27490S30O0.box = b := Option.some.inj (sourceP768L27490S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S30O0 p w inside
  · subst k
    have same : P768L27490S31O0.box = b := Option.some.inj (sourceP768L27490S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S31O0 p w inside
  · subst k
    have same : P768L27490S32O0.box = b := Option.some.inj (sourceP768L27490S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S32O0 p w inside
  · subst k
    have same : P768L27490S33O0.box = b := Option.some.inj (sourceP768L27490S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0099.rowP768L27490S33O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0099
