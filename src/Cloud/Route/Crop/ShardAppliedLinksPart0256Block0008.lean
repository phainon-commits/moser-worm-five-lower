import Cloud.Route.Crop.AppliedLinksPart0256Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,6405,14,0),P256L6405S14O0.box),((256,6405,16,0),P256L6405S16O0.box),((256,6405,17,0),P256L6405S17O0.box),((256,6405,18,0),P256L6405S18O0.box),((256,6405,19,0),P256L6405S19O0.box),((256,6405,20,0),P256L6405S20O0.box),((256,6405,22,0),P256L6405S22O0.box),((256,6405,23,0),P256L6405S23O0.box),((256,6405,25,0),P256L6405S25O0.box),((256,6405,26,0),P256L6405S26O0.box),((256,6405,27,0),P256L6405S27O0.box),((256,6405,28,0),P256L6405S28O0.box),((256,6405,29,0),P256L6405S29O0.box),((256,6405,30,0),P256L6405S30O0.box),((256,6412,0,0),P256L6412S0O0.box),((256,6412,1,0),P256L6412S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L6405S14O0 : source (256,6405,14,0) = some P256L6405S14O0.box := by decide +kernel
theorem sourceP256L6405S16O0 : source (256,6405,16,0) = some P256L6405S16O0.box := by decide +kernel
theorem sourceP256L6405S17O0 : source (256,6405,17,0) = some P256L6405S17O0.box := by decide +kernel
theorem sourceP256L6405S18O0 : source (256,6405,18,0) = some P256L6405S18O0.box := by decide +kernel
theorem sourceP256L6405S19O0 : source (256,6405,19,0) = some P256L6405S19O0.box := by decide +kernel
theorem sourceP256L6405S20O0 : source (256,6405,20,0) = some P256L6405S20O0.box := by decide +kernel
theorem sourceP256L6405S22O0 : source (256,6405,22,0) = some P256L6405S22O0.box := by decide +kernel
theorem sourceP256L6405S23O0 : source (256,6405,23,0) = some P256L6405S23O0.box := by decide +kernel
theorem sourceP256L6405S25O0 : source (256,6405,25,0) = some P256L6405S25O0.box := by decide +kernel
theorem sourceP256L6405S26O0 : source (256,6405,26,0) = some P256L6405S26O0.box := by decide +kernel
theorem sourceP256L6405S27O0 : source (256,6405,27,0) = some P256L6405S27O0.box := by decide +kernel
theorem sourceP256L6405S28O0 : source (256,6405,28,0) = some P256L6405S28O0.box := by decide +kernel
theorem sourceP256L6405S29O0 : source (256,6405,29,0) = some P256L6405S29O0.box := by decide +kernel
theorem sourceP256L6405S30O0 : source (256,6405,30,0) = some P256L6405S30O0.box := by decide +kernel
theorem sourceP256L6412S0O0 : source (256,6412,0,0) = some P256L6412S0O0.box := by decide +kernel
theorem sourceP256L6412S1O0 : source (256,6412,1,0) = some P256L6412S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,6405,14,0) ∨ k = (256,6405,16,0) ∨ k = (256,6405,17,0) ∨ k = (256,6405,18,0) ∨ k = (256,6405,19,0) ∨ k = (256,6405,20,0) ∨ k = (256,6405,22,0) ∨ k = (256,6405,23,0) ∨ k = (256,6405,25,0) ∨ k = (256,6405,26,0) ∨ k = (256,6405,27,0) ∨ k = (256,6405,28,0) ∨ k = (256,6405,29,0) ∨ k = (256,6405,30,0) ∨ k = (256,6412,0,0) ∨ k = (256,6412,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L6405S14O0.box = b := Option.some.inj (sourceP256L6405S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S14O0 p w inside
  · subst k
    have same : P256L6405S16O0.box = b := Option.some.inj (sourceP256L6405S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S16O0 p w inside
  · subst k
    have same : P256L6405S17O0.box = b := Option.some.inj (sourceP256L6405S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S17O0 p w inside
  · subst k
    have same : P256L6405S18O0.box = b := Option.some.inj (sourceP256L6405S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S18O0 p w inside
  · subst k
    have same : P256L6405S19O0.box = b := Option.some.inj (sourceP256L6405S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S19O0 p w inside
  · subst k
    have same : P256L6405S20O0.box = b := Option.some.inj (sourceP256L6405S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S20O0 p w inside
  · subst k
    have same : P256L6405S22O0.box = b := Option.some.inj (sourceP256L6405S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S22O0 p w inside
  · subst k
    have same : P256L6405S23O0.box = b := Option.some.inj (sourceP256L6405S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S23O0 p w inside
  · subst k
    have same : P256L6405S25O0.box = b := Option.some.inj (sourceP256L6405S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S25O0 p w inside
  · subst k
    have same : P256L6405S26O0.box = b := Option.some.inj (sourceP256L6405S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S26O0 p w inside
  · subst k
    have same : P256L6405S27O0.box = b := Option.some.inj (sourceP256L6405S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S27O0 p w inside
  · subst k
    have same : P256L6405S28O0.box = b := Option.some.inj (sourceP256L6405S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S28O0 p w inside
  · subst k
    have same : P256L6405S29O0.box = b := Option.some.inj (sourceP256L6405S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S29O0 p w inside
  · subst k
    have same : P256L6405S30O0.box = b := Option.some.inj (sourceP256L6405S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6405S30O0 p w inside
  · subst k
    have same : P256L6412S0O0.box = b := Option.some.inj (sourceP256L6412S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6412S0O0 p w inside
  · subst k
    have same : P256L6412S1O0.box = b := Option.some.inj (sourceP256L6412S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0008.rowP256L6412S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0008
