import Cloud.Route.Crop.AppliedLinksPart0768Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23156,1,0),P768L23156S1O0.box),((768,23156,2,0),P768L23156S2O0.box),((768,23156,3,0),P768L23156S3O0.box),((768,23159,0,0),P768L23159S0O0.box),((768,23159,1,0),P768L23159S1O0.box),((768,23159,2,0),P768L23159S2O0.box),((768,23159,7,0),P768L23159S7O0.box),((768,23159,9,0),P768L23159S9O0.box),((768,23159,10,0),P768L23159S10O0.box),((768,23159,17,0),P768L23159S17O0.box),((768,23159,18,0),P768L23159S18O0.box),((768,23159,19,0),P768L23159S19O0.box),((768,23159,21,0),P768L23159S21O0.box),((768,23159,22,0),P768L23159S22O0.box),((768,23159,23,0),P768L23159S23O0.box),((768,23159,24,0),P768L23159S24O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23156S1O0 : source (768,23156,1,0) = some P768L23156S1O0.box := by decide +kernel
theorem sourceP768L23156S2O0 : source (768,23156,2,0) = some P768L23156S2O0.box := by decide +kernel
theorem sourceP768L23156S3O0 : source (768,23156,3,0) = some P768L23156S3O0.box := by decide +kernel
theorem sourceP768L23159S0O0 : source (768,23159,0,0) = some P768L23159S0O0.box := by decide +kernel
theorem sourceP768L23159S1O0 : source (768,23159,1,0) = some P768L23159S1O0.box := by decide +kernel
theorem sourceP768L23159S2O0 : source (768,23159,2,0) = some P768L23159S2O0.box := by decide +kernel
theorem sourceP768L23159S7O0 : source (768,23159,7,0) = some P768L23159S7O0.box := by decide +kernel
theorem sourceP768L23159S9O0 : source (768,23159,9,0) = some P768L23159S9O0.box := by decide +kernel
theorem sourceP768L23159S10O0 : source (768,23159,10,0) = some P768L23159S10O0.box := by decide +kernel
theorem sourceP768L23159S17O0 : source (768,23159,17,0) = some P768L23159S17O0.box := by decide +kernel
theorem sourceP768L23159S18O0 : source (768,23159,18,0) = some P768L23159S18O0.box := by decide +kernel
theorem sourceP768L23159S19O0 : source (768,23159,19,0) = some P768L23159S19O0.box := by decide +kernel
theorem sourceP768L23159S21O0 : source (768,23159,21,0) = some P768L23159S21O0.box := by decide +kernel
theorem sourceP768L23159S22O0 : source (768,23159,22,0) = some P768L23159S22O0.box := by decide +kernel
theorem sourceP768L23159S23O0 : source (768,23159,23,0) = some P768L23159S23O0.box := by decide +kernel
theorem sourceP768L23159S24O0 : source (768,23159,24,0) = some P768L23159S24O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23156,1,0) ∨ k = (768,23156,2,0) ∨ k = (768,23156,3,0) ∨ k = (768,23159,0,0) ∨ k = (768,23159,1,0) ∨ k = (768,23159,2,0) ∨ k = (768,23159,7,0) ∨ k = (768,23159,9,0) ∨ k = (768,23159,10,0) ∨ k = (768,23159,17,0) ∨ k = (768,23159,18,0) ∨ k = (768,23159,19,0) ∨ k = (768,23159,21,0) ∨ k = (768,23159,22,0) ∨ k = (768,23159,23,0) ∨ k = (768,23159,24,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23156S1O0.box = b := Option.some.inj (sourceP768L23156S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23156S1O0 p w inside
  · subst k
    have same : P768L23156S2O0.box = b := Option.some.inj (sourceP768L23156S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23156S2O0 p w inside
  · subst k
    have same : P768L23156S3O0.box = b := Option.some.inj (sourceP768L23156S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23156S3O0 p w inside
  · subst k
    have same : P768L23159S0O0.box = b := Option.some.inj (sourceP768L23159S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S0O0 p w inside
  · subst k
    have same : P768L23159S1O0.box = b := Option.some.inj (sourceP768L23159S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S1O0 p w inside
  · subst k
    have same : P768L23159S2O0.box = b := Option.some.inj (sourceP768L23159S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S2O0 p w inside
  · subst k
    have same : P768L23159S7O0.box = b := Option.some.inj (sourceP768L23159S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S7O0 p w inside
  · subst k
    have same : P768L23159S9O0.box = b := Option.some.inj (sourceP768L23159S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S9O0 p w inside
  · subst k
    have same : P768L23159S10O0.box = b := Option.some.inj (sourceP768L23159S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S10O0 p w inside
  · subst k
    have same : P768L23159S17O0.box = b := Option.some.inj (sourceP768L23159S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S17O0 p w inside
  · subst k
    have same : P768L23159S18O0.box = b := Option.some.inj (sourceP768L23159S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S18O0 p w inside
  · subst k
    have same : P768L23159S19O0.box = b := Option.some.inj (sourceP768L23159S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S19O0 p w inside
  · subst k
    have same : P768L23159S21O0.box = b := Option.some.inj (sourceP768L23159S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S21O0 p w inside
  · subst k
    have same : P768L23159S22O0.box = b := Option.some.inj (sourceP768L23159S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S22O0 p w inside
  · subst k
    have same : P768L23159S23O0.box = b := Option.some.inj (sourceP768L23159S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S23O0 p w inside
  · subst k
    have same : P768L23159S24O0.box = b := Option.some.inj (sourceP768L23159S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0038.rowP768L23159S24O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0038
