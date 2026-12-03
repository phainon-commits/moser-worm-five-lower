import Cloud.Route.Crop.AppliedLinksPart0768Block0242
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0242
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,32361,10,0),P768L32361S10O0.box),((768,32361,13,0),P768L32361S13O0.box),((768,32361,14,0),P768L32361S14O0.box),((768,32361,18,0),P768L32361S18O0.box),((768,32361,22,0),P768L32361S22O0.box),((768,32361,23,0),P768L32361S23O0.box),((768,32361,24,0),P768L32361S24O0.box),((768,32361,25,0),P768L32361S25O0.box),((768,32361,26,0),P768L32361S26O0.box),((768,32361,27,0),P768L32361S27O0.box),((768,32372,0,0),P768L32372S0O0.box),((768,32372,1,0),P768L32372S1O0.box),((768,32372,2,0),P768L32372S2O0.box),((768,32372,3,0),P768L32372S3O0.box),((768,32372,4,0),P768L32372S4O0.box),((768,32372,5,0),P768L32372S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L32361S10O0 : source (768,32361,10,0) = some P768L32361S10O0.box := by decide +kernel
theorem sourceP768L32361S13O0 : source (768,32361,13,0) = some P768L32361S13O0.box := by decide +kernel
theorem sourceP768L32361S14O0 : source (768,32361,14,0) = some P768L32361S14O0.box := by decide +kernel
theorem sourceP768L32361S18O0 : source (768,32361,18,0) = some P768L32361S18O0.box := by decide +kernel
theorem sourceP768L32361S22O0 : source (768,32361,22,0) = some P768L32361S22O0.box := by decide +kernel
theorem sourceP768L32361S23O0 : source (768,32361,23,0) = some P768L32361S23O0.box := by decide +kernel
theorem sourceP768L32361S24O0 : source (768,32361,24,0) = some P768L32361S24O0.box := by decide +kernel
theorem sourceP768L32361S25O0 : source (768,32361,25,0) = some P768L32361S25O0.box := by decide +kernel
theorem sourceP768L32361S26O0 : source (768,32361,26,0) = some P768L32361S26O0.box := by decide +kernel
theorem sourceP768L32361S27O0 : source (768,32361,27,0) = some P768L32361S27O0.box := by decide +kernel
theorem sourceP768L32372S0O0 : source (768,32372,0,0) = some P768L32372S0O0.box := by decide +kernel
theorem sourceP768L32372S1O0 : source (768,32372,1,0) = some P768L32372S1O0.box := by decide +kernel
theorem sourceP768L32372S2O0 : source (768,32372,2,0) = some P768L32372S2O0.box := by decide +kernel
theorem sourceP768L32372S3O0 : source (768,32372,3,0) = some P768L32372S3O0.box := by decide +kernel
theorem sourceP768L32372S4O0 : source (768,32372,4,0) = some P768L32372S4O0.box := by decide +kernel
theorem sourceP768L32372S5O0 : source (768,32372,5,0) = some P768L32372S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,32361,10,0) ∨ k = (768,32361,13,0) ∨ k = (768,32361,14,0) ∨ k = (768,32361,18,0) ∨ k = (768,32361,22,0) ∨ k = (768,32361,23,0) ∨ k = (768,32361,24,0) ∨ k = (768,32361,25,0) ∨ k = (768,32361,26,0) ∨ k = (768,32361,27,0) ∨ k = (768,32372,0,0) ∨ k = (768,32372,1,0) ∨ k = (768,32372,2,0) ∨ k = (768,32372,3,0) ∨ k = (768,32372,4,0) ∨ k = (768,32372,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L32361S10O0.box = b := Option.some.inj (sourceP768L32361S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S10O0 p w inside
  · subst k
    have same : P768L32361S13O0.box = b := Option.some.inj (sourceP768L32361S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S13O0 p w inside
  · subst k
    have same : P768L32361S14O0.box = b := Option.some.inj (sourceP768L32361S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S14O0 p w inside
  · subst k
    have same : P768L32361S18O0.box = b := Option.some.inj (sourceP768L32361S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S18O0 p w inside
  · subst k
    have same : P768L32361S22O0.box = b := Option.some.inj (sourceP768L32361S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S22O0 p w inside
  · subst k
    have same : P768L32361S23O0.box = b := Option.some.inj (sourceP768L32361S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S23O0 p w inside
  · subst k
    have same : P768L32361S24O0.box = b := Option.some.inj (sourceP768L32361S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S24O0 p w inside
  · subst k
    have same : P768L32361S25O0.box = b := Option.some.inj (sourceP768L32361S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S25O0 p w inside
  · subst k
    have same : P768L32361S26O0.box = b := Option.some.inj (sourceP768L32361S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S26O0 p w inside
  · subst k
    have same : P768L32361S27O0.box = b := Option.some.inj (sourceP768L32361S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32361S27O0 p w inside
  · subst k
    have same : P768L32372S0O0.box = b := Option.some.inj (sourceP768L32372S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S0O0 p w inside
  · subst k
    have same : P768L32372S1O0.box = b := Option.some.inj (sourceP768L32372S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S1O0 p w inside
  · subst k
    have same : P768L32372S2O0.box = b := Option.some.inj (sourceP768L32372S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S2O0 p w inside
  · subst k
    have same : P768L32372S3O0.box = b := Option.some.inj (sourceP768L32372S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S3O0 p w inside
  · subst k
    have same : P768L32372S4O0.box = b := Option.some.inj (sourceP768L32372S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S4O0 p w inside
  · subst k
    have same : P768L32372S5O0.box = b := Option.some.inj (sourceP768L32372S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0242.rowP768L32372S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0242
