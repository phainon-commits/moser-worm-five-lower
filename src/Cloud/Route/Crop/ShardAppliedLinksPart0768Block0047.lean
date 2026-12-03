import Cloud.Route.Crop.AppliedLinksPart0768Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,23333,13,0),P768L23333S13O0.box),((768,23333,14,0),P768L23333S14O0.box),((768,23333,15,0),P768L23333S15O0.box),((768,23333,16,0),P768L23333S16O0.box),((768,23333,17,0),P768L23333S17O0.box),((768,23333,18,0),P768L23333S18O0.box),((768,23333,19,0),P768L23333S19O0.box),((768,23333,20,0),P768L23333S20O0.box),((768,23333,21,0),P768L23333S21O0.box),((768,23343,0,0),P768L23343S0O0.box),((768,23343,1,0),P768L23343S1O0.box),((768,23343,2,0),P768L23343S2O0.box),((768,23343,3,0),P768L23343S3O0.box),((768,23343,4,0),P768L23343S4O0.box),((768,23349,0,0),P768L23349S0O0.box),((768,23349,1,0),P768L23349S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L23333S13O0 : source (768,23333,13,0) = some P768L23333S13O0.box := by decide +kernel
theorem sourceP768L23333S14O0 : source (768,23333,14,0) = some P768L23333S14O0.box := by decide +kernel
theorem sourceP768L23333S15O0 : source (768,23333,15,0) = some P768L23333S15O0.box := by decide +kernel
theorem sourceP768L23333S16O0 : source (768,23333,16,0) = some P768L23333S16O0.box := by decide +kernel
theorem sourceP768L23333S17O0 : source (768,23333,17,0) = some P768L23333S17O0.box := by decide +kernel
theorem sourceP768L23333S18O0 : source (768,23333,18,0) = some P768L23333S18O0.box := by decide +kernel
theorem sourceP768L23333S19O0 : source (768,23333,19,0) = some P768L23333S19O0.box := by decide +kernel
theorem sourceP768L23333S20O0 : source (768,23333,20,0) = some P768L23333S20O0.box := by decide +kernel
theorem sourceP768L23333S21O0 : source (768,23333,21,0) = some P768L23333S21O0.box := by decide +kernel
theorem sourceP768L23343S0O0 : source (768,23343,0,0) = some P768L23343S0O0.box := by decide +kernel
theorem sourceP768L23343S1O0 : source (768,23343,1,0) = some P768L23343S1O0.box := by decide +kernel
theorem sourceP768L23343S2O0 : source (768,23343,2,0) = some P768L23343S2O0.box := by decide +kernel
theorem sourceP768L23343S3O0 : source (768,23343,3,0) = some P768L23343S3O0.box := by decide +kernel
theorem sourceP768L23343S4O0 : source (768,23343,4,0) = some P768L23343S4O0.box := by decide +kernel
theorem sourceP768L23349S0O0 : source (768,23349,0,0) = some P768L23349S0O0.box := by decide +kernel
theorem sourceP768L23349S1O0 : source (768,23349,1,0) = some P768L23349S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,23333,13,0) ∨ k = (768,23333,14,0) ∨ k = (768,23333,15,0) ∨ k = (768,23333,16,0) ∨ k = (768,23333,17,0) ∨ k = (768,23333,18,0) ∨ k = (768,23333,19,0) ∨ k = (768,23333,20,0) ∨ k = (768,23333,21,0) ∨ k = (768,23343,0,0) ∨ k = (768,23343,1,0) ∨ k = (768,23343,2,0) ∨ k = (768,23343,3,0) ∨ k = (768,23343,4,0) ∨ k = (768,23349,0,0) ∨ k = (768,23349,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L23333S13O0.box = b := Option.some.inj (sourceP768L23333S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S13O0 p w inside
  · subst k
    have same : P768L23333S14O0.box = b := Option.some.inj (sourceP768L23333S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S14O0 p w inside
  · subst k
    have same : P768L23333S15O0.box = b := Option.some.inj (sourceP768L23333S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S15O0 p w inside
  · subst k
    have same : P768L23333S16O0.box = b := Option.some.inj (sourceP768L23333S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S16O0 p w inside
  · subst k
    have same : P768L23333S17O0.box = b := Option.some.inj (sourceP768L23333S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S17O0 p w inside
  · subst k
    have same : P768L23333S18O0.box = b := Option.some.inj (sourceP768L23333S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S18O0 p w inside
  · subst k
    have same : P768L23333S19O0.box = b := Option.some.inj (sourceP768L23333S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S19O0 p w inside
  · subst k
    have same : P768L23333S20O0.box = b := Option.some.inj (sourceP768L23333S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S20O0 p w inside
  · subst k
    have same : P768L23333S21O0.box = b := Option.some.inj (sourceP768L23333S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23333S21O0 p w inside
  · subst k
    have same : P768L23343S0O0.box = b := Option.some.inj (sourceP768L23343S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23343S0O0 p w inside
  · subst k
    have same : P768L23343S1O0.box = b := Option.some.inj (sourceP768L23343S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23343S1O0 p w inside
  · subst k
    have same : P768L23343S2O0.box = b := Option.some.inj (sourceP768L23343S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23343S2O0 p w inside
  · subst k
    have same : P768L23343S3O0.box = b := Option.some.inj (sourceP768L23343S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23343S3O0 p w inside
  · subst k
    have same : P768L23343S4O0.box = b := Option.some.inj (sourceP768L23343S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23343S4O0 p w inside
  · subst k
    have same : P768L23349S0O0.box = b := Option.some.inj (sourceP768L23349S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23349S0O0 p w inside
  · subst k
    have same : P768L23349S1O0.box = b := Option.some.inj (sourceP768L23349S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0047.rowP768L23349S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0047
