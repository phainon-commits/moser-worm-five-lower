import Cloud.Route.Crop.AppliedLinksPart0643Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4170,3,0),P643L4170S3O0.box),((643,4170,4,0),P643L4170S4O0.box),((643,4170,7,0),P643L4170S7O0.box),((643,4170,9,0),P643L4170S9O0.box),((643,4170,11,0),P643L4170S11O0.box),((643,4170,13,0),P643L4170S13O0.box),((643,4170,14,0),P643L4170S14O0.box),((643,4170,15,0),P643L4170S15O0.box),((643,4170,16,0),P643L4170S16O0.box),((643,4170,17,0),P643L4170S17O0.box),((643,4170,18,0),P643L4170S18O0.box),((643,4353,0,0),P643L4353S0O0.box),((643,4353,1,0),P643L4353S1O0.box),((643,4353,3,0),P643L4353S3O0.box),((643,4353,4,0),P643L4353S4O0.box),((643,4414,0,0),P643L4414S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4170S3O0 : source (643,4170,3,0) = some P643L4170S3O0.box := by decide +kernel
theorem sourceP643L4170S4O0 : source (643,4170,4,0) = some P643L4170S4O0.box := by decide +kernel
theorem sourceP643L4170S7O0 : source (643,4170,7,0) = some P643L4170S7O0.box := by decide +kernel
theorem sourceP643L4170S9O0 : source (643,4170,9,0) = some P643L4170S9O0.box := by decide +kernel
theorem sourceP643L4170S11O0 : source (643,4170,11,0) = some P643L4170S11O0.box := by decide +kernel
theorem sourceP643L4170S13O0 : source (643,4170,13,0) = some P643L4170S13O0.box := by decide +kernel
theorem sourceP643L4170S14O0 : source (643,4170,14,0) = some P643L4170S14O0.box := by decide +kernel
theorem sourceP643L4170S15O0 : source (643,4170,15,0) = some P643L4170S15O0.box := by decide +kernel
theorem sourceP643L4170S16O0 : source (643,4170,16,0) = some P643L4170S16O0.box := by decide +kernel
theorem sourceP643L4170S17O0 : source (643,4170,17,0) = some P643L4170S17O0.box := by decide +kernel
theorem sourceP643L4170S18O0 : source (643,4170,18,0) = some P643L4170S18O0.box := by decide +kernel
theorem sourceP643L4353S0O0 : source (643,4353,0,0) = some P643L4353S0O0.box := by decide +kernel
theorem sourceP643L4353S1O0 : source (643,4353,1,0) = some P643L4353S1O0.box := by decide +kernel
theorem sourceP643L4353S3O0 : source (643,4353,3,0) = some P643L4353S3O0.box := by decide +kernel
theorem sourceP643L4353S4O0 : source (643,4353,4,0) = some P643L4353S4O0.box := by decide +kernel
theorem sourceP643L4414S0O0 : source (643,4414,0,0) = some P643L4414S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4170,3,0) ∨ k = (643,4170,4,0) ∨ k = (643,4170,7,0) ∨ k = (643,4170,9,0) ∨ k = (643,4170,11,0) ∨ k = (643,4170,13,0) ∨ k = (643,4170,14,0) ∨ k = (643,4170,15,0) ∨ k = (643,4170,16,0) ∨ k = (643,4170,17,0) ∨ k = (643,4170,18,0) ∨ k = (643,4353,0,0) ∨ k = (643,4353,1,0) ∨ k = (643,4353,3,0) ∨ k = (643,4353,4,0) ∨ k = (643,4414,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4170S3O0.box = b := Option.some.inj (sourceP643L4170S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S3O0 p w inside
  · subst k
    have same : P643L4170S4O0.box = b := Option.some.inj (sourceP643L4170S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S4O0 p w inside
  · subst k
    have same : P643L4170S7O0.box = b := Option.some.inj (sourceP643L4170S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S7O0 p w inside
  · subst k
    have same : P643L4170S9O0.box = b := Option.some.inj (sourceP643L4170S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S9O0 p w inside
  · subst k
    have same : P643L4170S11O0.box = b := Option.some.inj (sourceP643L4170S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S11O0 p w inside
  · subst k
    have same : P643L4170S13O0.box = b := Option.some.inj (sourceP643L4170S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S13O0 p w inside
  · subst k
    have same : P643L4170S14O0.box = b := Option.some.inj (sourceP643L4170S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S14O0 p w inside
  · subst k
    have same : P643L4170S15O0.box = b := Option.some.inj (sourceP643L4170S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S15O0 p w inside
  · subst k
    have same : P643L4170S16O0.box = b := Option.some.inj (sourceP643L4170S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S16O0 p w inside
  · subst k
    have same : P643L4170S17O0.box = b := Option.some.inj (sourceP643L4170S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S17O0 p w inside
  · subst k
    have same : P643L4170S18O0.box = b := Option.some.inj (sourceP643L4170S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4170S18O0 p w inside
  · subst k
    have same : P643L4353S0O0.box = b := Option.some.inj (sourceP643L4353S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4353S0O0 p w inside
  · subst k
    have same : P643L4353S1O0.box = b := Option.some.inj (sourceP643L4353S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4353S1O0 p w inside
  · subst k
    have same : P643L4353S3O0.box = b := Option.some.inj (sourceP643L4353S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4353S3O0 p w inside
  · subst k
    have same : P643L4353S4O0.box = b := Option.some.inj (sourceP643L4353S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4353S4O0 p w inside
  · subst k
    have same : P643L4414S0O0.box = b := Option.some.inj (sourceP643L4414S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0012.rowP643L4414S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0012
