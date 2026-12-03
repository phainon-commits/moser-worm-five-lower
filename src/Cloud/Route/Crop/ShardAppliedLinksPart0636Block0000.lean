import Cloud.Route.Crop.AppliedLinksPart0636Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0636Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((636,78,0,0),P636L78S0O0.box),((636,78,1,0),P636L78S1O0.box),((636,124,0,0),P636L124S0O0.box),((636,124,1,0),P636L124S1O0.box),((636,124,2,0),P636L124S2O0.box),((636,124,3,0),P636L124S3O0.box),((636,124,4,0),P636L124S4O0.box),((636,376,0,0),P636L376S0O0.box),((636,376,1,0),P636L376S1O0.box),((636,376,2,0),P636L376S2O0.box),((636,438,0,0),P636L438S0O0.box),((636,438,1,0),P636L438S1O0.box),((636,438,2,0),P636L438S2O0.box),((636,674,0,0),P636L674S0O0.box),((636,674,2,0),P636L674S2O0.box),((636,677,0,0),P636L677S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP636L78S0O0 : source (636,78,0,0) = some P636L78S0O0.box := by decide +kernel
theorem sourceP636L78S1O0 : source (636,78,1,0) = some P636L78S1O0.box := by decide +kernel
theorem sourceP636L124S0O0 : source (636,124,0,0) = some P636L124S0O0.box := by decide +kernel
theorem sourceP636L124S1O0 : source (636,124,1,0) = some P636L124S1O0.box := by decide +kernel
theorem sourceP636L124S2O0 : source (636,124,2,0) = some P636L124S2O0.box := by decide +kernel
theorem sourceP636L124S3O0 : source (636,124,3,0) = some P636L124S3O0.box := by decide +kernel
theorem sourceP636L124S4O0 : source (636,124,4,0) = some P636L124S4O0.box := by decide +kernel
theorem sourceP636L376S0O0 : source (636,376,0,0) = some P636L376S0O0.box := by decide +kernel
theorem sourceP636L376S1O0 : source (636,376,1,0) = some P636L376S1O0.box := by decide +kernel
theorem sourceP636L376S2O0 : source (636,376,2,0) = some P636L376S2O0.box := by decide +kernel
theorem sourceP636L438S0O0 : source (636,438,0,0) = some P636L438S0O0.box := by decide +kernel
theorem sourceP636L438S1O0 : source (636,438,1,0) = some P636L438S1O0.box := by decide +kernel
theorem sourceP636L438S2O0 : source (636,438,2,0) = some P636L438S2O0.box := by decide +kernel
theorem sourceP636L674S0O0 : source (636,674,0,0) = some P636L674S0O0.box := by decide +kernel
theorem sourceP636L674S2O0 : source (636,674,2,0) = some P636L674S2O0.box := by decide +kernel
theorem sourceP636L677S0O0 : source (636,677,0,0) = some P636L677S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (636,78,0,0) ∨ k = (636,78,1,0) ∨ k = (636,124,0,0) ∨ k = (636,124,1,0) ∨ k = (636,124,2,0) ∨ k = (636,124,3,0) ∨ k = (636,124,4,0) ∨ k = (636,376,0,0) ∨ k = (636,376,1,0) ∨ k = (636,376,2,0) ∨ k = (636,438,0,0) ∨ k = (636,438,1,0) ∨ k = (636,438,2,0) ∨ k = (636,674,0,0) ∨ k = (636,674,2,0) ∨ k = (636,677,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0636.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P636L78S0O0.box = b := Option.some.inj (sourceP636L78S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L78S0O0 p w inside
  · subst k
    have same : P636L78S1O0.box = b := Option.some.inj (sourceP636L78S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L78S1O0 p w inside
  · subst k
    have same : P636L124S0O0.box = b := Option.some.inj (sourceP636L124S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L124S0O0 p w inside
  · subst k
    have same : P636L124S1O0.box = b := Option.some.inj (sourceP636L124S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L124S1O0 p w inside
  · subst k
    have same : P636L124S2O0.box = b := Option.some.inj (sourceP636L124S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L124S2O0 p w inside
  · subst k
    have same : P636L124S3O0.box = b := Option.some.inj (sourceP636L124S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L124S3O0 p w inside
  · subst k
    have same : P636L124S4O0.box = b := Option.some.inj (sourceP636L124S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L124S4O0 p w inside
  · subst k
    have same : P636L376S0O0.box = b := Option.some.inj (sourceP636L376S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L376S0O0 p w inside
  · subst k
    have same : P636L376S1O0.box = b := Option.some.inj (sourceP636L376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L376S1O0 p w inside
  · subst k
    have same : P636L376S2O0.box = b := Option.some.inj (sourceP636L376S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L376S2O0 p w inside
  · subst k
    have same : P636L438S0O0.box = b := Option.some.inj (sourceP636L438S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L438S0O0 p w inside
  · subst k
    have same : P636L438S1O0.box = b := Option.some.inj (sourceP636L438S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L438S1O0 p w inside
  · subst k
    have same : P636L438S2O0.box = b := Option.some.inj (sourceP636L438S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L438S2O0 p w inside
  · subst k
    have same : P636L674S0O0.box = b := Option.some.inj (sourceP636L674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L674S0O0 p w inside
  · subst k
    have same : P636L674S2O0.box = b := Option.some.inj (sourceP636L674S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L674S2O0 p w inside
  · subst k
    have same : P636L677S0O0.box = b := Option.some.inj (sourceP636L677S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0636Block0000.rowP636L677S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0636Block0000
