import Cloud.Route.Crop.AppliedLinksPart0334Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,1096,2,0),P334L1096S2O0.box),((334,1096,7,0),P334L1096S7O0.box),((334,1096,8,0),P334L1096S8O0.box),((334,1096,15,0),P334L1096S15O0.box),((334,1112,4,0),P334L1112S4O0.box),((334,1123,0,0),P334L1123S0O0.box),((334,1126,2,0),P334L1126S2O0.box),((334,1126,11,0),P334L1126S11O0.box),((334,1126,13,0),P334L1126S13O0.box),((334,1126,14,0),P334L1126S14O0.box),((334,1126,15,0),P334L1126S15O0.box),((334,1126,16,0),P334L1126S16O0.box),((334,1126,17,0),P334L1126S17O0.box),((334,1126,18,0),P334L1126S18O0.box),((334,1126,20,0),P334L1126S20O0.box),((334,1135,1,0),P334L1135S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L1096S2O0 : source (334,1096,2,0) = some P334L1096S2O0.box := by decide +kernel
theorem sourceP334L1096S7O0 : source (334,1096,7,0) = some P334L1096S7O0.box := by decide +kernel
theorem sourceP334L1096S8O0 : source (334,1096,8,0) = some P334L1096S8O0.box := by decide +kernel
theorem sourceP334L1096S15O0 : source (334,1096,15,0) = some P334L1096S15O0.box := by decide +kernel
theorem sourceP334L1112S4O0 : source (334,1112,4,0) = some P334L1112S4O0.box := by decide +kernel
theorem sourceP334L1123S0O0 : source (334,1123,0,0) = some P334L1123S0O0.box := by decide +kernel
theorem sourceP334L1126S2O0 : source (334,1126,2,0) = some P334L1126S2O0.box := by decide +kernel
theorem sourceP334L1126S11O0 : source (334,1126,11,0) = some P334L1126S11O0.box := by decide +kernel
theorem sourceP334L1126S13O0 : source (334,1126,13,0) = some P334L1126S13O0.box := by decide +kernel
theorem sourceP334L1126S14O0 : source (334,1126,14,0) = some P334L1126S14O0.box := by decide +kernel
theorem sourceP334L1126S15O0 : source (334,1126,15,0) = some P334L1126S15O0.box := by decide +kernel
theorem sourceP334L1126S16O0 : source (334,1126,16,0) = some P334L1126S16O0.box := by decide +kernel
theorem sourceP334L1126S17O0 : source (334,1126,17,0) = some P334L1126S17O0.box := by decide +kernel
theorem sourceP334L1126S18O0 : source (334,1126,18,0) = some P334L1126S18O0.box := by decide +kernel
theorem sourceP334L1126S20O0 : source (334,1126,20,0) = some P334L1126S20O0.box := by decide +kernel
theorem sourceP334L1135S1O0 : source (334,1135,1,0) = some P334L1135S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,1096,2,0) ∨ k = (334,1096,7,0) ∨ k = (334,1096,8,0) ∨ k = (334,1096,15,0) ∨ k = (334,1112,4,0) ∨ k = (334,1123,0,0) ∨ k = (334,1126,2,0) ∨ k = (334,1126,11,0) ∨ k = (334,1126,13,0) ∨ k = (334,1126,14,0) ∨ k = (334,1126,15,0) ∨ k = (334,1126,16,0) ∨ k = (334,1126,17,0) ∨ k = (334,1126,18,0) ∨ k = (334,1126,20,0) ∨ k = (334,1135,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L1096S2O0.box = b := Option.some.inj (sourceP334L1096S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1096S2O0 p w inside
  · subst k
    have same : P334L1096S7O0.box = b := Option.some.inj (sourceP334L1096S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1096S7O0 p w inside
  · subst k
    have same : P334L1096S8O0.box = b := Option.some.inj (sourceP334L1096S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1096S8O0 p w inside
  · subst k
    have same : P334L1096S15O0.box = b := Option.some.inj (sourceP334L1096S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1096S15O0 p w inside
  · subst k
    have same : P334L1112S4O0.box = b := Option.some.inj (sourceP334L1112S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1112S4O0 p w inside
  · subst k
    have same : P334L1123S0O0.box = b := Option.some.inj (sourceP334L1123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1123S0O0 p w inside
  · subst k
    have same : P334L1126S2O0.box = b := Option.some.inj (sourceP334L1126S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S2O0 p w inside
  · subst k
    have same : P334L1126S11O0.box = b := Option.some.inj (sourceP334L1126S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S11O0 p w inside
  · subst k
    have same : P334L1126S13O0.box = b := Option.some.inj (sourceP334L1126S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S13O0 p w inside
  · subst k
    have same : P334L1126S14O0.box = b := Option.some.inj (sourceP334L1126S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S14O0 p w inside
  · subst k
    have same : P334L1126S15O0.box = b := Option.some.inj (sourceP334L1126S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S15O0 p w inside
  · subst k
    have same : P334L1126S16O0.box = b := Option.some.inj (sourceP334L1126S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S16O0 p w inside
  · subst k
    have same : P334L1126S17O0.box = b := Option.some.inj (sourceP334L1126S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S17O0 p w inside
  · subst k
    have same : P334L1126S18O0.box = b := Option.some.inj (sourceP334L1126S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S18O0 p w inside
  · subst k
    have same : P334L1126S20O0.box = b := Option.some.inj (sourceP334L1126S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1126S20O0 p w inside
  · subst k
    have same : P334L1135S1O0.box = b := Option.some.inj (sourceP334L1135S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0002.rowP334L1135S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0002
