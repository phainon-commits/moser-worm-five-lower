import Cloud.Route.Crop.AppliedLinksPart0768Block0066
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26331,7,0),P768L26331S7O0.box),((768,26331,8,0),P768L26331S8O0.box),((768,26332,0,0),P768L26332S0O0.box),((768,26332,1,0),P768L26332S1O0.box),((768,26332,7,0),P768L26332S7O0.box),((768,26332,9,0),P768L26332S9O0.box),((768,26348,2,0),P768L26348S2O0.box),((768,26354,0,0),P768L26354S0O0.box),((768,26359,0,0),P768L26359S0O0.box),((768,26377,0,0),P768L26377S0O0.box),((768,26377,1,0),P768L26377S1O0.box),((768,26383,0,0),P768L26383S0O0.box),((768,26408,0,0),P768L26408S0O0.box),((768,26408,1,0),P768L26408S1O0.box),((768,26409,0,0),P768L26409S0O0.box),((768,26426,0,0),P768L26426S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26331S7O0 : source (768,26331,7,0) = some P768L26331S7O0.box := by decide +kernel
theorem sourceP768L26331S8O0 : source (768,26331,8,0) = some P768L26331S8O0.box := by decide +kernel
theorem sourceP768L26332S0O0 : source (768,26332,0,0) = some P768L26332S0O0.box := by decide +kernel
theorem sourceP768L26332S1O0 : source (768,26332,1,0) = some P768L26332S1O0.box := by decide +kernel
theorem sourceP768L26332S7O0 : source (768,26332,7,0) = some P768L26332S7O0.box := by decide +kernel
theorem sourceP768L26332S9O0 : source (768,26332,9,0) = some P768L26332S9O0.box := by decide +kernel
theorem sourceP768L26348S2O0 : source (768,26348,2,0) = some P768L26348S2O0.box := by decide +kernel
theorem sourceP768L26354S0O0 : source (768,26354,0,0) = some P768L26354S0O0.box := by decide +kernel
theorem sourceP768L26359S0O0 : source (768,26359,0,0) = some P768L26359S0O0.box := by decide +kernel
theorem sourceP768L26377S0O0 : source (768,26377,0,0) = some P768L26377S0O0.box := by decide +kernel
theorem sourceP768L26377S1O0 : source (768,26377,1,0) = some P768L26377S1O0.box := by decide +kernel
theorem sourceP768L26383S0O0 : source (768,26383,0,0) = some P768L26383S0O0.box := by decide +kernel
theorem sourceP768L26408S0O0 : source (768,26408,0,0) = some P768L26408S0O0.box := by decide +kernel
theorem sourceP768L26408S1O0 : source (768,26408,1,0) = some P768L26408S1O0.box := by decide +kernel
theorem sourceP768L26409S0O0 : source (768,26409,0,0) = some P768L26409S0O0.box := by decide +kernel
theorem sourceP768L26426S0O0 : source (768,26426,0,0) = some P768L26426S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26331,7,0) ∨ k = (768,26331,8,0) ∨ k = (768,26332,0,0) ∨ k = (768,26332,1,0) ∨ k = (768,26332,7,0) ∨ k = (768,26332,9,0) ∨ k = (768,26348,2,0) ∨ k = (768,26354,0,0) ∨ k = (768,26359,0,0) ∨ k = (768,26377,0,0) ∨ k = (768,26377,1,0) ∨ k = (768,26383,0,0) ∨ k = (768,26408,0,0) ∨ k = (768,26408,1,0) ∨ k = (768,26409,0,0) ∨ k = (768,26426,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26331S7O0.box = b := Option.some.inj (sourceP768L26331S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26331S7O0 p w inside
  · subst k
    have same : P768L26331S8O0.box = b := Option.some.inj (sourceP768L26331S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26331S8O0 p w inside
  · subst k
    have same : P768L26332S0O0.box = b := Option.some.inj (sourceP768L26332S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26332S0O0 p w inside
  · subst k
    have same : P768L26332S1O0.box = b := Option.some.inj (sourceP768L26332S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26332S1O0 p w inside
  · subst k
    have same : P768L26332S7O0.box = b := Option.some.inj (sourceP768L26332S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26332S7O0 p w inside
  · subst k
    have same : P768L26332S9O0.box = b := Option.some.inj (sourceP768L26332S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26332S9O0 p w inside
  · subst k
    have same : P768L26348S2O0.box = b := Option.some.inj (sourceP768L26348S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26348S2O0 p w inside
  · subst k
    have same : P768L26354S0O0.box = b := Option.some.inj (sourceP768L26354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26354S0O0 p w inside
  · subst k
    have same : P768L26359S0O0.box = b := Option.some.inj (sourceP768L26359S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26359S0O0 p w inside
  · subst k
    have same : P768L26377S0O0.box = b := Option.some.inj (sourceP768L26377S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26377S0O0 p w inside
  · subst k
    have same : P768L26377S1O0.box = b := Option.some.inj (sourceP768L26377S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26377S1O0 p w inside
  · subst k
    have same : P768L26383S0O0.box = b := Option.some.inj (sourceP768L26383S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26383S0O0 p w inside
  · subst k
    have same : P768L26408S0O0.box = b := Option.some.inj (sourceP768L26408S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26408S0O0 p w inside
  · subst k
    have same : P768L26408S1O0.box = b := Option.some.inj (sourceP768L26408S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26408S1O0 p w inside
  · subst k
    have same : P768L26409S0O0.box = b := Option.some.inj (sourceP768L26409S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26409S0O0 p w inside
  · subst k
    have same : P768L26426S0O0.box = b := Option.some.inj (sourceP768L26426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0066.rowP768L26426S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0066
