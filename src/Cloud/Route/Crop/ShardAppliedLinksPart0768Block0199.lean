import Cloud.Route.Crop.AppliedLinksPart0768Block0199
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0199
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29525,7,0),P768L29525S7O0.box),((768,29527,0,0),P768L29527S0O0.box),((768,29527,2,0),P768L29527S2O0.box),((768,29535,1,0),P768L29535S1O0.box),((768,29540,0,0),P768L29540S0O0.box),((768,29540,1,0),P768L29540S1O0.box),((768,29552,1,0),P768L29552S1O0.box),((768,29553,0,0),P768L29553S0O0.box),((768,29553,1,0),P768L29553S1O0.box),((768,29554,1,0),P768L29554S1O0.box),((768,29554,2,0),P768L29554S2O0.box),((768,29571,10,0),P768L29571S10O0.box),((768,29579,2,0),P768L29579S2O0.box),((768,29581,5,0),P768L29581S5O0.box),((768,29581,7,0),P768L29581S7O0.box),((768,29581,8,0),P768L29581S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29525S7O0 : source (768,29525,7,0) = some P768L29525S7O0.box := by decide +kernel
theorem sourceP768L29527S0O0 : source (768,29527,0,0) = some P768L29527S0O0.box := by decide +kernel
theorem sourceP768L29527S2O0 : source (768,29527,2,0) = some P768L29527S2O0.box := by decide +kernel
theorem sourceP768L29535S1O0 : source (768,29535,1,0) = some P768L29535S1O0.box := by decide +kernel
theorem sourceP768L29540S0O0 : source (768,29540,0,0) = some P768L29540S0O0.box := by decide +kernel
theorem sourceP768L29540S1O0 : source (768,29540,1,0) = some P768L29540S1O0.box := by decide +kernel
theorem sourceP768L29552S1O0 : source (768,29552,1,0) = some P768L29552S1O0.box := by decide +kernel
theorem sourceP768L29553S0O0 : source (768,29553,0,0) = some P768L29553S0O0.box := by decide +kernel
theorem sourceP768L29553S1O0 : source (768,29553,1,0) = some P768L29553S1O0.box := by decide +kernel
theorem sourceP768L29554S1O0 : source (768,29554,1,0) = some P768L29554S1O0.box := by decide +kernel
theorem sourceP768L29554S2O0 : source (768,29554,2,0) = some P768L29554S2O0.box := by decide +kernel
theorem sourceP768L29571S10O0 : source (768,29571,10,0) = some P768L29571S10O0.box := by decide +kernel
theorem sourceP768L29579S2O0 : source (768,29579,2,0) = some P768L29579S2O0.box := by decide +kernel
theorem sourceP768L29581S5O0 : source (768,29581,5,0) = some P768L29581S5O0.box := by decide +kernel
theorem sourceP768L29581S7O0 : source (768,29581,7,0) = some P768L29581S7O0.box := by decide +kernel
theorem sourceP768L29581S8O0 : source (768,29581,8,0) = some P768L29581S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29525,7,0) ∨ k = (768,29527,0,0) ∨ k = (768,29527,2,0) ∨ k = (768,29535,1,0) ∨ k = (768,29540,0,0) ∨ k = (768,29540,1,0) ∨ k = (768,29552,1,0) ∨ k = (768,29553,0,0) ∨ k = (768,29553,1,0) ∨ k = (768,29554,1,0) ∨ k = (768,29554,2,0) ∨ k = (768,29571,10,0) ∨ k = (768,29579,2,0) ∨ k = (768,29581,5,0) ∨ k = (768,29581,7,0) ∨ k = (768,29581,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29525S7O0.box = b := Option.some.inj (sourceP768L29525S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29525S7O0 p w inside
  · subst k
    have same : P768L29527S0O0.box = b := Option.some.inj (sourceP768L29527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29527S0O0 p w inside
  · subst k
    have same : P768L29527S2O0.box = b := Option.some.inj (sourceP768L29527S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29527S2O0 p w inside
  · subst k
    have same : P768L29535S1O0.box = b := Option.some.inj (sourceP768L29535S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29535S1O0 p w inside
  · subst k
    have same : P768L29540S0O0.box = b := Option.some.inj (sourceP768L29540S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29540S0O0 p w inside
  · subst k
    have same : P768L29540S1O0.box = b := Option.some.inj (sourceP768L29540S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29540S1O0 p w inside
  · subst k
    have same : P768L29552S1O0.box = b := Option.some.inj (sourceP768L29552S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29552S1O0 p w inside
  · subst k
    have same : P768L29553S0O0.box = b := Option.some.inj (sourceP768L29553S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29553S0O0 p w inside
  · subst k
    have same : P768L29553S1O0.box = b := Option.some.inj (sourceP768L29553S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29553S1O0 p w inside
  · subst k
    have same : P768L29554S1O0.box = b := Option.some.inj (sourceP768L29554S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29554S1O0 p w inside
  · subst k
    have same : P768L29554S2O0.box = b := Option.some.inj (sourceP768L29554S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29554S2O0 p w inside
  · subst k
    have same : P768L29571S10O0.box = b := Option.some.inj (sourceP768L29571S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29571S10O0 p w inside
  · subst k
    have same : P768L29579S2O0.box = b := Option.some.inj (sourceP768L29579S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29579S2O0 p w inside
  · subst k
    have same : P768L29581S5O0.box = b := Option.some.inj (sourceP768L29581S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29581S5O0 p w inside
  · subst k
    have same : P768L29581S7O0.box = b := Option.some.inj (sourceP768L29581S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29581S7O0 p w inside
  · subst k
    have same : P768L29581S8O0.box = b := Option.some.inj (sourceP768L29581S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0199.rowP768L29581S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0199
