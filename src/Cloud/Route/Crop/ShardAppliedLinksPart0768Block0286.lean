import Cloud.Route.Crop.AppliedLinksPart0768Block0286
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0286
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35543,22,0),P768L35543S22O0.box),((768,35553,0,0),P768L35553S0O0.box),((768,35558,0,0),P768L35558S0O0.box),((768,35558,1,0),P768L35558S1O0.box),((768,35558,5,0),P768L35558S5O0.box),((768,35577,2,0),P768L35577S2O0.box),((768,35577,6,0),P768L35577S6O0.box),((768,35581,1,0),P768L35581S1O0.box),((768,35581,2,0),P768L35581S2O0.box),((768,35581,3,0),P768L35581S3O0.box),((768,35581,4,0),P768L35581S4O0.box),((768,35581,5,0),P768L35581S5O0.box),((768,35581,8,0),P768L35581S8O0.box),((768,35582,1,0),P768L35582S1O0.box),((768,35654,11,0),P768L35654S11O0.box),((768,35655,7,0),P768L35655S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35543S22O0 : source (768,35543,22,0) = some P768L35543S22O0.box := by decide +kernel
theorem sourceP768L35553S0O0 : source (768,35553,0,0) = some P768L35553S0O0.box := by decide +kernel
theorem sourceP768L35558S0O0 : source (768,35558,0,0) = some P768L35558S0O0.box := by decide +kernel
theorem sourceP768L35558S1O0 : source (768,35558,1,0) = some P768L35558S1O0.box := by decide +kernel
theorem sourceP768L35558S5O0 : source (768,35558,5,0) = some P768L35558S5O0.box := by decide +kernel
theorem sourceP768L35577S2O0 : source (768,35577,2,0) = some P768L35577S2O0.box := by decide +kernel
theorem sourceP768L35577S6O0 : source (768,35577,6,0) = some P768L35577S6O0.box := by decide +kernel
theorem sourceP768L35581S1O0 : source (768,35581,1,0) = some P768L35581S1O0.box := by decide +kernel
theorem sourceP768L35581S2O0 : source (768,35581,2,0) = some P768L35581S2O0.box := by decide +kernel
theorem sourceP768L35581S3O0 : source (768,35581,3,0) = some P768L35581S3O0.box := by decide +kernel
theorem sourceP768L35581S4O0 : source (768,35581,4,0) = some P768L35581S4O0.box := by decide +kernel
theorem sourceP768L35581S5O0 : source (768,35581,5,0) = some P768L35581S5O0.box := by decide +kernel
theorem sourceP768L35581S8O0 : source (768,35581,8,0) = some P768L35581S8O0.box := by decide +kernel
theorem sourceP768L35582S1O0 : source (768,35582,1,0) = some P768L35582S1O0.box := by decide +kernel
theorem sourceP768L35654S11O0 : source (768,35654,11,0) = some P768L35654S11O0.box := by decide +kernel
theorem sourceP768L35655S7O0 : source (768,35655,7,0) = some P768L35655S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35543,22,0) ∨ k = (768,35553,0,0) ∨ k = (768,35558,0,0) ∨ k = (768,35558,1,0) ∨ k = (768,35558,5,0) ∨ k = (768,35577,2,0) ∨ k = (768,35577,6,0) ∨ k = (768,35581,1,0) ∨ k = (768,35581,2,0) ∨ k = (768,35581,3,0) ∨ k = (768,35581,4,0) ∨ k = (768,35581,5,0) ∨ k = (768,35581,8,0) ∨ k = (768,35582,1,0) ∨ k = (768,35654,11,0) ∨ k = (768,35655,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35543S22O0.box = b := Option.some.inj (sourceP768L35543S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35543S22O0 p w inside
  · subst k
    have same : P768L35553S0O0.box = b := Option.some.inj (sourceP768L35553S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35553S0O0 p w inside
  · subst k
    have same : P768L35558S0O0.box = b := Option.some.inj (sourceP768L35558S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35558S0O0 p w inside
  · subst k
    have same : P768L35558S1O0.box = b := Option.some.inj (sourceP768L35558S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35558S1O0 p w inside
  · subst k
    have same : P768L35558S5O0.box = b := Option.some.inj (sourceP768L35558S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35558S5O0 p w inside
  · subst k
    have same : P768L35577S2O0.box = b := Option.some.inj (sourceP768L35577S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35577S2O0 p w inside
  · subst k
    have same : P768L35577S6O0.box = b := Option.some.inj (sourceP768L35577S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35577S6O0 p w inside
  · subst k
    have same : P768L35581S1O0.box = b := Option.some.inj (sourceP768L35581S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S1O0 p w inside
  · subst k
    have same : P768L35581S2O0.box = b := Option.some.inj (sourceP768L35581S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S2O0 p w inside
  · subst k
    have same : P768L35581S3O0.box = b := Option.some.inj (sourceP768L35581S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S3O0 p w inside
  · subst k
    have same : P768L35581S4O0.box = b := Option.some.inj (sourceP768L35581S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S4O0 p w inside
  · subst k
    have same : P768L35581S5O0.box = b := Option.some.inj (sourceP768L35581S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S5O0 p w inside
  · subst k
    have same : P768L35581S8O0.box = b := Option.some.inj (sourceP768L35581S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35581S8O0 p w inside
  · subst k
    have same : P768L35582S1O0.box = b := Option.some.inj (sourceP768L35582S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35582S1O0 p w inside
  · subst k
    have same : P768L35654S11O0.box = b := Option.some.inj (sourceP768L35654S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35654S11O0 p w inside
  · subst k
    have same : P768L35655S7O0.box = b := Option.some.inj (sourceP768L35655S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0286.rowP768L35655S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0286
