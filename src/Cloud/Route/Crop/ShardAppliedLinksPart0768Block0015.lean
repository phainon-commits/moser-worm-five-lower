import Cloud.Route.Crop.AppliedLinksPart0768Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,12483,4,0),P768L12483S4O0.box),((768,12500,0,0),P768L12500S0O0.box),((768,12502,0,0),P768L12502S0O0.box),((768,12648,0,0),P768L12648S0O0.box),((768,12648,3,0),P768L12648S3O0.box),((768,12661,1,0),P768L12661S1O0.box),((768,12661,3,0),P768L12661S3O0.box),((768,12661,6,0),P768L12661S6O0.box),((768,12661,7,0),P768L12661S7O0.box),((768,12661,8,0),P768L12661S8O0.box),((768,12661,9,0),P768L12661S9O0.box),((768,12661,10,0),P768L12661S10O0.box),((768,12669,2,0),P768L12669S2O0.box),((768,12670,0,0),P768L12670S0O0.box),((768,12670,2,0),P768L12670S2O0.box),((768,12683,1,0),P768L12683S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L12483S4O0 : source (768,12483,4,0) = some P768L12483S4O0.box := by decide +kernel
theorem sourceP768L12500S0O0 : source (768,12500,0,0) = some P768L12500S0O0.box := by decide +kernel
theorem sourceP768L12502S0O0 : source (768,12502,0,0) = some P768L12502S0O0.box := by decide +kernel
theorem sourceP768L12648S0O0 : source (768,12648,0,0) = some P768L12648S0O0.box := by decide +kernel
theorem sourceP768L12648S3O0 : source (768,12648,3,0) = some P768L12648S3O0.box := by decide +kernel
theorem sourceP768L12661S1O0 : source (768,12661,1,0) = some P768L12661S1O0.box := by decide +kernel
theorem sourceP768L12661S3O0 : source (768,12661,3,0) = some P768L12661S3O0.box := by decide +kernel
theorem sourceP768L12661S6O0 : source (768,12661,6,0) = some P768L12661S6O0.box := by decide +kernel
theorem sourceP768L12661S7O0 : source (768,12661,7,0) = some P768L12661S7O0.box := by decide +kernel
theorem sourceP768L12661S8O0 : source (768,12661,8,0) = some P768L12661S8O0.box := by decide +kernel
theorem sourceP768L12661S9O0 : source (768,12661,9,0) = some P768L12661S9O0.box := by decide +kernel
theorem sourceP768L12661S10O0 : source (768,12661,10,0) = some P768L12661S10O0.box := by decide +kernel
theorem sourceP768L12669S2O0 : source (768,12669,2,0) = some P768L12669S2O0.box := by decide +kernel
theorem sourceP768L12670S0O0 : source (768,12670,0,0) = some P768L12670S0O0.box := by decide +kernel
theorem sourceP768L12670S2O0 : source (768,12670,2,0) = some P768L12670S2O0.box := by decide +kernel
theorem sourceP768L12683S1O0 : source (768,12683,1,0) = some P768L12683S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,12483,4,0) ∨ k = (768,12500,0,0) ∨ k = (768,12502,0,0) ∨ k = (768,12648,0,0) ∨ k = (768,12648,3,0) ∨ k = (768,12661,1,0) ∨ k = (768,12661,3,0) ∨ k = (768,12661,6,0) ∨ k = (768,12661,7,0) ∨ k = (768,12661,8,0) ∨ k = (768,12661,9,0) ∨ k = (768,12661,10,0) ∨ k = (768,12669,2,0) ∨ k = (768,12670,0,0) ∨ k = (768,12670,2,0) ∨ k = (768,12683,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L12483S4O0.box = b := Option.some.inj (sourceP768L12483S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12483S4O0 p w inside
  · subst k
    have same : P768L12500S0O0.box = b := Option.some.inj (sourceP768L12500S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12500S0O0 p w inside
  · subst k
    have same : P768L12502S0O0.box = b := Option.some.inj (sourceP768L12502S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12502S0O0 p w inside
  · subst k
    have same : P768L12648S0O0.box = b := Option.some.inj (sourceP768L12648S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12648S0O0 p w inside
  · subst k
    have same : P768L12648S3O0.box = b := Option.some.inj (sourceP768L12648S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12648S3O0 p w inside
  · subst k
    have same : P768L12661S1O0.box = b := Option.some.inj (sourceP768L12661S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S1O0 p w inside
  · subst k
    have same : P768L12661S3O0.box = b := Option.some.inj (sourceP768L12661S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S3O0 p w inside
  · subst k
    have same : P768L12661S6O0.box = b := Option.some.inj (sourceP768L12661S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S6O0 p w inside
  · subst k
    have same : P768L12661S7O0.box = b := Option.some.inj (sourceP768L12661S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S7O0 p w inside
  · subst k
    have same : P768L12661S8O0.box = b := Option.some.inj (sourceP768L12661S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S8O0 p w inside
  · subst k
    have same : P768L12661S9O0.box = b := Option.some.inj (sourceP768L12661S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S9O0 p w inside
  · subst k
    have same : P768L12661S10O0.box = b := Option.some.inj (sourceP768L12661S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12661S10O0 p w inside
  · subst k
    have same : P768L12669S2O0.box = b := Option.some.inj (sourceP768L12669S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12669S2O0 p w inside
  · subst k
    have same : P768L12670S0O0.box = b := Option.some.inj (sourceP768L12670S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12670S0O0 p w inside
  · subst k
    have same : P768L12670S2O0.box = b := Option.some.inj (sourceP768L12670S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12670S2O0 p w inside
  · subst k
    have same : P768L12683S1O0.box = b := Option.some.inj (sourceP768L12683S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0015.rowP768L12683S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0015
