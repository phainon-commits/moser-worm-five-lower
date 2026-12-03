import Cloud.Route.Crop.AppliedLinksPart0894Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((894,3196,1,0),P894L3196S1O0.box),((894,3196,2,0),P894L3196S2O0.box),((894,3196,3,0),P894L3196S3O0.box),((894,3196,4,0),P894L3196S4O0.box),((894,3196,5,0),P894L3196S5O0.box),((894,3461,0,0),P894L3461S0O0.box),((894,3461,1,0),P894L3461S1O0.box),((894,3461,2,0),P894L3461S2O0.box),((894,3461,3,0),P894L3461S3O0.box),((894,3461,4,0),P894L3461S4O0.box),((894,3461,5,0),P894L3461S5O0.box),((894,3461,6,0),P894L3461S6O0.box),((894,3461,9,0),P894L3461S9O0.box),((894,3461,10,0),P894L3461S10O0.box),((894,3461,11,0),P894L3461S11O0.box),((894,3461,12,0),P894L3461S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP894L3196S1O0 : source (894,3196,1,0) = some P894L3196S1O0.box := by decide +kernel
theorem sourceP894L3196S2O0 : source (894,3196,2,0) = some P894L3196S2O0.box := by decide +kernel
theorem sourceP894L3196S3O0 : source (894,3196,3,0) = some P894L3196S3O0.box := by decide +kernel
theorem sourceP894L3196S4O0 : source (894,3196,4,0) = some P894L3196S4O0.box := by decide +kernel
theorem sourceP894L3196S5O0 : source (894,3196,5,0) = some P894L3196S5O0.box := by decide +kernel
theorem sourceP894L3461S0O0 : source (894,3461,0,0) = some P894L3461S0O0.box := by decide +kernel
theorem sourceP894L3461S1O0 : source (894,3461,1,0) = some P894L3461S1O0.box := by decide +kernel
theorem sourceP894L3461S2O0 : source (894,3461,2,0) = some P894L3461S2O0.box := by decide +kernel
theorem sourceP894L3461S3O0 : source (894,3461,3,0) = some P894L3461S3O0.box := by decide +kernel
theorem sourceP894L3461S4O0 : source (894,3461,4,0) = some P894L3461S4O0.box := by decide +kernel
theorem sourceP894L3461S5O0 : source (894,3461,5,0) = some P894L3461S5O0.box := by decide +kernel
theorem sourceP894L3461S6O0 : source (894,3461,6,0) = some P894L3461S6O0.box := by decide +kernel
theorem sourceP894L3461S9O0 : source (894,3461,9,0) = some P894L3461S9O0.box := by decide +kernel
theorem sourceP894L3461S10O0 : source (894,3461,10,0) = some P894L3461S10O0.box := by decide +kernel
theorem sourceP894L3461S11O0 : source (894,3461,11,0) = some P894L3461S11O0.box := by decide +kernel
theorem sourceP894L3461S12O0 : source (894,3461,12,0) = some P894L3461S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (894,3196,1,0) ∨ k = (894,3196,2,0) ∨ k = (894,3196,3,0) ∨ k = (894,3196,4,0) ∨ k = (894,3196,5,0) ∨ k = (894,3461,0,0) ∨ k = (894,3461,1,0) ∨ k = (894,3461,2,0) ∨ k = (894,3461,3,0) ∨ k = (894,3461,4,0) ∨ k = (894,3461,5,0) ∨ k = (894,3461,6,0) ∨ k = (894,3461,9,0) ∨ k = (894,3461,10,0) ∨ k = (894,3461,11,0) ∨ k = (894,3461,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0894.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P894L3196S1O0.box = b := Option.some.inj (sourceP894L3196S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3196S1O0 p w inside
  · subst k
    have same : P894L3196S2O0.box = b := Option.some.inj (sourceP894L3196S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3196S2O0 p w inside
  · subst k
    have same : P894L3196S3O0.box = b := Option.some.inj (sourceP894L3196S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3196S3O0 p w inside
  · subst k
    have same : P894L3196S4O0.box = b := Option.some.inj (sourceP894L3196S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3196S4O0 p w inside
  · subst k
    have same : P894L3196S5O0.box = b := Option.some.inj (sourceP894L3196S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3196S5O0 p w inside
  · subst k
    have same : P894L3461S0O0.box = b := Option.some.inj (sourceP894L3461S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S0O0 p w inside
  · subst k
    have same : P894L3461S1O0.box = b := Option.some.inj (sourceP894L3461S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S1O0 p w inside
  · subst k
    have same : P894L3461S2O0.box = b := Option.some.inj (sourceP894L3461S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S2O0 p w inside
  · subst k
    have same : P894L3461S3O0.box = b := Option.some.inj (sourceP894L3461S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S3O0 p w inside
  · subst k
    have same : P894L3461S4O0.box = b := Option.some.inj (sourceP894L3461S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S4O0 p w inside
  · subst k
    have same : P894L3461S5O0.box = b := Option.some.inj (sourceP894L3461S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S5O0 p w inside
  · subst k
    have same : P894L3461S6O0.box = b := Option.some.inj (sourceP894L3461S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S6O0 p w inside
  · subst k
    have same : P894L3461S9O0.box = b := Option.some.inj (sourceP894L3461S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S9O0 p w inside
  · subst k
    have same : P894L3461S10O0.box = b := Option.some.inj (sourceP894L3461S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S10O0 p w inside
  · subst k
    have same : P894L3461S11O0.box = b := Option.some.inj (sourceP894L3461S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S11O0 p w inside
  · subst k
    have same : P894L3461S12O0.box = b := Option.some.inj (sourceP894L3461S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0003.rowP894L3461S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0003
