import Cloud.Route.Crop.AppliedLinksPart0270Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8496,1,0),P270L8496S1O0.box),((270,8496,11,0),P270L8496S11O0.box),((270,8496,13,0),P270L8496S13O0.box),((270,8496,19,0),P270L8496S19O0.box),((270,8498,0,0),P270L8498S0O0.box),((270,8498,1,0),P270L8498S1O0.box),((270,8498,2,0),P270L8498S2O0.box),((270,8499,0,0),P270L8499S0O0.box),((270,8499,6,0),P270L8499S6O0.box),((270,8507,0,0),P270L8507S0O0.box),((270,8507,5,0),P270L8507S5O0.box),((270,8508,0,0),P270L8508S0O0.box),((270,8508,1,0),P270L8508S1O0.box),((270,8508,5,0),P270L8508S5O0.box),((270,8508,8,0),P270L8508S8O0.box),((270,8508,15,0),P270L8508S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8496S1O0 : source (270,8496,1,0) = some P270L8496S1O0.box := by decide +kernel
theorem sourceP270L8496S11O0 : source (270,8496,11,0) = some P270L8496S11O0.box := by decide +kernel
theorem sourceP270L8496S13O0 : source (270,8496,13,0) = some P270L8496S13O0.box := by decide +kernel
theorem sourceP270L8496S19O0 : source (270,8496,19,0) = some P270L8496S19O0.box := by decide +kernel
theorem sourceP270L8498S0O0 : source (270,8498,0,0) = some P270L8498S0O0.box := by decide +kernel
theorem sourceP270L8498S1O0 : source (270,8498,1,0) = some P270L8498S1O0.box := by decide +kernel
theorem sourceP270L8498S2O0 : source (270,8498,2,0) = some P270L8498S2O0.box := by decide +kernel
theorem sourceP270L8499S0O0 : source (270,8499,0,0) = some P270L8499S0O0.box := by decide +kernel
theorem sourceP270L8499S6O0 : source (270,8499,6,0) = some P270L8499S6O0.box := by decide +kernel
theorem sourceP270L8507S0O0 : source (270,8507,0,0) = some P270L8507S0O0.box := by decide +kernel
theorem sourceP270L8507S5O0 : source (270,8507,5,0) = some P270L8507S5O0.box := by decide +kernel
theorem sourceP270L8508S0O0 : source (270,8508,0,0) = some P270L8508S0O0.box := by decide +kernel
theorem sourceP270L8508S1O0 : source (270,8508,1,0) = some P270L8508S1O0.box := by decide +kernel
theorem sourceP270L8508S5O0 : source (270,8508,5,0) = some P270L8508S5O0.box := by decide +kernel
theorem sourceP270L8508S8O0 : source (270,8508,8,0) = some P270L8508S8O0.box := by decide +kernel
theorem sourceP270L8508S15O0 : source (270,8508,15,0) = some P270L8508S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8496,1,0) ∨ k = (270,8496,11,0) ∨ k = (270,8496,13,0) ∨ k = (270,8496,19,0) ∨ k = (270,8498,0,0) ∨ k = (270,8498,1,0) ∨ k = (270,8498,2,0) ∨ k = (270,8499,0,0) ∨ k = (270,8499,6,0) ∨ k = (270,8507,0,0) ∨ k = (270,8507,5,0) ∨ k = (270,8508,0,0) ∨ k = (270,8508,1,0) ∨ k = (270,8508,5,0) ∨ k = (270,8508,8,0) ∨ k = (270,8508,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8496S1O0.box = b := Option.some.inj (sourceP270L8496S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8496S1O0 p w inside
  · subst k
    have same : P270L8496S11O0.box = b := Option.some.inj (sourceP270L8496S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8496S11O0 p w inside
  · subst k
    have same : P270L8496S13O0.box = b := Option.some.inj (sourceP270L8496S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8496S13O0 p w inside
  · subst k
    have same : P270L8496S19O0.box = b := Option.some.inj (sourceP270L8496S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8496S19O0 p w inside
  · subst k
    have same : P270L8498S0O0.box = b := Option.some.inj (sourceP270L8498S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8498S0O0 p w inside
  · subst k
    have same : P270L8498S1O0.box = b := Option.some.inj (sourceP270L8498S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8498S1O0 p w inside
  · subst k
    have same : P270L8498S2O0.box = b := Option.some.inj (sourceP270L8498S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8498S2O0 p w inside
  · subst k
    have same : P270L8499S0O0.box = b := Option.some.inj (sourceP270L8499S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8499S0O0 p w inside
  · subst k
    have same : P270L8499S6O0.box = b := Option.some.inj (sourceP270L8499S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8499S6O0 p w inside
  · subst k
    have same : P270L8507S0O0.box = b := Option.some.inj (sourceP270L8507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8507S0O0 p w inside
  · subst k
    have same : P270L8507S5O0.box = b := Option.some.inj (sourceP270L8507S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8507S5O0 p w inside
  · subst k
    have same : P270L8508S0O0.box = b := Option.some.inj (sourceP270L8508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8508S0O0 p w inside
  · subst k
    have same : P270L8508S1O0.box = b := Option.some.inj (sourceP270L8508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8508S1O0 p w inside
  · subst k
    have same : P270L8508S5O0.box = b := Option.some.inj (sourceP270L8508S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8508S5O0 p w inside
  · subst k
    have same : P270L8508S8O0.box = b := Option.some.inj (sourceP270L8508S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8508S8O0 p w inside
  · subst k
    have same : P270L8508S15O0.box = b := Option.some.inj (sourceP270L8508S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0031.rowP270L8508S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0031
