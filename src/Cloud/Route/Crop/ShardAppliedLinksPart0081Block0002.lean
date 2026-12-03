import Cloud.Route.Crop.AppliedLinksPart0081Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((81,49,3,0),P81L49S3O0.box),((81,49,4,0),P81L49S4O0.box),((81,49,5,0),P81L49S5O0.box),((81,50,0,0),P81L50S0O0.box),((81,50,1,0),P81L50S1O0.box),((81,50,2,0),P81L50S2O0.box),((81,50,3,0),P81L50S3O0.box),((81,51,0,0),P81L51S0O0.box),((81,51,1,0),P81L51S1O0.box),((81,54,2,0),P81L54S2O0.box),((81,54,3,0),P81L54S3O0.box),((81,55,0,0),P81L55S0O0.box),((81,64,0,0),P81L64S0O0.box),((81,68,0,0),P81L68S0O0.box),((81,68,1,0),P81L68S1O0.box),((81,68,2,0),P81L68S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP81L49S3O0 : source (81,49,3,0) = some P81L49S3O0.box := by decide +kernel
theorem sourceP81L49S4O0 : source (81,49,4,0) = some P81L49S4O0.box := by decide +kernel
theorem sourceP81L49S5O0 : source (81,49,5,0) = some P81L49S5O0.box := by decide +kernel
theorem sourceP81L50S0O0 : source (81,50,0,0) = some P81L50S0O0.box := by decide +kernel
theorem sourceP81L50S1O0 : source (81,50,1,0) = some P81L50S1O0.box := by decide +kernel
theorem sourceP81L50S2O0 : source (81,50,2,0) = some P81L50S2O0.box := by decide +kernel
theorem sourceP81L50S3O0 : source (81,50,3,0) = some P81L50S3O0.box := by decide +kernel
theorem sourceP81L51S0O0 : source (81,51,0,0) = some P81L51S0O0.box := by decide +kernel
theorem sourceP81L51S1O0 : source (81,51,1,0) = some P81L51S1O0.box := by decide +kernel
theorem sourceP81L54S2O0 : source (81,54,2,0) = some P81L54S2O0.box := by decide +kernel
theorem sourceP81L54S3O0 : source (81,54,3,0) = some P81L54S3O0.box := by decide +kernel
theorem sourceP81L55S0O0 : source (81,55,0,0) = some P81L55S0O0.box := by decide +kernel
theorem sourceP81L64S0O0 : source (81,64,0,0) = some P81L64S0O0.box := by decide +kernel
theorem sourceP81L68S0O0 : source (81,68,0,0) = some P81L68S0O0.box := by decide +kernel
theorem sourceP81L68S1O0 : source (81,68,1,0) = some P81L68S1O0.box := by decide +kernel
theorem sourceP81L68S2O0 : source (81,68,2,0) = some P81L68S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (81,49,3,0) ∨ k = (81,49,4,0) ∨ k = (81,49,5,0) ∨ k = (81,50,0,0) ∨ k = (81,50,1,0) ∨ k = (81,50,2,0) ∨ k = (81,50,3,0) ∨ k = (81,51,0,0) ∨ k = (81,51,1,0) ∨ k = (81,54,2,0) ∨ k = (81,54,3,0) ∨ k = (81,55,0,0) ∨ k = (81,64,0,0) ∨ k = (81,68,0,0) ∨ k = (81,68,1,0) ∨ k = (81,68,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0081.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P81L49S3O0.box = b := Option.some.inj (sourceP81L49S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L49S3O0 p w inside
  · subst k
    have same : P81L49S4O0.box = b := Option.some.inj (sourceP81L49S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L49S4O0 p w inside
  · subst k
    have same : P81L49S5O0.box = b := Option.some.inj (sourceP81L49S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L49S5O0 p w inside
  · subst k
    have same : P81L50S0O0.box = b := Option.some.inj (sourceP81L50S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L50S0O0 p w inside
  · subst k
    have same : P81L50S1O0.box = b := Option.some.inj (sourceP81L50S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L50S1O0 p w inside
  · subst k
    have same : P81L50S2O0.box = b := Option.some.inj (sourceP81L50S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L50S2O0 p w inside
  · subst k
    have same : P81L50S3O0.box = b := Option.some.inj (sourceP81L50S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L50S3O0 p w inside
  · subst k
    have same : P81L51S0O0.box = b := Option.some.inj (sourceP81L51S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L51S0O0 p w inside
  · subst k
    have same : P81L51S1O0.box = b := Option.some.inj (sourceP81L51S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L51S1O0 p w inside
  · subst k
    have same : P81L54S2O0.box = b := Option.some.inj (sourceP81L54S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L54S2O0 p w inside
  · subst k
    have same : P81L54S3O0.box = b := Option.some.inj (sourceP81L54S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L54S3O0 p w inside
  · subst k
    have same : P81L55S0O0.box = b := Option.some.inj (sourceP81L55S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L55S0O0 p w inside
  · subst k
    have same : P81L64S0O0.box = b := Option.some.inj (sourceP81L64S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L64S0O0 p w inside
  · subst k
    have same : P81L68S0O0.box = b := Option.some.inj (sourceP81L68S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L68S0O0 p w inside
  · subst k
    have same : P81L68S1O0.box = b := Option.some.inj (sourceP81L68S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L68S1O0 p w inside
  · subst k
    have same : P81L68S2O0.box = b := Option.some.inj (sourceP81L68S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0002.rowP81L68S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0002
