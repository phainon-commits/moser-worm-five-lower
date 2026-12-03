import Cloud.Route.Crop.AppliedLinksPart0081Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((81,68,3,0),P81L68S3O0.box),((81,68,4,0),P81L68S4O0.box),((81,68,5,0),P81L68S5O0.box),((81,68,6,0),P81L68S6O0.box),((81,69,0,0),P81L69S0O0.box),((81,69,1,0),P81L69S1O0.box),((81,69,2,0),P81L69S2O0.box),((81,80,0,0),P81L80S0O0.box),((81,80,1,0),P81L80S1O0.box),((81,81,0,0),P81L81S0O0.box),((81,86,0,0),P81L86S0O0.box),((81,86,1,0),P81L86S1O0.box),((81,86,2,0),P81L86S2O0.box),((81,86,3,0),P81L86S3O0.box),((81,86,4,0),P81L86S4O0.box),((81,86,5,0),P81L86S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP81L68S3O0 : source (81,68,3,0) = some P81L68S3O0.box := by decide +kernel
theorem sourceP81L68S4O0 : source (81,68,4,0) = some P81L68S4O0.box := by decide +kernel
theorem sourceP81L68S5O0 : source (81,68,5,0) = some P81L68S5O0.box := by decide +kernel
theorem sourceP81L68S6O0 : source (81,68,6,0) = some P81L68S6O0.box := by decide +kernel
theorem sourceP81L69S0O0 : source (81,69,0,0) = some P81L69S0O0.box := by decide +kernel
theorem sourceP81L69S1O0 : source (81,69,1,0) = some P81L69S1O0.box := by decide +kernel
theorem sourceP81L69S2O0 : source (81,69,2,0) = some P81L69S2O0.box := by decide +kernel
theorem sourceP81L80S0O0 : source (81,80,0,0) = some P81L80S0O0.box := by decide +kernel
theorem sourceP81L80S1O0 : source (81,80,1,0) = some P81L80S1O0.box := by decide +kernel
theorem sourceP81L81S0O0 : source (81,81,0,0) = some P81L81S0O0.box := by decide +kernel
theorem sourceP81L86S0O0 : source (81,86,0,0) = some P81L86S0O0.box := by decide +kernel
theorem sourceP81L86S1O0 : source (81,86,1,0) = some P81L86S1O0.box := by decide +kernel
theorem sourceP81L86S2O0 : source (81,86,2,0) = some P81L86S2O0.box := by decide +kernel
theorem sourceP81L86S3O0 : source (81,86,3,0) = some P81L86S3O0.box := by decide +kernel
theorem sourceP81L86S4O0 : source (81,86,4,0) = some P81L86S4O0.box := by decide +kernel
theorem sourceP81L86S5O0 : source (81,86,5,0) = some P81L86S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (81,68,3,0) ∨ k = (81,68,4,0) ∨ k = (81,68,5,0) ∨ k = (81,68,6,0) ∨ k = (81,69,0,0) ∨ k = (81,69,1,0) ∨ k = (81,69,2,0) ∨ k = (81,80,0,0) ∨ k = (81,80,1,0) ∨ k = (81,81,0,0) ∨ k = (81,86,0,0) ∨ k = (81,86,1,0) ∨ k = (81,86,2,0) ∨ k = (81,86,3,0) ∨ k = (81,86,4,0) ∨ k = (81,86,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0081.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P81L68S3O0.box = b := Option.some.inj (sourceP81L68S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L68S3O0 p w inside
  · subst k
    have same : P81L68S4O0.box = b := Option.some.inj (sourceP81L68S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L68S4O0 p w inside
  · subst k
    have same : P81L68S5O0.box = b := Option.some.inj (sourceP81L68S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L68S5O0 p w inside
  · subst k
    have same : P81L68S6O0.box = b := Option.some.inj (sourceP81L68S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L68S6O0 p w inside
  · subst k
    have same : P81L69S0O0.box = b := Option.some.inj (sourceP81L69S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L69S0O0 p w inside
  · subst k
    have same : P81L69S1O0.box = b := Option.some.inj (sourceP81L69S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L69S1O0 p w inside
  · subst k
    have same : P81L69S2O0.box = b := Option.some.inj (sourceP81L69S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L69S2O0 p w inside
  · subst k
    have same : P81L80S0O0.box = b := Option.some.inj (sourceP81L80S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L80S0O0 p w inside
  · subst k
    have same : P81L80S1O0.box = b := Option.some.inj (sourceP81L80S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L80S1O0 p w inside
  · subst k
    have same : P81L81S0O0.box = b := Option.some.inj (sourceP81L81S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L81S0O0 p w inside
  · subst k
    have same : P81L86S0O0.box = b := Option.some.inj (sourceP81L86S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S0O0 p w inside
  · subst k
    have same : P81L86S1O0.box = b := Option.some.inj (sourceP81L86S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S1O0 p w inside
  · subst k
    have same : P81L86S2O0.box = b := Option.some.inj (sourceP81L86S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S2O0 p w inside
  · subst k
    have same : P81L86S3O0.box = b := Option.some.inj (sourceP81L86S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S3O0 p w inside
  · subst k
    have same : P81L86S4O0.box = b := Option.some.inj (sourceP81L86S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S4O0 p w inside
  · subst k
    have same : P81L86S5O0.box = b := Option.some.inj (sourceP81L86S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0003.rowP81L86S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0003
