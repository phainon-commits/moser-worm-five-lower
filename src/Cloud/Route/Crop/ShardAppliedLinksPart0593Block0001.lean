import Cloud.Route.Crop.AppliedLinksPart0593Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,556,0,0),P593L556S0O0.box),((593,556,1,0),P593L556S1O0.box),((593,556,2,0),P593L556S2O0.box),((593,634,2,0),P593L634S2O0.box),((593,635,1,0),P593L635S1O0.box),((593,635,3,0),P593L635S3O0.box),((593,706,5,0),P593L706S5O0.box),((593,727,5,0),P593L727S5O0.box),((593,734,2,0),P593L734S2O0.box),((593,736,4,0),P593L736S4O0.box),((593,781,4,0),P593L781S4O0.box),((593,786,1,0),P593L786S1O0.box),((593,819,0,0),P593L819S0O0.box),((593,819,1,0),P593L819S1O0.box),((593,819,6,0),P593L819S6O0.box),((593,824,5,0),P593L824S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L556S0O0 : source (593,556,0,0) = some P593L556S0O0.box := by decide +kernel
theorem sourceP593L556S1O0 : source (593,556,1,0) = some P593L556S1O0.box := by decide +kernel
theorem sourceP593L556S2O0 : source (593,556,2,0) = some P593L556S2O0.box := by decide +kernel
theorem sourceP593L634S2O0 : source (593,634,2,0) = some P593L634S2O0.box := by decide +kernel
theorem sourceP593L635S1O0 : source (593,635,1,0) = some P593L635S1O0.box := by decide +kernel
theorem sourceP593L635S3O0 : source (593,635,3,0) = some P593L635S3O0.box := by decide +kernel
theorem sourceP593L706S5O0 : source (593,706,5,0) = some P593L706S5O0.box := by decide +kernel
theorem sourceP593L727S5O0 : source (593,727,5,0) = some P593L727S5O0.box := by decide +kernel
theorem sourceP593L734S2O0 : source (593,734,2,0) = some P593L734S2O0.box := by decide +kernel
theorem sourceP593L736S4O0 : source (593,736,4,0) = some P593L736S4O0.box := by decide +kernel
theorem sourceP593L781S4O0 : source (593,781,4,0) = some P593L781S4O0.box := by decide +kernel
theorem sourceP593L786S1O0 : source (593,786,1,0) = some P593L786S1O0.box := by decide +kernel
theorem sourceP593L819S0O0 : source (593,819,0,0) = some P593L819S0O0.box := by decide +kernel
theorem sourceP593L819S1O0 : source (593,819,1,0) = some P593L819S1O0.box := by decide +kernel
theorem sourceP593L819S6O0 : source (593,819,6,0) = some P593L819S6O0.box := by decide +kernel
theorem sourceP593L824S5O0 : source (593,824,5,0) = some P593L824S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,556,0,0) ∨ k = (593,556,1,0) ∨ k = (593,556,2,0) ∨ k = (593,634,2,0) ∨ k = (593,635,1,0) ∨ k = (593,635,3,0) ∨ k = (593,706,5,0) ∨ k = (593,727,5,0) ∨ k = (593,734,2,0) ∨ k = (593,736,4,0) ∨ k = (593,781,4,0) ∨ k = (593,786,1,0) ∨ k = (593,819,0,0) ∨ k = (593,819,1,0) ∨ k = (593,819,6,0) ∨ k = (593,824,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L556S0O0.box = b := Option.some.inj (sourceP593L556S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L556S0O0 p w inside
  · subst k
    have same : P593L556S1O0.box = b := Option.some.inj (sourceP593L556S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L556S1O0 p w inside
  · subst k
    have same : P593L556S2O0.box = b := Option.some.inj (sourceP593L556S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L556S2O0 p w inside
  · subst k
    have same : P593L634S2O0.box = b := Option.some.inj (sourceP593L634S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L634S2O0 p w inside
  · subst k
    have same : P593L635S1O0.box = b := Option.some.inj (sourceP593L635S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L635S1O0 p w inside
  · subst k
    have same : P593L635S3O0.box = b := Option.some.inj (sourceP593L635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L635S3O0 p w inside
  · subst k
    have same : P593L706S5O0.box = b := Option.some.inj (sourceP593L706S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L706S5O0 p w inside
  · subst k
    have same : P593L727S5O0.box = b := Option.some.inj (sourceP593L727S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L727S5O0 p w inside
  · subst k
    have same : P593L734S2O0.box = b := Option.some.inj (sourceP593L734S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L734S2O0 p w inside
  · subst k
    have same : P593L736S4O0.box = b := Option.some.inj (sourceP593L736S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L736S4O0 p w inside
  · subst k
    have same : P593L781S4O0.box = b := Option.some.inj (sourceP593L781S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L781S4O0 p w inside
  · subst k
    have same : P593L786S1O0.box = b := Option.some.inj (sourceP593L786S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L786S1O0 p w inside
  · subst k
    have same : P593L819S0O0.box = b := Option.some.inj (sourceP593L819S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L819S0O0 p w inside
  · subst k
    have same : P593L819S1O0.box = b := Option.some.inj (sourceP593L819S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L819S1O0 p w inside
  · subst k
    have same : P593L819S6O0.box = b := Option.some.inj (sourceP593L819S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L819S6O0 p w inside
  · subst k
    have same : P593L824S5O0.box = b := Option.some.inj (sourceP593L824S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0001.rowP593L824S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0001
