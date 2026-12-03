import Cloud.Route.Crop.AppliedLinksPart0880Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,18027,0,0),P880L18027S0O0.box),((880,18027,1,0),P880L18027S1O0.box),((880,18048,0,0),P880L18048S0O0.box),((880,18048,1,0),P880L18048S1O0.box),((880,18308,4,0),P880L18308S4O0.box),((880,18308,5,0),P880L18308S5O0.box),((880,20189,0,0),P880L20189S0O0.box),((880,20189,11,0),P880L20189S11O0.box),((880,20189,13,0),P880L20189S13O0.box),((880,20190,0,0),P880L20190S0O0.box),((880,20190,1,0),P880L20190S1O0.box),((880,20190,2,0),P880L20190S2O0.box),((880,20190,4,0),P880L20190S4O0.box),((880,20190,12,0),P880L20190S12O0.box),((880,20190,33,0),P880L20190S33O0.box),((880,20229,3,0),P880L20229S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L18027S0O0 : source (880,18027,0,0) = some P880L18027S0O0.box := by decide +kernel
theorem sourceP880L18027S1O0 : source (880,18027,1,0) = some P880L18027S1O0.box := by decide +kernel
theorem sourceP880L18048S0O0 : source (880,18048,0,0) = some P880L18048S0O0.box := by decide +kernel
theorem sourceP880L18048S1O0 : source (880,18048,1,0) = some P880L18048S1O0.box := by decide +kernel
theorem sourceP880L18308S4O0 : source (880,18308,4,0) = some P880L18308S4O0.box := by decide +kernel
theorem sourceP880L18308S5O0 : source (880,18308,5,0) = some P880L18308S5O0.box := by decide +kernel
theorem sourceP880L20189S0O0 : source (880,20189,0,0) = some P880L20189S0O0.box := by decide +kernel
theorem sourceP880L20189S11O0 : source (880,20189,11,0) = some P880L20189S11O0.box := by decide +kernel
theorem sourceP880L20189S13O0 : source (880,20189,13,0) = some P880L20189S13O0.box := by decide +kernel
theorem sourceP880L20190S0O0 : source (880,20190,0,0) = some P880L20190S0O0.box := by decide +kernel
theorem sourceP880L20190S1O0 : source (880,20190,1,0) = some P880L20190S1O0.box := by decide +kernel
theorem sourceP880L20190S2O0 : source (880,20190,2,0) = some P880L20190S2O0.box := by decide +kernel
theorem sourceP880L20190S4O0 : source (880,20190,4,0) = some P880L20190S4O0.box := by decide +kernel
theorem sourceP880L20190S12O0 : source (880,20190,12,0) = some P880L20190S12O0.box := by decide +kernel
theorem sourceP880L20190S33O0 : source (880,20190,33,0) = some P880L20190S33O0.box := by decide +kernel
theorem sourceP880L20229S3O0 : source (880,20229,3,0) = some P880L20229S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,18027,0,0) ∨ k = (880,18027,1,0) ∨ k = (880,18048,0,0) ∨ k = (880,18048,1,0) ∨ k = (880,18308,4,0) ∨ k = (880,18308,5,0) ∨ k = (880,20189,0,0) ∨ k = (880,20189,11,0) ∨ k = (880,20189,13,0) ∨ k = (880,20190,0,0) ∨ k = (880,20190,1,0) ∨ k = (880,20190,2,0) ∨ k = (880,20190,4,0) ∨ k = (880,20190,12,0) ∨ k = (880,20190,33,0) ∨ k = (880,20229,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L18027S0O0.box = b := Option.some.inj (sourceP880L18027S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18027S0O0 p w inside
  · subst k
    have same : P880L18027S1O0.box = b := Option.some.inj (sourceP880L18027S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18027S1O0 p w inside
  · subst k
    have same : P880L18048S0O0.box = b := Option.some.inj (sourceP880L18048S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18048S0O0 p w inside
  · subst k
    have same : P880L18048S1O0.box = b := Option.some.inj (sourceP880L18048S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18048S1O0 p w inside
  · subst k
    have same : P880L18308S4O0.box = b := Option.some.inj (sourceP880L18308S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18308S4O0 p w inside
  · subst k
    have same : P880L18308S5O0.box = b := Option.some.inj (sourceP880L18308S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L18308S5O0 p w inside
  · subst k
    have same : P880L20189S0O0.box = b := Option.some.inj (sourceP880L20189S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20189S0O0 p w inside
  · subst k
    have same : P880L20189S11O0.box = b := Option.some.inj (sourceP880L20189S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20189S11O0 p w inside
  · subst k
    have same : P880L20189S13O0.box = b := Option.some.inj (sourceP880L20189S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20189S13O0 p w inside
  · subst k
    have same : P880L20190S0O0.box = b := Option.some.inj (sourceP880L20190S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S0O0 p w inside
  · subst k
    have same : P880L20190S1O0.box = b := Option.some.inj (sourceP880L20190S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S1O0 p w inside
  · subst k
    have same : P880L20190S2O0.box = b := Option.some.inj (sourceP880L20190S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S2O0 p w inside
  · subst k
    have same : P880L20190S4O0.box = b := Option.some.inj (sourceP880L20190S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S4O0 p w inside
  · subst k
    have same : P880L20190S12O0.box = b := Option.some.inj (sourceP880L20190S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S12O0 p w inside
  · subst k
    have same : P880L20190S33O0.box = b := Option.some.inj (sourceP880L20190S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20190S33O0 p w inside
  · subst k
    have same : P880L20229S3O0.box = b := Option.some.inj (sourceP880L20229S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0034.rowP880L20229S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0034
