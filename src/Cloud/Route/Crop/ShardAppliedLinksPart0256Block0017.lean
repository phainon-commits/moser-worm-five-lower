import Cloud.Route.Crop.AppliedLinksPart0256Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,7989,2,0),P256L7989S2O0.box),((256,7989,4,0),P256L7989S4O0.box),((256,7989,6,0),P256L7989S6O0.box),((256,8214,0,0),P256L8214S0O0.box),((256,8214,1,0),P256L8214S1O0.box),((256,8255,0,0),P256L8255S0O0.box),((256,8255,1,0),P256L8255S1O0.box),((256,8255,2,0),P256L8255S2O0.box),((256,8258,0,0),P256L8258S0O0.box),((256,8390,0,0),P256L8390S0O0.box),((256,8392,2,0),P256L8392S2O0.box),((256,8392,4,0),P256L8392S4O0.box),((256,8392,5,0),P256L8392S5O0.box),((256,8392,6,0),P256L8392S6O0.box),((256,8621,0,0),P256L8621S0O0.box),((256,8621,2,0),P256L8621S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L7989S2O0 : source (256,7989,2,0) = some P256L7989S2O0.box := by decide +kernel
theorem sourceP256L7989S4O0 : source (256,7989,4,0) = some P256L7989S4O0.box := by decide +kernel
theorem sourceP256L7989S6O0 : source (256,7989,6,0) = some P256L7989S6O0.box := by decide +kernel
theorem sourceP256L8214S0O0 : source (256,8214,0,0) = some P256L8214S0O0.box := by decide +kernel
theorem sourceP256L8214S1O0 : source (256,8214,1,0) = some P256L8214S1O0.box := by decide +kernel
theorem sourceP256L8255S0O0 : source (256,8255,0,0) = some P256L8255S0O0.box := by decide +kernel
theorem sourceP256L8255S1O0 : source (256,8255,1,0) = some P256L8255S1O0.box := by decide +kernel
theorem sourceP256L8255S2O0 : source (256,8255,2,0) = some P256L8255S2O0.box := by decide +kernel
theorem sourceP256L8258S0O0 : source (256,8258,0,0) = some P256L8258S0O0.box := by decide +kernel
theorem sourceP256L8390S0O0 : source (256,8390,0,0) = some P256L8390S0O0.box := by decide +kernel
theorem sourceP256L8392S2O0 : source (256,8392,2,0) = some P256L8392S2O0.box := by decide +kernel
theorem sourceP256L8392S4O0 : source (256,8392,4,0) = some P256L8392S4O0.box := by decide +kernel
theorem sourceP256L8392S5O0 : source (256,8392,5,0) = some P256L8392S5O0.box := by decide +kernel
theorem sourceP256L8392S6O0 : source (256,8392,6,0) = some P256L8392S6O0.box := by decide +kernel
theorem sourceP256L8621S0O0 : source (256,8621,0,0) = some P256L8621S0O0.box := by decide +kernel
theorem sourceP256L8621S2O0 : source (256,8621,2,0) = some P256L8621S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,7989,2,0) ∨ k = (256,7989,4,0) ∨ k = (256,7989,6,0) ∨ k = (256,8214,0,0) ∨ k = (256,8214,1,0) ∨ k = (256,8255,0,0) ∨ k = (256,8255,1,0) ∨ k = (256,8255,2,0) ∨ k = (256,8258,0,0) ∨ k = (256,8390,0,0) ∨ k = (256,8392,2,0) ∨ k = (256,8392,4,0) ∨ k = (256,8392,5,0) ∨ k = (256,8392,6,0) ∨ k = (256,8621,0,0) ∨ k = (256,8621,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L7989S2O0.box = b := Option.some.inj (sourceP256L7989S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L7989S2O0 p w inside
  · subst k
    have same : P256L7989S4O0.box = b := Option.some.inj (sourceP256L7989S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L7989S4O0 p w inside
  · subst k
    have same : P256L7989S6O0.box = b := Option.some.inj (sourceP256L7989S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L7989S6O0 p w inside
  · subst k
    have same : P256L8214S0O0.box = b := Option.some.inj (sourceP256L8214S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8214S0O0 p w inside
  · subst k
    have same : P256L8214S1O0.box = b := Option.some.inj (sourceP256L8214S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8214S1O0 p w inside
  · subst k
    have same : P256L8255S0O0.box = b := Option.some.inj (sourceP256L8255S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8255S0O0 p w inside
  · subst k
    have same : P256L8255S1O0.box = b := Option.some.inj (sourceP256L8255S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8255S1O0 p w inside
  · subst k
    have same : P256L8255S2O0.box = b := Option.some.inj (sourceP256L8255S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8255S2O0 p w inside
  · subst k
    have same : P256L8258S0O0.box = b := Option.some.inj (sourceP256L8258S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8258S0O0 p w inside
  · subst k
    have same : P256L8390S0O0.box = b := Option.some.inj (sourceP256L8390S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8390S0O0 p w inside
  · subst k
    have same : P256L8392S2O0.box = b := Option.some.inj (sourceP256L8392S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8392S2O0 p w inside
  · subst k
    have same : P256L8392S4O0.box = b := Option.some.inj (sourceP256L8392S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8392S4O0 p w inside
  · subst k
    have same : P256L8392S5O0.box = b := Option.some.inj (sourceP256L8392S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8392S5O0 p w inside
  · subst k
    have same : P256L8392S6O0.box = b := Option.some.inj (sourceP256L8392S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8392S6O0 p w inside
  · subst k
    have same : P256L8621S0O0.box = b := Option.some.inj (sourceP256L8621S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8621S0O0 p w inside
  · subst k
    have same : P256L8621S2O0.box = b := Option.some.inj (sourceP256L8621S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0017.rowP256L8621S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0017
