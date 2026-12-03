import Cloud.Route.Crop.AppliedLinksPart0256Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12343,1,0),P256L12343S1O0.box),((256,12343,4,0),P256L12343S4O0.box),((256,12353,1,0),P256L12353S1O0.box),((256,12353,2,0),P256L12353S2O0.box),((256,12353,3,0),P256L12353S3O0.box),((256,12542,0,0),P256L12542S0O0.box),((256,12544,5,0),P256L12544S5O0.box),((256,12550,0,0),P256L12550S0O0.box),((256,12550,1,0),P256L12550S1O0.box),((256,12550,2,0),P256L12550S2O0.box),((256,12550,3,0),P256L12550S3O0.box),((256,12550,4,0),P256L12550S4O0.box),((256,12550,5,0),P256L12550S5O0.box),((256,12550,6,0),P256L12550S6O0.box),((256,12550,7,0),P256L12550S7O0.box),((256,12720,0,0),P256L12720S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12343S1O0 : source (256,12343,1,0) = some P256L12343S1O0.box := by decide +kernel
theorem sourceP256L12343S4O0 : source (256,12343,4,0) = some P256L12343S4O0.box := by decide +kernel
theorem sourceP256L12353S1O0 : source (256,12353,1,0) = some P256L12353S1O0.box := by decide +kernel
theorem sourceP256L12353S2O0 : source (256,12353,2,0) = some P256L12353S2O0.box := by decide +kernel
theorem sourceP256L12353S3O0 : source (256,12353,3,0) = some P256L12353S3O0.box := by decide +kernel
theorem sourceP256L12542S0O0 : source (256,12542,0,0) = some P256L12542S0O0.box := by decide +kernel
theorem sourceP256L12544S5O0 : source (256,12544,5,0) = some P256L12544S5O0.box := by decide +kernel
theorem sourceP256L12550S0O0 : source (256,12550,0,0) = some P256L12550S0O0.box := by decide +kernel
theorem sourceP256L12550S1O0 : source (256,12550,1,0) = some P256L12550S1O0.box := by decide +kernel
theorem sourceP256L12550S2O0 : source (256,12550,2,0) = some P256L12550S2O0.box := by decide +kernel
theorem sourceP256L12550S3O0 : source (256,12550,3,0) = some P256L12550S3O0.box := by decide +kernel
theorem sourceP256L12550S4O0 : source (256,12550,4,0) = some P256L12550S4O0.box := by decide +kernel
theorem sourceP256L12550S5O0 : source (256,12550,5,0) = some P256L12550S5O0.box := by decide +kernel
theorem sourceP256L12550S6O0 : source (256,12550,6,0) = some P256L12550S6O0.box := by decide +kernel
theorem sourceP256L12550S7O0 : source (256,12550,7,0) = some P256L12550S7O0.box := by decide +kernel
theorem sourceP256L12720S0O0 : source (256,12720,0,0) = some P256L12720S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12343,1,0) ∨ k = (256,12343,4,0) ∨ k = (256,12353,1,0) ∨ k = (256,12353,2,0) ∨ k = (256,12353,3,0) ∨ k = (256,12542,0,0) ∨ k = (256,12544,5,0) ∨ k = (256,12550,0,0) ∨ k = (256,12550,1,0) ∨ k = (256,12550,2,0) ∨ k = (256,12550,3,0) ∨ k = (256,12550,4,0) ∨ k = (256,12550,5,0) ∨ k = (256,12550,6,0) ∨ k = (256,12550,7,0) ∨ k = (256,12720,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12343S1O0.box = b := Option.some.inj (sourceP256L12343S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12343S1O0 p w inside
  · subst k
    have same : P256L12343S4O0.box = b := Option.some.inj (sourceP256L12343S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12343S4O0 p w inside
  · subst k
    have same : P256L12353S1O0.box = b := Option.some.inj (sourceP256L12353S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12353S1O0 p w inside
  · subst k
    have same : P256L12353S2O0.box = b := Option.some.inj (sourceP256L12353S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12353S2O0 p w inside
  · subst k
    have same : P256L12353S3O0.box = b := Option.some.inj (sourceP256L12353S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12353S3O0 p w inside
  · subst k
    have same : P256L12542S0O0.box = b := Option.some.inj (sourceP256L12542S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12542S0O0 p w inside
  · subst k
    have same : P256L12544S5O0.box = b := Option.some.inj (sourceP256L12544S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12544S5O0 p w inside
  · subst k
    have same : P256L12550S0O0.box = b := Option.some.inj (sourceP256L12550S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S0O0 p w inside
  · subst k
    have same : P256L12550S1O0.box = b := Option.some.inj (sourceP256L12550S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S1O0 p w inside
  · subst k
    have same : P256L12550S2O0.box = b := Option.some.inj (sourceP256L12550S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S2O0 p w inside
  · subst k
    have same : P256L12550S3O0.box = b := Option.some.inj (sourceP256L12550S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S3O0 p w inside
  · subst k
    have same : P256L12550S4O0.box = b := Option.some.inj (sourceP256L12550S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S4O0 p w inside
  · subst k
    have same : P256L12550S5O0.box = b := Option.some.inj (sourceP256L12550S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S5O0 p w inside
  · subst k
    have same : P256L12550S6O0.box = b := Option.some.inj (sourceP256L12550S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S6O0 p w inside
  · subst k
    have same : P256L12550S7O0.box = b := Option.some.inj (sourceP256L12550S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12550S7O0 p w inside
  · subst k
    have same : P256L12720S0O0.box = b := Option.some.inj (sourceP256L12720S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0036.rowP256L12720S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0036
