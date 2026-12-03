import Cloud.Route.Crop.AppliedLinksPart0256Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,5807,0,0),P256L5807S0O0.box),((256,5807,1,0),P256L5807S1O0.box),((256,5807,4,0),P256L5807S4O0.box),((256,6139,0,0),P256L6139S0O0.box),((256,6405,0,0),P256L6405S0O0.box),((256,6405,1,0),P256L6405S1O0.box),((256,6405,2,0),P256L6405S2O0.box),((256,6405,4,0),P256L6405S4O0.box),((256,6405,5,0),P256L6405S5O0.box),((256,6405,6,0),P256L6405S6O0.box),((256,6405,7,0),P256L6405S7O0.box),((256,6405,8,0),P256L6405S8O0.box),((256,6405,9,0),P256L6405S9O0.box),((256,6405,11,0),P256L6405S11O0.box),((256,6405,12,0),P256L6405S12O0.box),((256,6405,13,0),P256L6405S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L5807S0O0 : source (256,5807,0,0) = some P256L5807S0O0.box := by decide +kernel
theorem sourceP256L5807S1O0 : source (256,5807,1,0) = some P256L5807S1O0.box := by decide +kernel
theorem sourceP256L5807S4O0 : source (256,5807,4,0) = some P256L5807S4O0.box := by decide +kernel
theorem sourceP256L6139S0O0 : source (256,6139,0,0) = some P256L6139S0O0.box := by decide +kernel
theorem sourceP256L6405S0O0 : source (256,6405,0,0) = some P256L6405S0O0.box := by decide +kernel
theorem sourceP256L6405S1O0 : source (256,6405,1,0) = some P256L6405S1O0.box := by decide +kernel
theorem sourceP256L6405S2O0 : source (256,6405,2,0) = some P256L6405S2O0.box := by decide +kernel
theorem sourceP256L6405S4O0 : source (256,6405,4,0) = some P256L6405S4O0.box := by decide +kernel
theorem sourceP256L6405S5O0 : source (256,6405,5,0) = some P256L6405S5O0.box := by decide +kernel
theorem sourceP256L6405S6O0 : source (256,6405,6,0) = some P256L6405S6O0.box := by decide +kernel
theorem sourceP256L6405S7O0 : source (256,6405,7,0) = some P256L6405S7O0.box := by decide +kernel
theorem sourceP256L6405S8O0 : source (256,6405,8,0) = some P256L6405S8O0.box := by decide +kernel
theorem sourceP256L6405S9O0 : source (256,6405,9,0) = some P256L6405S9O0.box := by decide +kernel
theorem sourceP256L6405S11O0 : source (256,6405,11,0) = some P256L6405S11O0.box := by decide +kernel
theorem sourceP256L6405S12O0 : source (256,6405,12,0) = some P256L6405S12O0.box := by decide +kernel
theorem sourceP256L6405S13O0 : source (256,6405,13,0) = some P256L6405S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,5807,0,0) ∨ k = (256,5807,1,0) ∨ k = (256,5807,4,0) ∨ k = (256,6139,0,0) ∨ k = (256,6405,0,0) ∨ k = (256,6405,1,0) ∨ k = (256,6405,2,0) ∨ k = (256,6405,4,0) ∨ k = (256,6405,5,0) ∨ k = (256,6405,6,0) ∨ k = (256,6405,7,0) ∨ k = (256,6405,8,0) ∨ k = (256,6405,9,0) ∨ k = (256,6405,11,0) ∨ k = (256,6405,12,0) ∨ k = (256,6405,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L5807S0O0.box = b := Option.some.inj (sourceP256L5807S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L5807S0O0 p w inside
  · subst k
    have same : P256L5807S1O0.box = b := Option.some.inj (sourceP256L5807S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L5807S1O0 p w inside
  · subst k
    have same : P256L5807S4O0.box = b := Option.some.inj (sourceP256L5807S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L5807S4O0 p w inside
  · subst k
    have same : P256L6139S0O0.box = b := Option.some.inj (sourceP256L6139S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6139S0O0 p w inside
  · subst k
    have same : P256L6405S0O0.box = b := Option.some.inj (sourceP256L6405S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S0O0 p w inside
  · subst k
    have same : P256L6405S1O0.box = b := Option.some.inj (sourceP256L6405S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S1O0 p w inside
  · subst k
    have same : P256L6405S2O0.box = b := Option.some.inj (sourceP256L6405S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S2O0 p w inside
  · subst k
    have same : P256L6405S4O0.box = b := Option.some.inj (sourceP256L6405S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S4O0 p w inside
  · subst k
    have same : P256L6405S5O0.box = b := Option.some.inj (sourceP256L6405S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S5O0 p w inside
  · subst k
    have same : P256L6405S6O0.box = b := Option.some.inj (sourceP256L6405S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S6O0 p w inside
  · subst k
    have same : P256L6405S7O0.box = b := Option.some.inj (sourceP256L6405S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S7O0 p w inside
  · subst k
    have same : P256L6405S8O0.box = b := Option.some.inj (sourceP256L6405S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S8O0 p w inside
  · subst k
    have same : P256L6405S9O0.box = b := Option.some.inj (sourceP256L6405S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S9O0 p w inside
  · subst k
    have same : P256L6405S11O0.box = b := Option.some.inj (sourceP256L6405S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S11O0 p w inside
  · subst k
    have same : P256L6405S12O0.box = b := Option.some.inj (sourceP256L6405S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S12O0 p w inside
  · subst k
    have same : P256L6405S13O0.box = b := Option.some.inj (sourceP256L6405S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0007.rowP256L6405S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0007
