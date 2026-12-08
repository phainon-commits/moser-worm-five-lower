import Cloud.Route.Crop.AppliedLinksPart0113Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3431,3,0),P113L3431S3O0.box),((113,3431,5,0),P113L3431S5O0.box),((113,3513,1,0),P113L3513S1O0.box),((113,3513,2,0),P113L3513S2O0.box),((113,3513,3,0),P113L3513S3O0.box),((113,3513,4,0),P113L3513S4O0.box),((113,3513,5,0),P113L3513S5O0.box),((113,3513,8,0),P113L3513S8O0.box),((113,3513,9,0),P113L3513S9O0.box),((113,3631,1,0),P113L3631S1O0.box),((113,3631,3,0),P113L3631S3O0.box),((113,3631,4,0),P113L3631S4O0.box),((113,3631,5,0),P113L3631S5O0.box),((113,3631,6,0),P113L3631S6O0.box),((113,3632,4,0),P113L3632S4O0.box),((113,3632,7,0),P113L3632S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3431S3O0 : source (113,3431,3,0) = some P113L3431S3O0.box := by decide +kernel
theorem sourceP113L3431S5O0 : source (113,3431,5,0) = some P113L3431S5O0.box := by decide +kernel
theorem sourceP113L3513S1O0 : source (113,3513,1,0) = some P113L3513S1O0.box := by decide +kernel
theorem sourceP113L3513S2O0 : source (113,3513,2,0) = some P113L3513S2O0.box := by decide +kernel
theorem sourceP113L3513S3O0 : source (113,3513,3,0) = some P113L3513S3O0.box := by decide +kernel
theorem sourceP113L3513S4O0 : source (113,3513,4,0) = some P113L3513S4O0.box := by decide +kernel
theorem sourceP113L3513S5O0 : source (113,3513,5,0) = some P113L3513S5O0.box := by decide +kernel
theorem sourceP113L3513S8O0 : source (113,3513,8,0) = some P113L3513S8O0.box := by decide +kernel
theorem sourceP113L3513S9O0 : source (113,3513,9,0) = some P113L3513S9O0.box := by decide +kernel
theorem sourceP113L3631S1O0 : source (113,3631,1,0) = some P113L3631S1O0.box := by decide +kernel
theorem sourceP113L3631S3O0 : source (113,3631,3,0) = some P113L3631S3O0.box := by decide +kernel
theorem sourceP113L3631S4O0 : source (113,3631,4,0) = some P113L3631S4O0.box := by decide +kernel
theorem sourceP113L3631S5O0 : source (113,3631,5,0) = some P113L3631S5O0.box := by decide +kernel
theorem sourceP113L3631S6O0 : source (113,3631,6,0) = some P113L3631S6O0.box := by decide +kernel
theorem sourceP113L3632S4O0 : source (113,3632,4,0) = some P113L3632S4O0.box := by decide +kernel
theorem sourceP113L3632S7O0 : source (113,3632,7,0) = some P113L3632S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3431,3,0) ∨ k = (113,3431,5,0) ∨ k = (113,3513,1,0) ∨ k = (113,3513,2,0) ∨ k = (113,3513,3,0) ∨ k = (113,3513,4,0) ∨ k = (113,3513,5,0) ∨ k = (113,3513,8,0) ∨ k = (113,3513,9,0) ∨ k = (113,3631,1,0) ∨ k = (113,3631,3,0) ∨ k = (113,3631,4,0) ∨ k = (113,3631,5,0) ∨ k = (113,3631,6,0) ∨ k = (113,3632,4,0) ∨ k = (113,3632,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3431S3O0.box = b := Option.some.inj (sourceP113L3431S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3431S3O0 p w inside
  · subst k
    have same : P113L3431S5O0.box = b := Option.some.inj (sourceP113L3431S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3431S5O0 p w inside
  · subst k
    have same : P113L3513S1O0.box = b := Option.some.inj (sourceP113L3513S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S1O0 p w inside
  · subst k
    have same : P113L3513S2O0.box = b := Option.some.inj (sourceP113L3513S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S2O0 p w inside
  · subst k
    have same : P113L3513S3O0.box = b := Option.some.inj (sourceP113L3513S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S3O0 p w inside
  · subst k
    have same : P113L3513S4O0.box = b := Option.some.inj (sourceP113L3513S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S4O0 p w inside
  · subst k
    have same : P113L3513S5O0.box = b := Option.some.inj (sourceP113L3513S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S5O0 p w inside
  · subst k
    have same : P113L3513S8O0.box = b := Option.some.inj (sourceP113L3513S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S8O0 p w inside
  · subst k
    have same : P113L3513S9O0.box = b := Option.some.inj (sourceP113L3513S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3513S9O0 p w inside
  · subst k
    have same : P113L3631S1O0.box = b := Option.some.inj (sourceP113L3631S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3631S1O0 p w inside
  · subst k
    have same : P113L3631S3O0.box = b := Option.some.inj (sourceP113L3631S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3631S3O0 p w inside
  · subst k
    have same : P113L3631S4O0.box = b := Option.some.inj (sourceP113L3631S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3631S4O0 p w inside
  · subst k
    have same : P113L3631S5O0.box = b := Option.some.inj (sourceP113L3631S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3631S5O0 p w inside
  · subst k
    have same : P113L3631S6O0.box = b := Option.some.inj (sourceP113L3631S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3631S6O0 p w inside
  · subst k
    have same : P113L3632S4O0.box = b := Option.some.inj (sourceP113L3632S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3632S4O0 p w inside
  · subst k
    have same : P113L3632S7O0.box = b := Option.some.inj (sourceP113L3632S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0030.rowP113L3632S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0030
