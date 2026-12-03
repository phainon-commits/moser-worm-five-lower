import Cloud.Route.Crop.AppliedLinksPart0655Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((655,3783,15,0),P655L3783S15O0.box),((655,3880,0,0),P655L3880S0O0.box),((655,3880,1,0),P655L3880S1O0.box),((655,3880,2,0),P655L3880S2O0.box),((655,3880,3,0),P655L3880S3O0.box),((655,3880,4,0),P655L3880S4O0.box),((655,3880,5,0),P655L3880S5O0.box),((655,3880,6,0),P655L3880S6O0.box),((655,3880,7,0),P655L3880S7O0.box),((655,3880,8,0),P655L3880S8O0.box),((655,3890,1,0),P655L3890S1O0.box),((655,3908,0,0),P655L3908S0O0.box),((655,3908,1,0),P655L3908S1O0.box),((655,3908,2,0),P655L3908S2O0.box),((655,3908,3,0),P655L3908S3O0.box),((655,3908,4,0),P655L3908S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP655L3783S15O0 : source (655,3783,15,0) = some P655L3783S15O0.box := by decide +kernel
theorem sourceP655L3880S0O0 : source (655,3880,0,0) = some P655L3880S0O0.box := by decide +kernel
theorem sourceP655L3880S1O0 : source (655,3880,1,0) = some P655L3880S1O0.box := by decide +kernel
theorem sourceP655L3880S2O0 : source (655,3880,2,0) = some P655L3880S2O0.box := by decide +kernel
theorem sourceP655L3880S3O0 : source (655,3880,3,0) = some P655L3880S3O0.box := by decide +kernel
theorem sourceP655L3880S4O0 : source (655,3880,4,0) = some P655L3880S4O0.box := by decide +kernel
theorem sourceP655L3880S5O0 : source (655,3880,5,0) = some P655L3880S5O0.box := by decide +kernel
theorem sourceP655L3880S6O0 : source (655,3880,6,0) = some P655L3880S6O0.box := by decide +kernel
theorem sourceP655L3880S7O0 : source (655,3880,7,0) = some P655L3880S7O0.box := by decide +kernel
theorem sourceP655L3880S8O0 : source (655,3880,8,0) = some P655L3880S8O0.box := by decide +kernel
theorem sourceP655L3890S1O0 : source (655,3890,1,0) = some P655L3890S1O0.box := by decide +kernel
theorem sourceP655L3908S0O0 : source (655,3908,0,0) = some P655L3908S0O0.box := by decide +kernel
theorem sourceP655L3908S1O0 : source (655,3908,1,0) = some P655L3908S1O0.box := by decide +kernel
theorem sourceP655L3908S2O0 : source (655,3908,2,0) = some P655L3908S2O0.box := by decide +kernel
theorem sourceP655L3908S3O0 : source (655,3908,3,0) = some P655L3908S3O0.box := by decide +kernel
theorem sourceP655L3908S4O0 : source (655,3908,4,0) = some P655L3908S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (655,3783,15,0) ∨ k = (655,3880,0,0) ∨ k = (655,3880,1,0) ∨ k = (655,3880,2,0) ∨ k = (655,3880,3,0) ∨ k = (655,3880,4,0) ∨ k = (655,3880,5,0) ∨ k = (655,3880,6,0) ∨ k = (655,3880,7,0) ∨ k = (655,3880,8,0) ∨ k = (655,3890,1,0) ∨ k = (655,3908,0,0) ∨ k = (655,3908,1,0) ∨ k = (655,3908,2,0) ∨ k = (655,3908,3,0) ∨ k = (655,3908,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0655.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P655L3783S15O0.box = b := Option.some.inj (sourceP655L3783S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3783S15O0 p w inside
  · subst k
    have same : P655L3880S0O0.box = b := Option.some.inj (sourceP655L3880S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S0O0 p w inside
  · subst k
    have same : P655L3880S1O0.box = b := Option.some.inj (sourceP655L3880S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S1O0 p w inside
  · subst k
    have same : P655L3880S2O0.box = b := Option.some.inj (sourceP655L3880S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S2O0 p w inside
  · subst k
    have same : P655L3880S3O0.box = b := Option.some.inj (sourceP655L3880S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S3O0 p w inside
  · subst k
    have same : P655L3880S4O0.box = b := Option.some.inj (sourceP655L3880S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S4O0 p w inside
  · subst k
    have same : P655L3880S5O0.box = b := Option.some.inj (sourceP655L3880S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S5O0 p w inside
  · subst k
    have same : P655L3880S6O0.box = b := Option.some.inj (sourceP655L3880S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S6O0 p w inside
  · subst k
    have same : P655L3880S7O0.box = b := Option.some.inj (sourceP655L3880S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S7O0 p w inside
  · subst k
    have same : P655L3880S8O0.box = b := Option.some.inj (sourceP655L3880S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3880S8O0 p w inside
  · subst k
    have same : P655L3890S1O0.box = b := Option.some.inj (sourceP655L3890S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3890S1O0 p w inside
  · subst k
    have same : P655L3908S0O0.box = b := Option.some.inj (sourceP655L3908S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3908S0O0 p w inside
  · subst k
    have same : P655L3908S1O0.box = b := Option.some.inj (sourceP655L3908S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3908S1O0 p w inside
  · subst k
    have same : P655L3908S2O0.box = b := Option.some.inj (sourceP655L3908S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3908S2O0 p w inside
  · subst k
    have same : P655L3908S3O0.box = b := Option.some.inj (sourceP655L3908S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3908S3O0 p w inside
  · subst k
    have same : P655L3908S4O0.box = b := Option.some.inj (sourceP655L3908S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0655Block0003.rowP655L3908S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0655Block0003
