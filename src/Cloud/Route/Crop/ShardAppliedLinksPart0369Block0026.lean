import Cloud.Route.Crop.AppliedLinksPart0369Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3629,0,0),P369L3629S0O0.box),((369,3629,1,0),P369L3629S1O0.box),((369,3630,0,0),P369L3630S0O0.box),((369,3630,1,0),P369L3630S1O0.box),((369,3653,2,0),P369L3653S2O0.box),((369,3653,3,0),P369L3653S3O0.box),((369,3653,4,0),P369L3653S4O0.box),((369,3653,5,0),P369L3653S5O0.box),((369,3668,1,0),P369L3668S1O0.box),((369,3668,5,0),P369L3668S5O0.box),((369,3668,7,0),P369L3668S7O0.box),((369,3676,4,0),P369L3676S4O0.box),((369,3676,5,0),P369L3676S5O0.box),((369,3677,1,0),P369L3677S1O0.box),((369,3677,2,0),P369L3677S2O0.box),((369,3677,3,0),P369L3677S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3629S0O0 : source (369,3629,0,0) = some P369L3629S0O0.box := by decide +kernel
theorem sourceP369L3629S1O0 : source (369,3629,1,0) = some P369L3629S1O0.box := by decide +kernel
theorem sourceP369L3630S0O0 : source (369,3630,0,0) = some P369L3630S0O0.box := by decide +kernel
theorem sourceP369L3630S1O0 : source (369,3630,1,0) = some P369L3630S1O0.box := by decide +kernel
theorem sourceP369L3653S2O0 : source (369,3653,2,0) = some P369L3653S2O0.box := by decide +kernel
theorem sourceP369L3653S3O0 : source (369,3653,3,0) = some P369L3653S3O0.box := by decide +kernel
theorem sourceP369L3653S4O0 : source (369,3653,4,0) = some P369L3653S4O0.box := by decide +kernel
theorem sourceP369L3653S5O0 : source (369,3653,5,0) = some P369L3653S5O0.box := by decide +kernel
theorem sourceP369L3668S1O0 : source (369,3668,1,0) = some P369L3668S1O0.box := by decide +kernel
theorem sourceP369L3668S5O0 : source (369,3668,5,0) = some P369L3668S5O0.box := by decide +kernel
theorem sourceP369L3668S7O0 : source (369,3668,7,0) = some P369L3668S7O0.box := by decide +kernel
theorem sourceP369L3676S4O0 : source (369,3676,4,0) = some P369L3676S4O0.box := by decide +kernel
theorem sourceP369L3676S5O0 : source (369,3676,5,0) = some P369L3676S5O0.box := by decide +kernel
theorem sourceP369L3677S1O0 : source (369,3677,1,0) = some P369L3677S1O0.box := by decide +kernel
theorem sourceP369L3677S2O0 : source (369,3677,2,0) = some P369L3677S2O0.box := by decide +kernel
theorem sourceP369L3677S3O0 : source (369,3677,3,0) = some P369L3677S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3629,0,0) ∨ k = (369,3629,1,0) ∨ k = (369,3630,0,0) ∨ k = (369,3630,1,0) ∨ k = (369,3653,2,0) ∨ k = (369,3653,3,0) ∨ k = (369,3653,4,0) ∨ k = (369,3653,5,0) ∨ k = (369,3668,1,0) ∨ k = (369,3668,5,0) ∨ k = (369,3668,7,0) ∨ k = (369,3676,4,0) ∨ k = (369,3676,5,0) ∨ k = (369,3677,1,0) ∨ k = (369,3677,2,0) ∨ k = (369,3677,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3629S0O0.box = b := Option.some.inj (sourceP369L3629S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3629S0O0 p w inside
  · subst k
    have same : P369L3629S1O0.box = b := Option.some.inj (sourceP369L3629S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3629S1O0 p w inside
  · subst k
    have same : P369L3630S0O0.box = b := Option.some.inj (sourceP369L3630S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3630S0O0 p w inside
  · subst k
    have same : P369L3630S1O0.box = b := Option.some.inj (sourceP369L3630S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3630S1O0 p w inside
  · subst k
    have same : P369L3653S2O0.box = b := Option.some.inj (sourceP369L3653S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3653S2O0 p w inside
  · subst k
    have same : P369L3653S3O0.box = b := Option.some.inj (sourceP369L3653S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3653S3O0 p w inside
  · subst k
    have same : P369L3653S4O0.box = b := Option.some.inj (sourceP369L3653S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3653S4O0 p w inside
  · subst k
    have same : P369L3653S5O0.box = b := Option.some.inj (sourceP369L3653S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3653S5O0 p w inside
  · subst k
    have same : P369L3668S1O0.box = b := Option.some.inj (sourceP369L3668S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3668S1O0 p w inside
  · subst k
    have same : P369L3668S5O0.box = b := Option.some.inj (sourceP369L3668S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3668S5O0 p w inside
  · subst k
    have same : P369L3668S7O0.box = b := Option.some.inj (sourceP369L3668S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3668S7O0 p w inside
  · subst k
    have same : P369L3676S4O0.box = b := Option.some.inj (sourceP369L3676S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3676S4O0 p w inside
  · subst k
    have same : P369L3676S5O0.box = b := Option.some.inj (sourceP369L3676S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3676S5O0 p w inside
  · subst k
    have same : P369L3677S1O0.box = b := Option.some.inj (sourceP369L3677S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3677S1O0 p w inside
  · subst k
    have same : P369L3677S2O0.box = b := Option.some.inj (sourceP369L3677S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3677S2O0 p w inside
  · subst k
    have same : P369L3677S3O0.box = b := Option.some.inj (sourceP369L3677S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0026.rowP369L3677S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0026
