import Cloud.Route.Crop.AppliedLinksPart0783Block0051
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,6522,17,0),P783L6522S17O0.box),((783,6522,21,0),P783L6522S21O0.box),((783,6522,24,0),P783L6522S24O0.box),((783,6522,25,0),P783L6522S25O0.box),((783,6522,26,0),P783L6522S26O0.box),((783,6522,27,0),P783L6522S27O0.box),((783,6522,31,0),P783L6522S31O0.box),((783,6532,0,0),P783L6532S0O0.box),((783,6532,1,0),P783L6532S1O0.box),((783,6532,2,0),P783L6532S2O0.box),((783,6532,3,0),P783L6532S3O0.box),((783,6532,4,0),P783L6532S4O0.box),((783,6532,5,0),P783L6532S5O0.box),((783,6532,6,0),P783L6532S6O0.box),((783,6706,0,0),P783L6706S0O0.box),((783,6706,1,0),P783L6706S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L6522S17O0 : source (783,6522,17,0) = some P783L6522S17O0.box := by decide +kernel
theorem sourceP783L6522S21O0 : source (783,6522,21,0) = some P783L6522S21O0.box := by decide +kernel
theorem sourceP783L6522S24O0 : source (783,6522,24,0) = some P783L6522S24O0.box := by decide +kernel
theorem sourceP783L6522S25O0 : source (783,6522,25,0) = some P783L6522S25O0.box := by decide +kernel
theorem sourceP783L6522S26O0 : source (783,6522,26,0) = some P783L6522S26O0.box := by decide +kernel
theorem sourceP783L6522S27O0 : source (783,6522,27,0) = some P783L6522S27O0.box := by decide +kernel
theorem sourceP783L6522S31O0 : source (783,6522,31,0) = some P783L6522S31O0.box := by decide +kernel
theorem sourceP783L6532S0O0 : source (783,6532,0,0) = some P783L6532S0O0.box := by decide +kernel
theorem sourceP783L6532S1O0 : source (783,6532,1,0) = some P783L6532S1O0.box := by decide +kernel
theorem sourceP783L6532S2O0 : source (783,6532,2,0) = some P783L6532S2O0.box := by decide +kernel
theorem sourceP783L6532S3O0 : source (783,6532,3,0) = some P783L6532S3O0.box := by decide +kernel
theorem sourceP783L6532S4O0 : source (783,6532,4,0) = some P783L6532S4O0.box := by decide +kernel
theorem sourceP783L6532S5O0 : source (783,6532,5,0) = some P783L6532S5O0.box := by decide +kernel
theorem sourceP783L6532S6O0 : source (783,6532,6,0) = some P783L6532S6O0.box := by decide +kernel
theorem sourceP783L6706S0O0 : source (783,6706,0,0) = some P783L6706S0O0.box := by decide +kernel
theorem sourceP783L6706S1O0 : source (783,6706,1,0) = some P783L6706S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,6522,17,0) ∨ k = (783,6522,21,0) ∨ k = (783,6522,24,0) ∨ k = (783,6522,25,0) ∨ k = (783,6522,26,0) ∨ k = (783,6522,27,0) ∨ k = (783,6522,31,0) ∨ k = (783,6532,0,0) ∨ k = (783,6532,1,0) ∨ k = (783,6532,2,0) ∨ k = (783,6532,3,0) ∨ k = (783,6532,4,0) ∨ k = (783,6532,5,0) ∨ k = (783,6532,6,0) ∨ k = (783,6706,0,0) ∨ k = (783,6706,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L6522S17O0.box = b := Option.some.inj (sourceP783L6522S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S17O0 p w inside
  · subst k
    have same : P783L6522S21O0.box = b := Option.some.inj (sourceP783L6522S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S21O0 p w inside
  · subst k
    have same : P783L6522S24O0.box = b := Option.some.inj (sourceP783L6522S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S24O0 p w inside
  · subst k
    have same : P783L6522S25O0.box = b := Option.some.inj (sourceP783L6522S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S25O0 p w inside
  · subst k
    have same : P783L6522S26O0.box = b := Option.some.inj (sourceP783L6522S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S26O0 p w inside
  · subst k
    have same : P783L6522S27O0.box = b := Option.some.inj (sourceP783L6522S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S27O0 p w inside
  · subst k
    have same : P783L6522S31O0.box = b := Option.some.inj (sourceP783L6522S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6522S31O0 p w inside
  · subst k
    have same : P783L6532S0O0.box = b := Option.some.inj (sourceP783L6532S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S0O0 p w inside
  · subst k
    have same : P783L6532S1O0.box = b := Option.some.inj (sourceP783L6532S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S1O0 p w inside
  · subst k
    have same : P783L6532S2O0.box = b := Option.some.inj (sourceP783L6532S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S2O0 p w inside
  · subst k
    have same : P783L6532S3O0.box = b := Option.some.inj (sourceP783L6532S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S3O0 p w inside
  · subst k
    have same : P783L6532S4O0.box = b := Option.some.inj (sourceP783L6532S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S4O0 p w inside
  · subst k
    have same : P783L6532S5O0.box = b := Option.some.inj (sourceP783L6532S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S5O0 p w inside
  · subst k
    have same : P783L6532S6O0.box = b := Option.some.inj (sourceP783L6532S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6532S6O0 p w inside
  · subst k
    have same : P783L6706S0O0.box = b := Option.some.inj (sourceP783L6706S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6706S0O0 p w inside
  · subst k
    have same : P783L6706S1O0.box = b := Option.some.inj (sourceP783L6706S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0051.rowP783L6706S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0051
