import Cloud.Route.Crop.AppliedLinksPart0382Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,10368,2,0),P382L10368S2O0.box),((382,10368,5,0),P382L10368S5O0.box),((382,10368,9,0),P382L10368S9O0.box),((382,10368,12,0),P382L10368S12O0.box),((382,10399,4,0),P382L10399S4O0.box),((382,10437,1,0),P382L10437S1O0.box),((382,10442,0,0),P382L10442S0O0.box),((382,10442,1,0),P382L10442S1O0.box),((382,10442,2,0),P382L10442S2O0.box),((382,10553,5,0),P382L10553S5O0.box),((382,10611,1,0),P382L10611S1O0.box),((382,10612,3,0),P382L10612S3O0.box),((382,10612,5,0),P382L10612S5O0.box),((382,10612,7,0),P382L10612S7O0.box),((382,10612,9,0),P382L10612S9O0.box),((382,10612,10,0),P382L10612S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L10368S2O0 : source (382,10368,2,0) = some P382L10368S2O0.box := by decide +kernel
theorem sourceP382L10368S5O0 : source (382,10368,5,0) = some P382L10368S5O0.box := by decide +kernel
theorem sourceP382L10368S9O0 : source (382,10368,9,0) = some P382L10368S9O0.box := by decide +kernel
theorem sourceP382L10368S12O0 : source (382,10368,12,0) = some P382L10368S12O0.box := by decide +kernel
theorem sourceP382L10399S4O0 : source (382,10399,4,0) = some P382L10399S4O0.box := by decide +kernel
theorem sourceP382L10437S1O0 : source (382,10437,1,0) = some P382L10437S1O0.box := by decide +kernel
theorem sourceP382L10442S0O0 : source (382,10442,0,0) = some P382L10442S0O0.box := by decide +kernel
theorem sourceP382L10442S1O0 : source (382,10442,1,0) = some P382L10442S1O0.box := by decide +kernel
theorem sourceP382L10442S2O0 : source (382,10442,2,0) = some P382L10442S2O0.box := by decide +kernel
theorem sourceP382L10553S5O0 : source (382,10553,5,0) = some P382L10553S5O0.box := by decide +kernel
theorem sourceP382L10611S1O0 : source (382,10611,1,0) = some P382L10611S1O0.box := by decide +kernel
theorem sourceP382L10612S3O0 : source (382,10612,3,0) = some P382L10612S3O0.box := by decide +kernel
theorem sourceP382L10612S5O0 : source (382,10612,5,0) = some P382L10612S5O0.box := by decide +kernel
theorem sourceP382L10612S7O0 : source (382,10612,7,0) = some P382L10612S7O0.box := by decide +kernel
theorem sourceP382L10612S9O0 : source (382,10612,9,0) = some P382L10612S9O0.box := by decide +kernel
theorem sourceP382L10612S10O0 : source (382,10612,10,0) = some P382L10612S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,10368,2,0) ∨ k = (382,10368,5,0) ∨ k = (382,10368,9,0) ∨ k = (382,10368,12,0) ∨ k = (382,10399,4,0) ∨ k = (382,10437,1,0) ∨ k = (382,10442,0,0) ∨ k = (382,10442,1,0) ∨ k = (382,10442,2,0) ∨ k = (382,10553,5,0) ∨ k = (382,10611,1,0) ∨ k = (382,10612,3,0) ∨ k = (382,10612,5,0) ∨ k = (382,10612,7,0) ∨ k = (382,10612,9,0) ∨ k = (382,10612,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L10368S2O0.box = b := Option.some.inj (sourceP382L10368S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10368S2O0 p w inside
  · subst k
    have same : P382L10368S5O0.box = b := Option.some.inj (sourceP382L10368S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10368S5O0 p w inside
  · subst k
    have same : P382L10368S9O0.box = b := Option.some.inj (sourceP382L10368S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10368S9O0 p w inside
  · subst k
    have same : P382L10368S12O0.box = b := Option.some.inj (sourceP382L10368S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10368S12O0 p w inside
  · subst k
    have same : P382L10399S4O0.box = b := Option.some.inj (sourceP382L10399S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10399S4O0 p w inside
  · subst k
    have same : P382L10437S1O0.box = b := Option.some.inj (sourceP382L10437S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10437S1O0 p w inside
  · subst k
    have same : P382L10442S0O0.box = b := Option.some.inj (sourceP382L10442S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10442S0O0 p w inside
  · subst k
    have same : P382L10442S1O0.box = b := Option.some.inj (sourceP382L10442S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10442S1O0 p w inside
  · subst k
    have same : P382L10442S2O0.box = b := Option.some.inj (sourceP382L10442S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10442S2O0 p w inside
  · subst k
    have same : P382L10553S5O0.box = b := Option.some.inj (sourceP382L10553S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10553S5O0 p w inside
  · subst k
    have same : P382L10611S1O0.box = b := Option.some.inj (sourceP382L10611S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10611S1O0 p w inside
  · subst k
    have same : P382L10612S3O0.box = b := Option.some.inj (sourceP382L10612S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10612S3O0 p w inside
  · subst k
    have same : P382L10612S5O0.box = b := Option.some.inj (sourceP382L10612S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10612S5O0 p w inside
  · subst k
    have same : P382L10612S7O0.box = b := Option.some.inj (sourceP382L10612S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10612S7O0 p w inside
  · subst k
    have same : P382L10612S9O0.box = b := Option.some.inj (sourceP382L10612S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10612S9O0 p w inside
  · subst k
    have same : P382L10612S10O0.box = b := Option.some.inj (sourceP382L10612S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0020.rowP382L10612S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0020
