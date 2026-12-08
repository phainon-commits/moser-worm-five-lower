import Cloud.Route.Crop.AppliedLinksPart0382Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,12593,1,0),P382L12593S1O0.box),((382,12593,2,0),P382L12593S2O0.box),((382,12593,3,0),P382L12593S3O0.box),((382,12593,4,0),P382L12593S4O0.box),((382,12593,5,0),P382L12593S5O0.box),((382,12625,0,0),P382L12625S0O0.box),((382,12625,1,0),P382L12625S1O0.box),((382,12625,2,0),P382L12625S2O0.box),((382,12639,0,0),P382L12639S0O0.box),((382,12639,1,0),P382L12639S1O0.box),((382,12639,2,0),P382L12639S2O0.box),((382,12639,3,0),P382L12639S3O0.box),((382,12639,4,0),P382L12639S4O0.box),((382,12639,5,0),P382L12639S5O0.box),((382,12640,0,0),P382L12640S0O0.box),((382,12640,1,0),P382L12640S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L12593S1O0 : source (382,12593,1,0) = some P382L12593S1O0.box := by decide +kernel
theorem sourceP382L12593S2O0 : source (382,12593,2,0) = some P382L12593S2O0.box := by decide +kernel
theorem sourceP382L12593S3O0 : source (382,12593,3,0) = some P382L12593S3O0.box := by decide +kernel
theorem sourceP382L12593S4O0 : source (382,12593,4,0) = some P382L12593S4O0.box := by decide +kernel
theorem sourceP382L12593S5O0 : source (382,12593,5,0) = some P382L12593S5O0.box := by decide +kernel
theorem sourceP382L12625S0O0 : source (382,12625,0,0) = some P382L12625S0O0.box := by decide +kernel
theorem sourceP382L12625S1O0 : source (382,12625,1,0) = some P382L12625S1O0.box := by decide +kernel
theorem sourceP382L12625S2O0 : source (382,12625,2,0) = some P382L12625S2O0.box := by decide +kernel
theorem sourceP382L12639S0O0 : source (382,12639,0,0) = some P382L12639S0O0.box := by decide +kernel
theorem sourceP382L12639S1O0 : source (382,12639,1,0) = some P382L12639S1O0.box := by decide +kernel
theorem sourceP382L12639S2O0 : source (382,12639,2,0) = some P382L12639S2O0.box := by decide +kernel
theorem sourceP382L12639S3O0 : source (382,12639,3,0) = some P382L12639S3O0.box := by decide +kernel
theorem sourceP382L12639S4O0 : source (382,12639,4,0) = some P382L12639S4O0.box := by decide +kernel
theorem sourceP382L12639S5O0 : source (382,12639,5,0) = some P382L12639S5O0.box := by decide +kernel
theorem sourceP382L12640S0O0 : source (382,12640,0,0) = some P382L12640S0O0.box := by decide +kernel
theorem sourceP382L12640S1O0 : source (382,12640,1,0) = some P382L12640S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,12593,1,0) ∨ k = (382,12593,2,0) ∨ k = (382,12593,3,0) ∨ k = (382,12593,4,0) ∨ k = (382,12593,5,0) ∨ k = (382,12625,0,0) ∨ k = (382,12625,1,0) ∨ k = (382,12625,2,0) ∨ k = (382,12639,0,0) ∨ k = (382,12639,1,0) ∨ k = (382,12639,2,0) ∨ k = (382,12639,3,0) ∨ k = (382,12639,4,0) ∨ k = (382,12639,5,0) ∨ k = (382,12640,0,0) ∨ k = (382,12640,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L12593S1O0.box = b := Option.some.inj (sourceP382L12593S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12593S1O0 p w inside
  · subst k
    have same : P382L12593S2O0.box = b := Option.some.inj (sourceP382L12593S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12593S2O0 p w inside
  · subst k
    have same : P382L12593S3O0.box = b := Option.some.inj (sourceP382L12593S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12593S3O0 p w inside
  · subst k
    have same : P382L12593S4O0.box = b := Option.some.inj (sourceP382L12593S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12593S4O0 p w inside
  · subst k
    have same : P382L12593S5O0.box = b := Option.some.inj (sourceP382L12593S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12593S5O0 p w inside
  · subst k
    have same : P382L12625S0O0.box = b := Option.some.inj (sourceP382L12625S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12625S0O0 p w inside
  · subst k
    have same : P382L12625S1O0.box = b := Option.some.inj (sourceP382L12625S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12625S1O0 p w inside
  · subst k
    have same : P382L12625S2O0.box = b := Option.some.inj (sourceP382L12625S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12625S2O0 p w inside
  · subst k
    have same : P382L12639S0O0.box = b := Option.some.inj (sourceP382L12639S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S0O0 p w inside
  · subst k
    have same : P382L12639S1O0.box = b := Option.some.inj (sourceP382L12639S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S1O0 p w inside
  · subst k
    have same : P382L12639S2O0.box = b := Option.some.inj (sourceP382L12639S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S2O0 p w inside
  · subst k
    have same : P382L12639S3O0.box = b := Option.some.inj (sourceP382L12639S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S3O0 p w inside
  · subst k
    have same : P382L12639S4O0.box = b := Option.some.inj (sourceP382L12639S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S4O0 p w inside
  · subst k
    have same : P382L12639S5O0.box = b := Option.some.inj (sourceP382L12639S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12639S5O0 p w inside
  · subst k
    have same : P382L12640S0O0.box = b := Option.some.inj (sourceP382L12640S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12640S0O0 p w inside
  · subst k
    have same : P382L12640S1O0.box = b := Option.some.inj (sourceP382L12640S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0024.rowP382L12640S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0024
