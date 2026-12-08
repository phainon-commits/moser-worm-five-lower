import Cloud.Route.Crop.AppliedLinksPart0382Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,10105,9,0),P382L10105S9O0.box),((382,10127,2,0),P382L10127S2O0.box),((382,10127,4,0),P382L10127S4O0.box),((382,10132,1,0),P382L10132S1O0.box),((382,10132,2,0),P382L10132S2O0.box),((382,10132,3,0),P382L10132S3O0.box),((382,10132,4,0),P382L10132S4O0.box),((382,10132,5,0),P382L10132S5O0.box),((382,10134,1,0),P382L10134S1O0.box),((382,10134,2,0),P382L10134S2O0.box),((382,10134,3,0),P382L10134S3O0.box),((382,10134,4,0),P382L10134S4O0.box),((382,10134,5,0),P382L10134S5O0.box),((382,10134,10,0),P382L10134S10O0.box),((382,10134,12,0),P382L10134S12O0.box),((382,10355,5,0),P382L10355S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L10105S9O0 : source (382,10105,9,0) = some P382L10105S9O0.box := by decide +kernel
theorem sourceP382L10127S2O0 : source (382,10127,2,0) = some P382L10127S2O0.box := by decide +kernel
theorem sourceP382L10127S4O0 : source (382,10127,4,0) = some P382L10127S4O0.box := by decide +kernel
theorem sourceP382L10132S1O0 : source (382,10132,1,0) = some P382L10132S1O0.box := by decide +kernel
theorem sourceP382L10132S2O0 : source (382,10132,2,0) = some P382L10132S2O0.box := by decide +kernel
theorem sourceP382L10132S3O0 : source (382,10132,3,0) = some P382L10132S3O0.box := by decide +kernel
theorem sourceP382L10132S4O0 : source (382,10132,4,0) = some P382L10132S4O0.box := by decide +kernel
theorem sourceP382L10132S5O0 : source (382,10132,5,0) = some P382L10132S5O0.box := by decide +kernel
theorem sourceP382L10134S1O0 : source (382,10134,1,0) = some P382L10134S1O0.box := by decide +kernel
theorem sourceP382L10134S2O0 : source (382,10134,2,0) = some P382L10134S2O0.box := by decide +kernel
theorem sourceP382L10134S3O0 : source (382,10134,3,0) = some P382L10134S3O0.box := by decide +kernel
theorem sourceP382L10134S4O0 : source (382,10134,4,0) = some P382L10134S4O0.box := by decide +kernel
theorem sourceP382L10134S5O0 : source (382,10134,5,0) = some P382L10134S5O0.box := by decide +kernel
theorem sourceP382L10134S10O0 : source (382,10134,10,0) = some P382L10134S10O0.box := by decide +kernel
theorem sourceP382L10134S12O0 : source (382,10134,12,0) = some P382L10134S12O0.box := by decide +kernel
theorem sourceP382L10355S5O0 : source (382,10355,5,0) = some P382L10355S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,10105,9,0) ∨ k = (382,10127,2,0) ∨ k = (382,10127,4,0) ∨ k = (382,10132,1,0) ∨ k = (382,10132,2,0) ∨ k = (382,10132,3,0) ∨ k = (382,10132,4,0) ∨ k = (382,10132,5,0) ∨ k = (382,10134,1,0) ∨ k = (382,10134,2,0) ∨ k = (382,10134,3,0) ∨ k = (382,10134,4,0) ∨ k = (382,10134,5,0) ∨ k = (382,10134,10,0) ∨ k = (382,10134,12,0) ∨ k = (382,10355,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L10105S9O0.box = b := Option.some.inj (sourceP382L10105S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10105S9O0 p w inside
  · subst k
    have same : P382L10127S2O0.box = b := Option.some.inj (sourceP382L10127S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10127S2O0 p w inside
  · subst k
    have same : P382L10127S4O0.box = b := Option.some.inj (sourceP382L10127S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10127S4O0 p w inside
  · subst k
    have same : P382L10132S1O0.box = b := Option.some.inj (sourceP382L10132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10132S1O0 p w inside
  · subst k
    have same : P382L10132S2O0.box = b := Option.some.inj (sourceP382L10132S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10132S2O0 p w inside
  · subst k
    have same : P382L10132S3O0.box = b := Option.some.inj (sourceP382L10132S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10132S3O0 p w inside
  · subst k
    have same : P382L10132S4O0.box = b := Option.some.inj (sourceP382L10132S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10132S4O0 p w inside
  · subst k
    have same : P382L10132S5O0.box = b := Option.some.inj (sourceP382L10132S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10132S5O0 p w inside
  · subst k
    have same : P382L10134S1O0.box = b := Option.some.inj (sourceP382L10134S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S1O0 p w inside
  · subst k
    have same : P382L10134S2O0.box = b := Option.some.inj (sourceP382L10134S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S2O0 p w inside
  · subst k
    have same : P382L10134S3O0.box = b := Option.some.inj (sourceP382L10134S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S3O0 p w inside
  · subst k
    have same : P382L10134S4O0.box = b := Option.some.inj (sourceP382L10134S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S4O0 p w inside
  · subst k
    have same : P382L10134S5O0.box = b := Option.some.inj (sourceP382L10134S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S5O0 p w inside
  · subst k
    have same : P382L10134S10O0.box = b := Option.some.inj (sourceP382L10134S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S10O0 p w inside
  · subst k
    have same : P382L10134S12O0.box = b := Option.some.inj (sourceP382L10134S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10134S12O0 p w inside
  · subst k
    have same : P382L10355S5O0.box = b := Option.some.inj (sourceP382L10355S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0019.rowP382L10355S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0019
