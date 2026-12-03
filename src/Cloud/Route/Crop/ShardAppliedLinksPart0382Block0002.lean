import Cloud.Route.Crop.AppliedLinksPart0382Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,149,2,0),P382L149S2O0.box),((382,149,3,0),P382L149S3O0.box),((382,149,6,0),P382L149S6O0.box),((382,149,7,0),P382L149S7O0.box),((382,149,8,0),P382L149S8O0.box),((382,150,0,0),P382L150S0O0.box),((382,150,1,0),P382L150S1O0.box),((382,150,4,0),P382L150S4O0.box),((382,150,5,0),P382L150S5O0.box),((382,159,6,0),P382L159S6O0.box),((382,159,7,0),P382L159S7O0.box),((382,160,0,0),P382L160S0O0.box),((382,160,1,0),P382L160S1O0.box),((382,160,5,0),P382L160S5O0.box),((382,160,6,0),P382L160S6O0.box),((382,229,0,0),P382L229S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L149S2O0 : source (382,149,2,0) = some P382L149S2O0.box := by decide +kernel
theorem sourceP382L149S3O0 : source (382,149,3,0) = some P382L149S3O0.box := by decide +kernel
theorem sourceP382L149S6O0 : source (382,149,6,0) = some P382L149S6O0.box := by decide +kernel
theorem sourceP382L149S7O0 : source (382,149,7,0) = some P382L149S7O0.box := by decide +kernel
theorem sourceP382L149S8O0 : source (382,149,8,0) = some P382L149S8O0.box := by decide +kernel
theorem sourceP382L150S0O0 : source (382,150,0,0) = some P382L150S0O0.box := by decide +kernel
theorem sourceP382L150S1O0 : source (382,150,1,0) = some P382L150S1O0.box := by decide +kernel
theorem sourceP382L150S4O0 : source (382,150,4,0) = some P382L150S4O0.box := by decide +kernel
theorem sourceP382L150S5O0 : source (382,150,5,0) = some P382L150S5O0.box := by decide +kernel
theorem sourceP382L159S6O0 : source (382,159,6,0) = some P382L159S6O0.box := by decide +kernel
theorem sourceP382L159S7O0 : source (382,159,7,0) = some P382L159S7O0.box := by decide +kernel
theorem sourceP382L160S0O0 : source (382,160,0,0) = some P382L160S0O0.box := by decide +kernel
theorem sourceP382L160S1O0 : source (382,160,1,0) = some P382L160S1O0.box := by decide +kernel
theorem sourceP382L160S5O0 : source (382,160,5,0) = some P382L160S5O0.box := by decide +kernel
theorem sourceP382L160S6O0 : source (382,160,6,0) = some P382L160S6O0.box := by decide +kernel
theorem sourceP382L229S0O0 : source (382,229,0,0) = some P382L229S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,149,2,0) ∨ k = (382,149,3,0) ∨ k = (382,149,6,0) ∨ k = (382,149,7,0) ∨ k = (382,149,8,0) ∨ k = (382,150,0,0) ∨ k = (382,150,1,0) ∨ k = (382,150,4,0) ∨ k = (382,150,5,0) ∨ k = (382,159,6,0) ∨ k = (382,159,7,0) ∨ k = (382,160,0,0) ∨ k = (382,160,1,0) ∨ k = (382,160,5,0) ∨ k = (382,160,6,0) ∨ k = (382,229,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L149S2O0.box = b := Option.some.inj (sourceP382L149S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L149S2O0 p w inside
  · subst k
    have same : P382L149S3O0.box = b := Option.some.inj (sourceP382L149S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L149S3O0 p w inside
  · subst k
    have same : P382L149S6O0.box = b := Option.some.inj (sourceP382L149S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L149S6O0 p w inside
  · subst k
    have same : P382L149S7O0.box = b := Option.some.inj (sourceP382L149S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L149S7O0 p w inside
  · subst k
    have same : P382L149S8O0.box = b := Option.some.inj (sourceP382L149S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L149S8O0 p w inside
  · subst k
    have same : P382L150S0O0.box = b := Option.some.inj (sourceP382L150S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L150S0O0 p w inside
  · subst k
    have same : P382L150S1O0.box = b := Option.some.inj (sourceP382L150S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L150S1O0 p w inside
  · subst k
    have same : P382L150S4O0.box = b := Option.some.inj (sourceP382L150S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L150S4O0 p w inside
  · subst k
    have same : P382L150S5O0.box = b := Option.some.inj (sourceP382L150S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L150S5O0 p w inside
  · subst k
    have same : P382L159S6O0.box = b := Option.some.inj (sourceP382L159S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L159S6O0 p w inside
  · subst k
    have same : P382L159S7O0.box = b := Option.some.inj (sourceP382L159S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L159S7O0 p w inside
  · subst k
    have same : P382L160S0O0.box = b := Option.some.inj (sourceP382L160S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L160S0O0 p w inside
  · subst k
    have same : P382L160S1O0.box = b := Option.some.inj (sourceP382L160S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L160S1O0 p w inside
  · subst k
    have same : P382L160S5O0.box = b := Option.some.inj (sourceP382L160S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L160S5O0 p w inside
  · subst k
    have same : P382L160S6O0.box = b := Option.some.inj (sourceP382L160S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L160S6O0 p w inside
  · subst k
    have same : P382L229S0O0.box = b := Option.some.inj (sourceP382L229S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0002.rowP382L229S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0002
