import Cloud.Route.Crop.AppliedLinksPart0382Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,129,2,0),P382L129S2O0.box),((382,129,3,0),P382L129S3O0.box),((382,132,0,0),P382L132S0O0.box),((382,132,1,0),P382L132S1O0.box),((382,132,3,0),P382L132S3O0.box),((382,132,7,0),P382L132S7O0.box),((382,148,0,0),P382L148S0O0.box),((382,148,1,0),P382L148S1O0.box),((382,148,3,0),P382L148S3O0.box),((382,148,5,0),P382L148S5O0.box),((382,148,7,0),P382L148S7O0.box),((382,148,9,0),P382L148S9O0.box),((382,148,10,0),P382L148S10O0.box),((382,148,11,0),P382L148S11O0.box),((382,149,0,0),P382L149S0O0.box),((382,149,1,0),P382L149S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L129S2O0 : source (382,129,2,0) = some P382L129S2O0.box := by decide +kernel
theorem sourceP382L129S3O0 : source (382,129,3,0) = some P382L129S3O0.box := by decide +kernel
theorem sourceP382L132S0O0 : source (382,132,0,0) = some P382L132S0O0.box := by decide +kernel
theorem sourceP382L132S1O0 : source (382,132,1,0) = some P382L132S1O0.box := by decide +kernel
theorem sourceP382L132S3O0 : source (382,132,3,0) = some P382L132S3O0.box := by decide +kernel
theorem sourceP382L132S7O0 : source (382,132,7,0) = some P382L132S7O0.box := by decide +kernel
theorem sourceP382L148S0O0 : source (382,148,0,0) = some P382L148S0O0.box := by decide +kernel
theorem sourceP382L148S1O0 : source (382,148,1,0) = some P382L148S1O0.box := by decide +kernel
theorem sourceP382L148S3O0 : source (382,148,3,0) = some P382L148S3O0.box := by decide +kernel
theorem sourceP382L148S5O0 : source (382,148,5,0) = some P382L148S5O0.box := by decide +kernel
theorem sourceP382L148S7O0 : source (382,148,7,0) = some P382L148S7O0.box := by decide +kernel
theorem sourceP382L148S9O0 : source (382,148,9,0) = some P382L148S9O0.box := by decide +kernel
theorem sourceP382L148S10O0 : source (382,148,10,0) = some P382L148S10O0.box := by decide +kernel
theorem sourceP382L148S11O0 : source (382,148,11,0) = some P382L148S11O0.box := by decide +kernel
theorem sourceP382L149S0O0 : source (382,149,0,0) = some P382L149S0O0.box := by decide +kernel
theorem sourceP382L149S1O0 : source (382,149,1,0) = some P382L149S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,129,2,0) ∨ k = (382,129,3,0) ∨ k = (382,132,0,0) ∨ k = (382,132,1,0) ∨ k = (382,132,3,0) ∨ k = (382,132,7,0) ∨ k = (382,148,0,0) ∨ k = (382,148,1,0) ∨ k = (382,148,3,0) ∨ k = (382,148,5,0) ∨ k = (382,148,7,0) ∨ k = (382,148,9,0) ∨ k = (382,148,10,0) ∨ k = (382,148,11,0) ∨ k = (382,149,0,0) ∨ k = (382,149,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L129S2O0.box = b := Option.some.inj (sourceP382L129S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L129S2O0 p w inside
  · subst k
    have same : P382L129S3O0.box = b := Option.some.inj (sourceP382L129S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L129S3O0 p w inside
  · subst k
    have same : P382L132S0O0.box = b := Option.some.inj (sourceP382L132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L132S0O0 p w inside
  · subst k
    have same : P382L132S1O0.box = b := Option.some.inj (sourceP382L132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L132S1O0 p w inside
  · subst k
    have same : P382L132S3O0.box = b := Option.some.inj (sourceP382L132S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L132S3O0 p w inside
  · subst k
    have same : P382L132S7O0.box = b := Option.some.inj (sourceP382L132S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L132S7O0 p w inside
  · subst k
    have same : P382L148S0O0.box = b := Option.some.inj (sourceP382L148S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S0O0 p w inside
  · subst k
    have same : P382L148S1O0.box = b := Option.some.inj (sourceP382L148S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S1O0 p w inside
  · subst k
    have same : P382L148S3O0.box = b := Option.some.inj (sourceP382L148S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S3O0 p w inside
  · subst k
    have same : P382L148S5O0.box = b := Option.some.inj (sourceP382L148S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S5O0 p w inside
  · subst k
    have same : P382L148S7O0.box = b := Option.some.inj (sourceP382L148S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S7O0 p w inside
  · subst k
    have same : P382L148S9O0.box = b := Option.some.inj (sourceP382L148S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S9O0 p w inside
  · subst k
    have same : P382L148S10O0.box = b := Option.some.inj (sourceP382L148S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S10O0 p w inside
  · subst k
    have same : P382L148S11O0.box = b := Option.some.inj (sourceP382L148S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L148S11O0 p w inside
  · subst k
    have same : P382L149S0O0.box = b := Option.some.inj (sourceP382L149S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L149S0O0 p w inside
  · subst k
    have same : P382L149S1O0.box = b := Option.some.inj (sourceP382L149S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0001.rowP382L149S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0001
