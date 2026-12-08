import Cloud.Route.Crop.AppliedLinksPart0382Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,3674,6,0),P382L3674S6O0.box),((382,3674,7,0),P382L3674S7O0.box),((382,3674,11,0),P382L3674S11O0.box),((382,3674,12,0),P382L3674S12O0.box),((382,3683,5,0),P382L3683S5O0.box),((382,3683,6,0),P382L3683S6O0.box),((382,3683,8,0),P382L3683S8O0.box),((382,3683,15,0),P382L3683S15O0.box),((382,3696,1,0),P382L3696S1O0.box),((382,3697,2,0),P382L3697S2O0.box),((382,3708,3,0),P382L3708S3O0.box),((382,3711,4,0),P382L3711S4O0.box),((382,3711,6,0),P382L3711S6O0.box),((382,3711,7,0),P382L3711S7O0.box),((382,3711,12,0),P382L3711S12O0.box),((382,3711,13,0),P382L3711S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L3674S6O0 : source (382,3674,6,0) = some P382L3674S6O0.box := by decide +kernel
theorem sourceP382L3674S7O0 : source (382,3674,7,0) = some P382L3674S7O0.box := by decide +kernel
theorem sourceP382L3674S11O0 : source (382,3674,11,0) = some P382L3674S11O0.box := by decide +kernel
theorem sourceP382L3674S12O0 : source (382,3674,12,0) = some P382L3674S12O0.box := by decide +kernel
theorem sourceP382L3683S5O0 : source (382,3683,5,0) = some P382L3683S5O0.box := by decide +kernel
theorem sourceP382L3683S6O0 : source (382,3683,6,0) = some P382L3683S6O0.box := by decide +kernel
theorem sourceP382L3683S8O0 : source (382,3683,8,0) = some P382L3683S8O0.box := by decide +kernel
theorem sourceP382L3683S15O0 : source (382,3683,15,0) = some P382L3683S15O0.box := by decide +kernel
theorem sourceP382L3696S1O0 : source (382,3696,1,0) = some P382L3696S1O0.box := by decide +kernel
theorem sourceP382L3697S2O0 : source (382,3697,2,0) = some P382L3697S2O0.box := by decide +kernel
theorem sourceP382L3708S3O0 : source (382,3708,3,0) = some P382L3708S3O0.box := by decide +kernel
theorem sourceP382L3711S4O0 : source (382,3711,4,0) = some P382L3711S4O0.box := by decide +kernel
theorem sourceP382L3711S6O0 : source (382,3711,6,0) = some P382L3711S6O0.box := by decide +kernel
theorem sourceP382L3711S7O0 : source (382,3711,7,0) = some P382L3711S7O0.box := by decide +kernel
theorem sourceP382L3711S12O0 : source (382,3711,12,0) = some P382L3711S12O0.box := by decide +kernel
theorem sourceP382L3711S13O0 : source (382,3711,13,0) = some P382L3711S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,3674,6,0) ∨ k = (382,3674,7,0) ∨ k = (382,3674,11,0) ∨ k = (382,3674,12,0) ∨ k = (382,3683,5,0) ∨ k = (382,3683,6,0) ∨ k = (382,3683,8,0) ∨ k = (382,3683,15,0) ∨ k = (382,3696,1,0) ∨ k = (382,3697,2,0) ∨ k = (382,3708,3,0) ∨ k = (382,3711,4,0) ∨ k = (382,3711,6,0) ∨ k = (382,3711,7,0) ∨ k = (382,3711,12,0) ∨ k = (382,3711,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L3674S6O0.box = b := Option.some.inj (sourceP382L3674S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3674S6O0 p w inside
  · subst k
    have same : P382L3674S7O0.box = b := Option.some.inj (sourceP382L3674S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3674S7O0 p w inside
  · subst k
    have same : P382L3674S11O0.box = b := Option.some.inj (sourceP382L3674S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3674S11O0 p w inside
  · subst k
    have same : P382L3674S12O0.box = b := Option.some.inj (sourceP382L3674S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3674S12O0 p w inside
  · subst k
    have same : P382L3683S5O0.box = b := Option.some.inj (sourceP382L3683S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3683S5O0 p w inside
  · subst k
    have same : P382L3683S6O0.box = b := Option.some.inj (sourceP382L3683S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3683S6O0 p w inside
  · subst k
    have same : P382L3683S8O0.box = b := Option.some.inj (sourceP382L3683S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3683S8O0 p w inside
  · subst k
    have same : P382L3683S15O0.box = b := Option.some.inj (sourceP382L3683S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3683S15O0 p w inside
  · subst k
    have same : P382L3696S1O0.box = b := Option.some.inj (sourceP382L3696S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3696S1O0 p w inside
  · subst k
    have same : P382L3697S2O0.box = b := Option.some.inj (sourceP382L3697S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3697S2O0 p w inside
  · subst k
    have same : P382L3708S3O0.box = b := Option.some.inj (sourceP382L3708S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3708S3O0 p w inside
  · subst k
    have same : P382L3711S4O0.box = b := Option.some.inj (sourceP382L3711S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3711S4O0 p w inside
  · subst k
    have same : P382L3711S6O0.box = b := Option.some.inj (sourceP382L3711S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3711S6O0 p w inside
  · subst k
    have same : P382L3711S7O0.box = b := Option.some.inj (sourceP382L3711S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3711S7O0 p w inside
  · subst k
    have same : P382L3711S12O0.box = b := Option.some.inj (sourceP382L3711S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3711S12O0 p w inside
  · subst k
    have same : P382L3711S13O0.box = b := Option.some.inj (sourceP382L3711S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0004.rowP382L3711S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0004
