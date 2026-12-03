import Cloud.Route.Crop.AppliedLinksPart0382Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,8407,0,0),P382L8407S0O0.box),((382,8528,2,0),P382L8528S2O0.box),((382,9051,0,0),P382L9051S0O0.box),((382,9143,4,0),P382L9143S4O0.box),((382,9143,6,0),P382L9143S6O0.box),((382,9326,0,0),P382L9326S0O0.box),((382,9389,0,0),P382L9389S0O0.box),((382,9518,1,0),P382L9518S1O0.box),((382,9518,2,0),P382L9518S2O0.box),((382,9518,5,0),P382L9518S5O0.box),((382,9518,6,0),P382L9518S6O0.box),((382,9519,2,0),P382L9519S2O0.box),((382,9519,3,0),P382L9519S3O0.box),((382,9607,3,0),P382L9607S3O0.box),((382,9607,4,0),P382L9607S4O0.box),((382,9659,0,0),P382L9659S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L8407S0O0 : source (382,8407,0,0) = some P382L8407S0O0.box := by decide +kernel
theorem sourceP382L8528S2O0 : source (382,8528,2,0) = some P382L8528S2O0.box := by decide +kernel
theorem sourceP382L9051S0O0 : source (382,9051,0,0) = some P382L9051S0O0.box := by decide +kernel
theorem sourceP382L9143S4O0 : source (382,9143,4,0) = some P382L9143S4O0.box := by decide +kernel
theorem sourceP382L9143S6O0 : source (382,9143,6,0) = some P382L9143S6O0.box := by decide +kernel
theorem sourceP382L9326S0O0 : source (382,9326,0,0) = some P382L9326S0O0.box := by decide +kernel
theorem sourceP382L9389S0O0 : source (382,9389,0,0) = some P382L9389S0O0.box := by decide +kernel
theorem sourceP382L9518S1O0 : source (382,9518,1,0) = some P382L9518S1O0.box := by decide +kernel
theorem sourceP382L9518S2O0 : source (382,9518,2,0) = some P382L9518S2O0.box := by decide +kernel
theorem sourceP382L9518S5O0 : source (382,9518,5,0) = some P382L9518S5O0.box := by decide +kernel
theorem sourceP382L9518S6O0 : source (382,9518,6,0) = some P382L9518S6O0.box := by decide +kernel
theorem sourceP382L9519S2O0 : source (382,9519,2,0) = some P382L9519S2O0.box := by decide +kernel
theorem sourceP382L9519S3O0 : source (382,9519,3,0) = some P382L9519S3O0.box := by decide +kernel
theorem sourceP382L9607S3O0 : source (382,9607,3,0) = some P382L9607S3O0.box := by decide +kernel
theorem sourceP382L9607S4O0 : source (382,9607,4,0) = some P382L9607S4O0.box := by decide +kernel
theorem sourceP382L9659S0O0 : source (382,9659,0,0) = some P382L9659S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,8407,0,0) ∨ k = (382,8528,2,0) ∨ k = (382,9051,0,0) ∨ k = (382,9143,4,0) ∨ k = (382,9143,6,0) ∨ k = (382,9326,0,0) ∨ k = (382,9389,0,0) ∨ k = (382,9518,1,0) ∨ k = (382,9518,2,0) ∨ k = (382,9518,5,0) ∨ k = (382,9518,6,0) ∨ k = (382,9519,2,0) ∨ k = (382,9519,3,0) ∨ k = (382,9607,3,0) ∨ k = (382,9607,4,0) ∨ k = (382,9659,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L8407S0O0.box = b := Option.some.inj (sourceP382L8407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L8407S0O0 p w inside
  · subst k
    have same : P382L8528S2O0.box = b := Option.some.inj (sourceP382L8528S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L8528S2O0 p w inside
  · subst k
    have same : P382L9051S0O0.box = b := Option.some.inj (sourceP382L9051S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9051S0O0 p w inside
  · subst k
    have same : P382L9143S4O0.box = b := Option.some.inj (sourceP382L9143S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9143S4O0 p w inside
  · subst k
    have same : P382L9143S6O0.box = b := Option.some.inj (sourceP382L9143S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9143S6O0 p w inside
  · subst k
    have same : P382L9326S0O0.box = b := Option.some.inj (sourceP382L9326S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9326S0O0 p w inside
  · subst k
    have same : P382L9389S0O0.box = b := Option.some.inj (sourceP382L9389S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9389S0O0 p w inside
  · subst k
    have same : P382L9518S1O0.box = b := Option.some.inj (sourceP382L9518S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9518S1O0 p w inside
  · subst k
    have same : P382L9518S2O0.box = b := Option.some.inj (sourceP382L9518S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9518S2O0 p w inside
  · subst k
    have same : P382L9518S5O0.box = b := Option.some.inj (sourceP382L9518S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9518S5O0 p w inside
  · subst k
    have same : P382L9518S6O0.box = b := Option.some.inj (sourceP382L9518S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9518S6O0 p w inside
  · subst k
    have same : P382L9519S2O0.box = b := Option.some.inj (sourceP382L9519S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9519S2O0 p w inside
  · subst k
    have same : P382L9519S3O0.box = b := Option.some.inj (sourceP382L9519S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9519S3O0 p w inside
  · subst k
    have same : P382L9607S3O0.box = b := Option.some.inj (sourceP382L9607S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9607S3O0 p w inside
  · subst k
    have same : P382L9607S4O0.box = b := Option.some.inj (sourceP382L9607S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9607S4O0 p w inside
  · subst k
    have same : P382L9659S0O0.box = b := Option.some.inj (sourceP382L9659S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0015.rowP382L9659S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0015
