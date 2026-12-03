import Cloud.Route.Crop.AppliedLinksPart0382Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,9750,18,0),P382L9750S18O0.box),((382,9750,19,0),P382L9750S19O0.box),((382,9776,0,0),P382L9776S0O0.box),((382,9776,3,0),P382L9776S3O0.box),((382,9952,1,0),P382L9952S1O0.box),((382,10000,1,0),P382L10000S1O0.box),((382,10000,2,0),P382L10000S2O0.box),((382,10000,4,0),P382L10000S4O0.box),((382,10055,0,0),P382L10055S0O0.box),((382,10105,0,0),P382L10105S0O0.box),((382,10105,1,0),P382L10105S1O0.box),((382,10105,2,0),P382L10105S2O0.box),((382,10105,4,0),P382L10105S4O0.box),((382,10105,6,0),P382L10105S6O0.box),((382,10105,7,0),P382L10105S7O0.box),((382,10105,8,0),P382L10105S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L9750S18O0 : source (382,9750,18,0) = some P382L9750S18O0.box := by decide +kernel
theorem sourceP382L9750S19O0 : source (382,9750,19,0) = some P382L9750S19O0.box := by decide +kernel
theorem sourceP382L9776S0O0 : source (382,9776,0,0) = some P382L9776S0O0.box := by decide +kernel
theorem sourceP382L9776S3O0 : source (382,9776,3,0) = some P382L9776S3O0.box := by decide +kernel
theorem sourceP382L9952S1O0 : source (382,9952,1,0) = some P382L9952S1O0.box := by decide +kernel
theorem sourceP382L10000S1O0 : source (382,10000,1,0) = some P382L10000S1O0.box := by decide +kernel
theorem sourceP382L10000S2O0 : source (382,10000,2,0) = some P382L10000S2O0.box := by decide +kernel
theorem sourceP382L10000S4O0 : source (382,10000,4,0) = some P382L10000S4O0.box := by decide +kernel
theorem sourceP382L10055S0O0 : source (382,10055,0,0) = some P382L10055S0O0.box := by decide +kernel
theorem sourceP382L10105S0O0 : source (382,10105,0,0) = some P382L10105S0O0.box := by decide +kernel
theorem sourceP382L10105S1O0 : source (382,10105,1,0) = some P382L10105S1O0.box := by decide +kernel
theorem sourceP382L10105S2O0 : source (382,10105,2,0) = some P382L10105S2O0.box := by decide +kernel
theorem sourceP382L10105S4O0 : source (382,10105,4,0) = some P382L10105S4O0.box := by decide +kernel
theorem sourceP382L10105S6O0 : source (382,10105,6,0) = some P382L10105S6O0.box := by decide +kernel
theorem sourceP382L10105S7O0 : source (382,10105,7,0) = some P382L10105S7O0.box := by decide +kernel
theorem sourceP382L10105S8O0 : source (382,10105,8,0) = some P382L10105S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,9750,18,0) ∨ k = (382,9750,19,0) ∨ k = (382,9776,0,0) ∨ k = (382,9776,3,0) ∨ k = (382,9952,1,0) ∨ k = (382,10000,1,0) ∨ k = (382,10000,2,0) ∨ k = (382,10000,4,0) ∨ k = (382,10055,0,0) ∨ k = (382,10105,0,0) ∨ k = (382,10105,1,0) ∨ k = (382,10105,2,0) ∨ k = (382,10105,4,0) ∨ k = (382,10105,6,0) ∨ k = (382,10105,7,0) ∨ k = (382,10105,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L9750S18O0.box = b := Option.some.inj (sourceP382L9750S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L9750S18O0 p w inside
  · subst k
    have same : P382L9750S19O0.box = b := Option.some.inj (sourceP382L9750S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L9750S19O0 p w inside
  · subst k
    have same : P382L9776S0O0.box = b := Option.some.inj (sourceP382L9776S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L9776S0O0 p w inside
  · subst k
    have same : P382L9776S3O0.box = b := Option.some.inj (sourceP382L9776S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L9776S3O0 p w inside
  · subst k
    have same : P382L9952S1O0.box = b := Option.some.inj (sourceP382L9952S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L9952S1O0 p w inside
  · subst k
    have same : P382L10000S1O0.box = b := Option.some.inj (sourceP382L10000S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10000S1O0 p w inside
  · subst k
    have same : P382L10000S2O0.box = b := Option.some.inj (sourceP382L10000S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10000S2O0 p w inside
  · subst k
    have same : P382L10000S4O0.box = b := Option.some.inj (sourceP382L10000S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10000S4O0 p w inside
  · subst k
    have same : P382L10055S0O0.box = b := Option.some.inj (sourceP382L10055S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10055S0O0 p w inside
  · subst k
    have same : P382L10105S0O0.box = b := Option.some.inj (sourceP382L10105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S0O0 p w inside
  · subst k
    have same : P382L10105S1O0.box = b := Option.some.inj (sourceP382L10105S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S1O0 p w inside
  · subst k
    have same : P382L10105S2O0.box = b := Option.some.inj (sourceP382L10105S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S2O0 p w inside
  · subst k
    have same : P382L10105S4O0.box = b := Option.some.inj (sourceP382L10105S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S4O0 p w inside
  · subst k
    have same : P382L10105S6O0.box = b := Option.some.inj (sourceP382L10105S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S6O0 p w inside
  · subst k
    have same : P382L10105S7O0.box = b := Option.some.inj (sourceP382L10105S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S7O0 p w inside
  · subst k
    have same : P382L10105S8O0.box = b := Option.some.inj (sourceP382L10105S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0018.rowP382L10105S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0018
