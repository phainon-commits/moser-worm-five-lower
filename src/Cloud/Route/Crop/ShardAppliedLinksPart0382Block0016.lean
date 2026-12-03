import Cloud.Route.Crop.AppliedLinksPart0382Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,9659,3,0),P382L9659S3O0.box),((382,9659,4,0),P382L9659S4O0.box),((382,9678,1,0),P382L9678S1O0.box),((382,9733,0,0),P382L9733S0O0.box),((382,9733,1,0),P382L9733S1O0.box),((382,9733,7,0),P382L9733S7O0.box),((382,9733,8,0),P382L9733S8O0.box),((382,9733,9,0),P382L9733S9O0.box),((382,9733,10,0),P382L9733S10O0.box),((382,9736,0,0),P382L9736S0O0.box),((382,9736,1,0),P382L9736S1O0.box),((382,9736,2,0),P382L9736S2O0.box),((382,9741,0,0),P382L9741S0O0.box),((382,9741,1,0),P382L9741S1O0.box),((382,9750,0,0),P382L9750S0O0.box),((382,9750,1,0),P382L9750S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L9659S3O0 : source (382,9659,3,0) = some P382L9659S3O0.box := by decide +kernel
theorem sourceP382L9659S4O0 : source (382,9659,4,0) = some P382L9659S4O0.box := by decide +kernel
theorem sourceP382L9678S1O0 : source (382,9678,1,0) = some P382L9678S1O0.box := by decide +kernel
theorem sourceP382L9733S0O0 : source (382,9733,0,0) = some P382L9733S0O0.box := by decide +kernel
theorem sourceP382L9733S1O0 : source (382,9733,1,0) = some P382L9733S1O0.box := by decide +kernel
theorem sourceP382L9733S7O0 : source (382,9733,7,0) = some P382L9733S7O0.box := by decide +kernel
theorem sourceP382L9733S8O0 : source (382,9733,8,0) = some P382L9733S8O0.box := by decide +kernel
theorem sourceP382L9733S9O0 : source (382,9733,9,0) = some P382L9733S9O0.box := by decide +kernel
theorem sourceP382L9733S10O0 : source (382,9733,10,0) = some P382L9733S10O0.box := by decide +kernel
theorem sourceP382L9736S0O0 : source (382,9736,0,0) = some P382L9736S0O0.box := by decide +kernel
theorem sourceP382L9736S1O0 : source (382,9736,1,0) = some P382L9736S1O0.box := by decide +kernel
theorem sourceP382L9736S2O0 : source (382,9736,2,0) = some P382L9736S2O0.box := by decide +kernel
theorem sourceP382L9741S0O0 : source (382,9741,0,0) = some P382L9741S0O0.box := by decide +kernel
theorem sourceP382L9741S1O0 : source (382,9741,1,0) = some P382L9741S1O0.box := by decide +kernel
theorem sourceP382L9750S0O0 : source (382,9750,0,0) = some P382L9750S0O0.box := by decide +kernel
theorem sourceP382L9750S1O0 : source (382,9750,1,0) = some P382L9750S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,9659,3,0) ∨ k = (382,9659,4,0) ∨ k = (382,9678,1,0) ∨ k = (382,9733,0,0) ∨ k = (382,9733,1,0) ∨ k = (382,9733,7,0) ∨ k = (382,9733,8,0) ∨ k = (382,9733,9,0) ∨ k = (382,9733,10,0) ∨ k = (382,9736,0,0) ∨ k = (382,9736,1,0) ∨ k = (382,9736,2,0) ∨ k = (382,9741,0,0) ∨ k = (382,9741,1,0) ∨ k = (382,9750,0,0) ∨ k = (382,9750,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L9659S3O0.box = b := Option.some.inj (sourceP382L9659S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9659S3O0 p w inside
  · subst k
    have same : P382L9659S4O0.box = b := Option.some.inj (sourceP382L9659S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9659S4O0 p w inside
  · subst k
    have same : P382L9678S1O0.box = b := Option.some.inj (sourceP382L9678S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9678S1O0 p w inside
  · subst k
    have same : P382L9733S0O0.box = b := Option.some.inj (sourceP382L9733S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S0O0 p w inside
  · subst k
    have same : P382L9733S1O0.box = b := Option.some.inj (sourceP382L9733S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S1O0 p w inside
  · subst k
    have same : P382L9733S7O0.box = b := Option.some.inj (sourceP382L9733S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S7O0 p w inside
  · subst k
    have same : P382L9733S8O0.box = b := Option.some.inj (sourceP382L9733S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S8O0 p w inside
  · subst k
    have same : P382L9733S9O0.box = b := Option.some.inj (sourceP382L9733S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S9O0 p w inside
  · subst k
    have same : P382L9733S10O0.box = b := Option.some.inj (sourceP382L9733S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9733S10O0 p w inside
  · subst k
    have same : P382L9736S0O0.box = b := Option.some.inj (sourceP382L9736S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9736S0O0 p w inside
  · subst k
    have same : P382L9736S1O0.box = b := Option.some.inj (sourceP382L9736S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9736S1O0 p w inside
  · subst k
    have same : P382L9736S2O0.box = b := Option.some.inj (sourceP382L9736S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9736S2O0 p w inside
  · subst k
    have same : P382L9741S0O0.box = b := Option.some.inj (sourceP382L9741S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9741S0O0 p w inside
  · subst k
    have same : P382L9741S1O0.box = b := Option.some.inj (sourceP382L9741S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9741S1O0 p w inside
  · subst k
    have same : P382L9750S0O0.box = b := Option.some.inj (sourceP382L9750S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9750S0O0 p w inside
  · subst k
    have same : P382L9750S1O0.box = b := Option.some.inj (sourceP382L9750S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0016.rowP382L9750S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0016
