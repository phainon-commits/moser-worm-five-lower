import Cloud.Route.Crop.AppliedLinksPart0382Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,14794,2,0),P382L14794S2O0.box),((382,14804,0,0),P382L14804S0O0.box),((382,15118,1,0),P382L15118S1O0.box),((382,15187,1,0),P382L15187S1O0.box),((382,15187,2,0),P382L15187S2O0.box),((382,15187,3,0),P382L15187S3O0.box),((382,15187,4,0),P382L15187S4O0.box),((382,15187,5,0),P382L15187S5O0.box),((382,15187,6,0),P382L15187S6O0.box),((382,15187,7,0),P382L15187S7O0.box),((382,15257,1,0),P382L15257S1O0.box),((382,15257,2,0),P382L15257S2O0.box),((382,15257,6,0),P382L15257S6O0.box),((382,15257,7,0),P382L15257S7O0.box),((382,15257,8,0),P382L15257S8O0.box),((382,15257,9,0),P382L15257S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L14794S2O0 : source (382,14794,2,0) = some P382L14794S2O0.box := by decide +kernel
theorem sourceP382L14804S0O0 : source (382,14804,0,0) = some P382L14804S0O0.box := by decide +kernel
theorem sourceP382L15118S1O0 : source (382,15118,1,0) = some P382L15118S1O0.box := by decide +kernel
theorem sourceP382L15187S1O0 : source (382,15187,1,0) = some P382L15187S1O0.box := by decide +kernel
theorem sourceP382L15187S2O0 : source (382,15187,2,0) = some P382L15187S2O0.box := by decide +kernel
theorem sourceP382L15187S3O0 : source (382,15187,3,0) = some P382L15187S3O0.box := by decide +kernel
theorem sourceP382L15187S4O0 : source (382,15187,4,0) = some P382L15187S4O0.box := by decide +kernel
theorem sourceP382L15187S5O0 : source (382,15187,5,0) = some P382L15187S5O0.box := by decide +kernel
theorem sourceP382L15187S6O0 : source (382,15187,6,0) = some P382L15187S6O0.box := by decide +kernel
theorem sourceP382L15187S7O0 : source (382,15187,7,0) = some P382L15187S7O0.box := by decide +kernel
theorem sourceP382L15257S1O0 : source (382,15257,1,0) = some P382L15257S1O0.box := by decide +kernel
theorem sourceP382L15257S2O0 : source (382,15257,2,0) = some P382L15257S2O0.box := by decide +kernel
theorem sourceP382L15257S6O0 : source (382,15257,6,0) = some P382L15257S6O0.box := by decide +kernel
theorem sourceP382L15257S7O0 : source (382,15257,7,0) = some P382L15257S7O0.box := by decide +kernel
theorem sourceP382L15257S8O0 : source (382,15257,8,0) = some P382L15257S8O0.box := by decide +kernel
theorem sourceP382L15257S9O0 : source (382,15257,9,0) = some P382L15257S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,14794,2,0) ∨ k = (382,14804,0,0) ∨ k = (382,15118,1,0) ∨ k = (382,15187,1,0) ∨ k = (382,15187,2,0) ∨ k = (382,15187,3,0) ∨ k = (382,15187,4,0) ∨ k = (382,15187,5,0) ∨ k = (382,15187,6,0) ∨ k = (382,15187,7,0) ∨ k = (382,15257,1,0) ∨ k = (382,15257,2,0) ∨ k = (382,15257,6,0) ∨ k = (382,15257,7,0) ∨ k = (382,15257,8,0) ∨ k = (382,15257,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L14794S2O0.box = b := Option.some.inj (sourceP382L14794S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L14794S2O0 p w inside
  · subst k
    have same : P382L14804S0O0.box = b := Option.some.inj (sourceP382L14804S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L14804S0O0 p w inside
  · subst k
    have same : P382L15118S1O0.box = b := Option.some.inj (sourceP382L15118S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15118S1O0 p w inside
  · subst k
    have same : P382L15187S1O0.box = b := Option.some.inj (sourceP382L15187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S1O0 p w inside
  · subst k
    have same : P382L15187S2O0.box = b := Option.some.inj (sourceP382L15187S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S2O0 p w inside
  · subst k
    have same : P382L15187S3O0.box = b := Option.some.inj (sourceP382L15187S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S3O0 p w inside
  · subst k
    have same : P382L15187S4O0.box = b := Option.some.inj (sourceP382L15187S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S4O0 p w inside
  · subst k
    have same : P382L15187S5O0.box = b := Option.some.inj (sourceP382L15187S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S5O0 p w inside
  · subst k
    have same : P382L15187S6O0.box = b := Option.some.inj (sourceP382L15187S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S6O0 p w inside
  · subst k
    have same : P382L15187S7O0.box = b := Option.some.inj (sourceP382L15187S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15187S7O0 p w inside
  · subst k
    have same : P382L15257S1O0.box = b := Option.some.inj (sourceP382L15257S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S1O0 p w inside
  · subst k
    have same : P382L15257S2O0.box = b := Option.some.inj (sourceP382L15257S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S2O0 p w inside
  · subst k
    have same : P382L15257S6O0.box = b := Option.some.inj (sourceP382L15257S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S6O0 p w inside
  · subst k
    have same : P382L15257S7O0.box = b := Option.some.inj (sourceP382L15257S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S7O0 p w inside
  · subst k
    have same : P382L15257S8O0.box = b := Option.some.inj (sourceP382L15257S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S8O0 p w inside
  · subst k
    have same : P382L15257S9O0.box = b := Option.some.inj (sourceP382L15257S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0030.rowP382L15257S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0030
