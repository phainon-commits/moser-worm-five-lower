import Cloud.Route.Crop.AppliedLinksPart0382Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,6569,4,0),P382L6569S4O0.box),((382,6569,5,0),P382L6569S5O0.box),((382,6569,6,0),P382L6569S6O0.box),((382,6569,7,0),P382L6569S7O0.box),((382,6569,8,0),P382L6569S8O0.box),((382,6589,1,0),P382L6589S1O0.box),((382,6589,3,0),P382L6589S3O0.box),((382,6616,0,0),P382L6616S0O0.box),((382,6616,1,0),P382L6616S1O0.box),((382,6616,2,0),P382L6616S2O0.box),((382,6616,3,0),P382L6616S3O0.box),((382,6632,0,0),P382L6632S0O0.box),((382,6632,1,0),P382L6632S1O0.box),((382,6632,2,0),P382L6632S2O0.box),((382,6632,3,0),P382L6632S3O0.box),((382,6632,4,0),P382L6632S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L6569S4O0 : source (382,6569,4,0) = some P382L6569S4O0.box := by decide +kernel
theorem sourceP382L6569S5O0 : source (382,6569,5,0) = some P382L6569S5O0.box := by decide +kernel
theorem sourceP382L6569S6O0 : source (382,6569,6,0) = some P382L6569S6O0.box := by decide +kernel
theorem sourceP382L6569S7O0 : source (382,6569,7,0) = some P382L6569S7O0.box := by decide +kernel
theorem sourceP382L6569S8O0 : source (382,6569,8,0) = some P382L6569S8O0.box := by decide +kernel
theorem sourceP382L6589S1O0 : source (382,6589,1,0) = some P382L6589S1O0.box := by decide +kernel
theorem sourceP382L6589S3O0 : source (382,6589,3,0) = some P382L6589S3O0.box := by decide +kernel
theorem sourceP382L6616S0O0 : source (382,6616,0,0) = some P382L6616S0O0.box := by decide +kernel
theorem sourceP382L6616S1O0 : source (382,6616,1,0) = some P382L6616S1O0.box := by decide +kernel
theorem sourceP382L6616S2O0 : source (382,6616,2,0) = some P382L6616S2O0.box := by decide +kernel
theorem sourceP382L6616S3O0 : source (382,6616,3,0) = some P382L6616S3O0.box := by decide +kernel
theorem sourceP382L6632S0O0 : source (382,6632,0,0) = some P382L6632S0O0.box := by decide +kernel
theorem sourceP382L6632S1O0 : source (382,6632,1,0) = some P382L6632S1O0.box := by decide +kernel
theorem sourceP382L6632S2O0 : source (382,6632,2,0) = some P382L6632S2O0.box := by decide +kernel
theorem sourceP382L6632S3O0 : source (382,6632,3,0) = some P382L6632S3O0.box := by decide +kernel
theorem sourceP382L6632S4O0 : source (382,6632,4,0) = some P382L6632S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,6569,4,0) ∨ k = (382,6569,5,0) ∨ k = (382,6569,6,0) ∨ k = (382,6569,7,0) ∨ k = (382,6569,8,0) ∨ k = (382,6589,1,0) ∨ k = (382,6589,3,0) ∨ k = (382,6616,0,0) ∨ k = (382,6616,1,0) ∨ k = (382,6616,2,0) ∨ k = (382,6616,3,0) ∨ k = (382,6632,0,0) ∨ k = (382,6632,1,0) ∨ k = (382,6632,2,0) ∨ k = (382,6632,3,0) ∨ k = (382,6632,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L6569S4O0.box = b := Option.some.inj (sourceP382L6569S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6569S4O0 p w inside
  · subst k
    have same : P382L6569S5O0.box = b := Option.some.inj (sourceP382L6569S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6569S5O0 p w inside
  · subst k
    have same : P382L6569S6O0.box = b := Option.some.inj (sourceP382L6569S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6569S6O0 p w inside
  · subst k
    have same : P382L6569S7O0.box = b := Option.some.inj (sourceP382L6569S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6569S7O0 p w inside
  · subst k
    have same : P382L6569S8O0.box = b := Option.some.inj (sourceP382L6569S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6569S8O0 p w inside
  · subst k
    have same : P382L6589S1O0.box = b := Option.some.inj (sourceP382L6589S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6589S1O0 p w inside
  · subst k
    have same : P382L6589S3O0.box = b := Option.some.inj (sourceP382L6589S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6589S3O0 p w inside
  · subst k
    have same : P382L6616S0O0.box = b := Option.some.inj (sourceP382L6616S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6616S0O0 p w inside
  · subst k
    have same : P382L6616S1O0.box = b := Option.some.inj (sourceP382L6616S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6616S1O0 p w inside
  · subst k
    have same : P382L6616S2O0.box = b := Option.some.inj (sourceP382L6616S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6616S2O0 p w inside
  · subst k
    have same : P382L6616S3O0.box = b := Option.some.inj (sourceP382L6616S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6616S3O0 p w inside
  · subst k
    have same : P382L6632S0O0.box = b := Option.some.inj (sourceP382L6632S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6632S0O0 p w inside
  · subst k
    have same : P382L6632S1O0.box = b := Option.some.inj (sourceP382L6632S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6632S1O0 p w inside
  · subst k
    have same : P382L6632S2O0.box = b := Option.some.inj (sourceP382L6632S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6632S2O0 p w inside
  · subst k
    have same : P382L6632S3O0.box = b := Option.some.inj (sourceP382L6632S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6632S3O0 p w inside
  · subst k
    have same : P382L6632S4O0.box = b := Option.some.inj (sourceP382L6632S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0012.rowP382L6632S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0012
