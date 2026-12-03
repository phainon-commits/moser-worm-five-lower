import Cloud.Route.Crop.AppliedLinksPart0382Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,73,1,0),P382L73S1O0.box),((382,73,2,0),P382L73S2O0.box),((382,73,4,0),P382L73S4O0.box),((382,74,0,0),P382L74S0O0.box),((382,85,3,0),P382L85S3O0.box),((382,123,0,0),P382L123S0O0.box),((382,128,0,0),P382L128S0O0.box),((382,128,1,0),P382L128S1O0.box),((382,128,2,0),P382L128S2O0.box),((382,128,3,0),P382L128S3O0.box),((382,128,4,0),P382L128S4O0.box),((382,128,5,0),P382L128S5O0.box),((382,128,6,0),P382L128S6O0.box),((382,128,7,0),P382L128S7O0.box),((382,129,0,0),P382L129S0O0.box),((382,129,1,0),P382L129S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L73S1O0 : source (382,73,1,0) = some P382L73S1O0.box := by decide +kernel
theorem sourceP382L73S2O0 : source (382,73,2,0) = some P382L73S2O0.box := by decide +kernel
theorem sourceP382L73S4O0 : source (382,73,4,0) = some P382L73S4O0.box := by decide +kernel
theorem sourceP382L74S0O0 : source (382,74,0,0) = some P382L74S0O0.box := by decide +kernel
theorem sourceP382L85S3O0 : source (382,85,3,0) = some P382L85S3O0.box := by decide +kernel
theorem sourceP382L123S0O0 : source (382,123,0,0) = some P382L123S0O0.box := by decide +kernel
theorem sourceP382L128S0O0 : source (382,128,0,0) = some P382L128S0O0.box := by decide +kernel
theorem sourceP382L128S1O0 : source (382,128,1,0) = some P382L128S1O0.box := by decide +kernel
theorem sourceP382L128S2O0 : source (382,128,2,0) = some P382L128S2O0.box := by decide +kernel
theorem sourceP382L128S3O0 : source (382,128,3,0) = some P382L128S3O0.box := by decide +kernel
theorem sourceP382L128S4O0 : source (382,128,4,0) = some P382L128S4O0.box := by decide +kernel
theorem sourceP382L128S5O0 : source (382,128,5,0) = some P382L128S5O0.box := by decide +kernel
theorem sourceP382L128S6O0 : source (382,128,6,0) = some P382L128S6O0.box := by decide +kernel
theorem sourceP382L128S7O0 : source (382,128,7,0) = some P382L128S7O0.box := by decide +kernel
theorem sourceP382L129S0O0 : source (382,129,0,0) = some P382L129S0O0.box := by decide +kernel
theorem sourceP382L129S1O0 : source (382,129,1,0) = some P382L129S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,73,1,0) ∨ k = (382,73,2,0) ∨ k = (382,73,4,0) ∨ k = (382,74,0,0) ∨ k = (382,85,3,0) ∨ k = (382,123,0,0) ∨ k = (382,128,0,0) ∨ k = (382,128,1,0) ∨ k = (382,128,2,0) ∨ k = (382,128,3,0) ∨ k = (382,128,4,0) ∨ k = (382,128,5,0) ∨ k = (382,128,6,0) ∨ k = (382,128,7,0) ∨ k = (382,129,0,0) ∨ k = (382,129,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L73S1O0.box = b := Option.some.inj (sourceP382L73S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L73S1O0 p w inside
  · subst k
    have same : P382L73S2O0.box = b := Option.some.inj (sourceP382L73S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L73S2O0 p w inside
  · subst k
    have same : P382L73S4O0.box = b := Option.some.inj (sourceP382L73S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L73S4O0 p w inside
  · subst k
    have same : P382L74S0O0.box = b := Option.some.inj (sourceP382L74S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L74S0O0 p w inside
  · subst k
    have same : P382L85S3O0.box = b := Option.some.inj (sourceP382L85S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L85S3O0 p w inside
  · subst k
    have same : P382L123S0O0.box = b := Option.some.inj (sourceP382L123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L123S0O0 p w inside
  · subst k
    have same : P382L128S0O0.box = b := Option.some.inj (sourceP382L128S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S0O0 p w inside
  · subst k
    have same : P382L128S1O0.box = b := Option.some.inj (sourceP382L128S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S1O0 p w inside
  · subst k
    have same : P382L128S2O0.box = b := Option.some.inj (sourceP382L128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S2O0 p w inside
  · subst k
    have same : P382L128S3O0.box = b := Option.some.inj (sourceP382L128S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S3O0 p w inside
  · subst k
    have same : P382L128S4O0.box = b := Option.some.inj (sourceP382L128S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S4O0 p w inside
  · subst k
    have same : P382L128S5O0.box = b := Option.some.inj (sourceP382L128S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S5O0 p w inside
  · subst k
    have same : P382L128S6O0.box = b := Option.some.inj (sourceP382L128S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S6O0 p w inside
  · subst k
    have same : P382L128S7O0.box = b := Option.some.inj (sourceP382L128S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L128S7O0 p w inside
  · subst k
    have same : P382L129S0O0.box = b := Option.some.inj (sourceP382L129S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L129S0O0 p w inside
  · subst k
    have same : P382L129S1O0.box = b := Option.some.inj (sourceP382L129S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0000.rowP382L129S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0000
