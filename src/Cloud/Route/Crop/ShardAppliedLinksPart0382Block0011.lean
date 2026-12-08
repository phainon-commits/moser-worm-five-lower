import Cloud.Route.Crop.AppliedLinksPart0382Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,5043,2,0),P382L5043S2O0.box),((382,5059,0,0),P382L5059S0O0.box),((382,5093,9,0),P382L5093S9O0.box),((382,5093,10,0),P382L5093S10O0.box),((382,5521,0,0),P382L5521S0O0.box),((382,5521,1,0),P382L5521S1O0.box),((382,5521,2,0),P382L5521S2O0.box),((382,5521,3,0),P382L5521S3O0.box),((382,5521,4,0),P382L5521S4O0.box),((382,6416,0,0),P382L6416S0O0.box),((382,6416,1,0),P382L6416S1O0.box),((382,6455,1,0),P382L6455S1O0.box),((382,6569,0,0),P382L6569S0O0.box),((382,6569,1,0),P382L6569S1O0.box),((382,6569,2,0),P382L6569S2O0.box),((382,6569,3,0),P382L6569S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L5043S2O0 : source (382,5043,2,0) = some P382L5043S2O0.box := by decide +kernel
theorem sourceP382L5059S0O0 : source (382,5059,0,0) = some P382L5059S0O0.box := by decide +kernel
theorem sourceP382L5093S9O0 : source (382,5093,9,0) = some P382L5093S9O0.box := by decide +kernel
theorem sourceP382L5093S10O0 : source (382,5093,10,0) = some P382L5093S10O0.box := by decide +kernel
theorem sourceP382L5521S0O0 : source (382,5521,0,0) = some P382L5521S0O0.box := by decide +kernel
theorem sourceP382L5521S1O0 : source (382,5521,1,0) = some P382L5521S1O0.box := by decide +kernel
theorem sourceP382L5521S2O0 : source (382,5521,2,0) = some P382L5521S2O0.box := by decide +kernel
theorem sourceP382L5521S3O0 : source (382,5521,3,0) = some P382L5521S3O0.box := by decide +kernel
theorem sourceP382L5521S4O0 : source (382,5521,4,0) = some P382L5521S4O0.box := by decide +kernel
theorem sourceP382L6416S0O0 : source (382,6416,0,0) = some P382L6416S0O0.box := by decide +kernel
theorem sourceP382L6416S1O0 : source (382,6416,1,0) = some P382L6416S1O0.box := by decide +kernel
theorem sourceP382L6455S1O0 : source (382,6455,1,0) = some P382L6455S1O0.box := by decide +kernel
theorem sourceP382L6569S0O0 : source (382,6569,0,0) = some P382L6569S0O0.box := by decide +kernel
theorem sourceP382L6569S1O0 : source (382,6569,1,0) = some P382L6569S1O0.box := by decide +kernel
theorem sourceP382L6569S2O0 : source (382,6569,2,0) = some P382L6569S2O0.box := by decide +kernel
theorem sourceP382L6569S3O0 : source (382,6569,3,0) = some P382L6569S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,5043,2,0) ∨ k = (382,5059,0,0) ∨ k = (382,5093,9,0) ∨ k = (382,5093,10,0) ∨ k = (382,5521,0,0) ∨ k = (382,5521,1,0) ∨ k = (382,5521,2,0) ∨ k = (382,5521,3,0) ∨ k = (382,5521,4,0) ∨ k = (382,6416,0,0) ∨ k = (382,6416,1,0) ∨ k = (382,6455,1,0) ∨ k = (382,6569,0,0) ∨ k = (382,6569,1,0) ∨ k = (382,6569,2,0) ∨ k = (382,6569,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L5043S2O0.box = b := Option.some.inj (sourceP382L5043S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5043S2O0 p w inside
  · subst k
    have same : P382L5059S0O0.box = b := Option.some.inj (sourceP382L5059S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5059S0O0 p w inside
  · subst k
    have same : P382L5093S9O0.box = b := Option.some.inj (sourceP382L5093S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5093S9O0 p w inside
  · subst k
    have same : P382L5093S10O0.box = b := Option.some.inj (sourceP382L5093S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5093S10O0 p w inside
  · subst k
    have same : P382L5521S0O0.box = b := Option.some.inj (sourceP382L5521S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5521S0O0 p w inside
  · subst k
    have same : P382L5521S1O0.box = b := Option.some.inj (sourceP382L5521S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5521S1O0 p w inside
  · subst k
    have same : P382L5521S2O0.box = b := Option.some.inj (sourceP382L5521S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5521S2O0 p w inside
  · subst k
    have same : P382L5521S3O0.box = b := Option.some.inj (sourceP382L5521S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5521S3O0 p w inside
  · subst k
    have same : P382L5521S4O0.box = b := Option.some.inj (sourceP382L5521S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L5521S4O0 p w inside
  · subst k
    have same : P382L6416S0O0.box = b := Option.some.inj (sourceP382L6416S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6416S0O0 p w inside
  · subst k
    have same : P382L6416S1O0.box = b := Option.some.inj (sourceP382L6416S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6416S1O0 p w inside
  · subst k
    have same : P382L6455S1O0.box = b := Option.some.inj (sourceP382L6455S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6455S1O0 p w inside
  · subst k
    have same : P382L6569S0O0.box = b := Option.some.inj (sourceP382L6569S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6569S0O0 p w inside
  · subst k
    have same : P382L6569S1O0.box = b := Option.some.inj (sourceP382L6569S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6569S1O0 p w inside
  · subst k
    have same : P382L6569S2O0.box = b := Option.some.inj (sourceP382L6569S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6569S2O0 p w inside
  · subst k
    have same : P382L6569S3O0.box = b := Option.some.inj (sourceP382L6569S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0011.rowP382L6569S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0011
