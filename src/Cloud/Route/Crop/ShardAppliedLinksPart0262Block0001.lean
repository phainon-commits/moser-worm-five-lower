import Cloud.Route.Crop.AppliedLinksPart0262Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((262,132,1,0),P262L132S1O0.box),((262,132,2,0),P262L132S2O0.box),((262,132,3,0),P262L132S3O0.box),((262,132,4,0),P262L132S4O0.box),((262,132,5,0),P262L132S5O0.box),((262,132,6,0),P262L132S6O0.box),((262,139,0,0),P262L139S0O0.box),((262,139,1,0),P262L139S1O0.box),((262,139,2,0),P262L139S2O0.box),((262,139,3,0),P262L139S3O0.box),((262,140,0,0),P262L140S0O0.box),((262,140,1,0),P262L140S1O0.box),((262,140,2,0),P262L140S2O0.box),((262,140,3,0),P262L140S3O0.box),((262,142,0,0),P262L142S0O0.box),((262,142,1,0),P262L142S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP262L132S1O0 : source (262,132,1,0) = some P262L132S1O0.box := by decide +kernel
theorem sourceP262L132S2O0 : source (262,132,2,0) = some P262L132S2O0.box := by decide +kernel
theorem sourceP262L132S3O0 : source (262,132,3,0) = some P262L132S3O0.box := by decide +kernel
theorem sourceP262L132S4O0 : source (262,132,4,0) = some P262L132S4O0.box := by decide +kernel
theorem sourceP262L132S5O0 : source (262,132,5,0) = some P262L132S5O0.box := by decide +kernel
theorem sourceP262L132S6O0 : source (262,132,6,0) = some P262L132S6O0.box := by decide +kernel
theorem sourceP262L139S0O0 : source (262,139,0,0) = some P262L139S0O0.box := by decide +kernel
theorem sourceP262L139S1O0 : source (262,139,1,0) = some P262L139S1O0.box := by decide +kernel
theorem sourceP262L139S2O0 : source (262,139,2,0) = some P262L139S2O0.box := by decide +kernel
theorem sourceP262L139S3O0 : source (262,139,3,0) = some P262L139S3O0.box := by decide +kernel
theorem sourceP262L140S0O0 : source (262,140,0,0) = some P262L140S0O0.box := by decide +kernel
theorem sourceP262L140S1O0 : source (262,140,1,0) = some P262L140S1O0.box := by decide +kernel
theorem sourceP262L140S2O0 : source (262,140,2,0) = some P262L140S2O0.box := by decide +kernel
theorem sourceP262L140S3O0 : source (262,140,3,0) = some P262L140S3O0.box := by decide +kernel
theorem sourceP262L142S0O0 : source (262,142,0,0) = some P262L142S0O0.box := by decide +kernel
theorem sourceP262L142S1O0 : source (262,142,1,0) = some P262L142S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (262,132,1,0) ∨ k = (262,132,2,0) ∨ k = (262,132,3,0) ∨ k = (262,132,4,0) ∨ k = (262,132,5,0) ∨ k = (262,132,6,0) ∨ k = (262,139,0,0) ∨ k = (262,139,1,0) ∨ k = (262,139,2,0) ∨ k = (262,139,3,0) ∨ k = (262,140,0,0) ∨ k = (262,140,1,0) ∨ k = (262,140,2,0) ∨ k = (262,140,3,0) ∨ k = (262,142,0,0) ∨ k = (262,142,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0262.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P262L132S1O0.box = b := Option.some.inj (sourceP262L132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S1O0 p w inside
  · subst k
    have same : P262L132S2O0.box = b := Option.some.inj (sourceP262L132S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S2O0 p w inside
  · subst k
    have same : P262L132S3O0.box = b := Option.some.inj (sourceP262L132S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S3O0 p w inside
  · subst k
    have same : P262L132S4O0.box = b := Option.some.inj (sourceP262L132S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S4O0 p w inside
  · subst k
    have same : P262L132S5O0.box = b := Option.some.inj (sourceP262L132S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S5O0 p w inside
  · subst k
    have same : P262L132S6O0.box = b := Option.some.inj (sourceP262L132S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L132S6O0 p w inside
  · subst k
    have same : P262L139S0O0.box = b := Option.some.inj (sourceP262L139S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L139S0O0 p w inside
  · subst k
    have same : P262L139S1O0.box = b := Option.some.inj (sourceP262L139S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L139S1O0 p w inside
  · subst k
    have same : P262L139S2O0.box = b := Option.some.inj (sourceP262L139S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L139S2O0 p w inside
  · subst k
    have same : P262L139S3O0.box = b := Option.some.inj (sourceP262L139S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L139S3O0 p w inside
  · subst k
    have same : P262L140S0O0.box = b := Option.some.inj (sourceP262L140S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L140S0O0 p w inside
  · subst k
    have same : P262L140S1O0.box = b := Option.some.inj (sourceP262L140S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L140S1O0 p w inside
  · subst k
    have same : P262L140S2O0.box = b := Option.some.inj (sourceP262L140S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L140S2O0 p w inside
  · subst k
    have same : P262L140S3O0.box = b := Option.some.inj (sourceP262L140S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L140S3O0 p w inside
  · subst k
    have same : P262L142S0O0.box = b := Option.some.inj (sourceP262L142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L142S0O0 p w inside
  · subst k
    have same : P262L142S1O0.box = b := Option.some.inj (sourceP262L142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0262Block0001.rowP262L142S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0262Block0001
