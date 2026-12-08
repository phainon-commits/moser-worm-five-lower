import Cloud.Route.Crop.AppliedLinksPart0302Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,1120,0,0),P302L1120S0O0.box),((302,1120,1,0),P302L1120S1O0.box),((302,1151,0,0),P302L1151S0O0.box),((302,1151,1,0),P302L1151S1O0.box),((302,1151,2,0),P302L1151S2O0.box),((302,1152,0,0),P302L1152S0O0.box),((302,1152,1,0),P302L1152S1O0.box),((302,1161,0,0),P302L1161S0O0.box),((302,1161,1,0),P302L1161S1O0.box),((302,1200,3,0),P302L1200S3O0.box),((302,1228,0,0),P302L1228S0O0.box),((302,1228,1,0),P302L1228S1O0.box),((302,1240,0,0),P302L1240S0O0.box),((302,1240,1,0),P302L1240S1O0.box),((302,1245,3,0),P302L1245S3O0.box),((302,1253,0,0),P302L1253S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L1120S0O0 : source (302,1120,0,0) = some P302L1120S0O0.box := by decide +kernel
theorem sourceP302L1120S1O0 : source (302,1120,1,0) = some P302L1120S1O0.box := by decide +kernel
theorem sourceP302L1151S0O0 : source (302,1151,0,0) = some P302L1151S0O0.box := by decide +kernel
theorem sourceP302L1151S1O0 : source (302,1151,1,0) = some P302L1151S1O0.box := by decide +kernel
theorem sourceP302L1151S2O0 : source (302,1151,2,0) = some P302L1151S2O0.box := by decide +kernel
theorem sourceP302L1152S0O0 : source (302,1152,0,0) = some P302L1152S0O0.box := by decide +kernel
theorem sourceP302L1152S1O0 : source (302,1152,1,0) = some P302L1152S1O0.box := by decide +kernel
theorem sourceP302L1161S0O0 : source (302,1161,0,0) = some P302L1161S0O0.box := by decide +kernel
theorem sourceP302L1161S1O0 : source (302,1161,1,0) = some P302L1161S1O0.box := by decide +kernel
theorem sourceP302L1200S3O0 : source (302,1200,3,0) = some P302L1200S3O0.box := by decide +kernel
theorem sourceP302L1228S0O0 : source (302,1228,0,0) = some P302L1228S0O0.box := by decide +kernel
theorem sourceP302L1228S1O0 : source (302,1228,1,0) = some P302L1228S1O0.box := by decide +kernel
theorem sourceP302L1240S0O0 : source (302,1240,0,0) = some P302L1240S0O0.box := by decide +kernel
theorem sourceP302L1240S1O0 : source (302,1240,1,0) = some P302L1240S1O0.box := by decide +kernel
theorem sourceP302L1245S3O0 : source (302,1245,3,0) = some P302L1245S3O0.box := by decide +kernel
theorem sourceP302L1253S0O0 : source (302,1253,0,0) = some P302L1253S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,1120,0,0) ∨ k = (302,1120,1,0) ∨ k = (302,1151,0,0) ∨ k = (302,1151,1,0) ∨ k = (302,1151,2,0) ∨ k = (302,1152,0,0) ∨ k = (302,1152,1,0) ∨ k = (302,1161,0,0) ∨ k = (302,1161,1,0) ∨ k = (302,1200,3,0) ∨ k = (302,1228,0,0) ∨ k = (302,1228,1,0) ∨ k = (302,1240,0,0) ∨ k = (302,1240,1,0) ∨ k = (302,1245,3,0) ∨ k = (302,1253,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L1120S0O0.box = b := Option.some.inj (sourceP302L1120S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1120S0O0 p w inside
  · subst k
    have same : P302L1120S1O0.box = b := Option.some.inj (sourceP302L1120S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1120S1O0 p w inside
  · subst k
    have same : P302L1151S0O0.box = b := Option.some.inj (sourceP302L1151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1151S0O0 p w inside
  · subst k
    have same : P302L1151S1O0.box = b := Option.some.inj (sourceP302L1151S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1151S1O0 p w inside
  · subst k
    have same : P302L1151S2O0.box = b := Option.some.inj (sourceP302L1151S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1151S2O0 p w inside
  · subst k
    have same : P302L1152S0O0.box = b := Option.some.inj (sourceP302L1152S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1152S0O0 p w inside
  · subst k
    have same : P302L1152S1O0.box = b := Option.some.inj (sourceP302L1152S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1152S1O0 p w inside
  · subst k
    have same : P302L1161S0O0.box = b := Option.some.inj (sourceP302L1161S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1161S0O0 p w inside
  · subst k
    have same : P302L1161S1O0.box = b := Option.some.inj (sourceP302L1161S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1161S1O0 p w inside
  · subst k
    have same : P302L1200S3O0.box = b := Option.some.inj (sourceP302L1200S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1200S3O0 p w inside
  · subst k
    have same : P302L1228S0O0.box = b := Option.some.inj (sourceP302L1228S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1228S0O0 p w inside
  · subst k
    have same : P302L1228S1O0.box = b := Option.some.inj (sourceP302L1228S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1228S1O0 p w inside
  · subst k
    have same : P302L1240S0O0.box = b := Option.some.inj (sourceP302L1240S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1240S0O0 p w inside
  · subst k
    have same : P302L1240S1O0.box = b := Option.some.inj (sourceP302L1240S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1240S1O0 p w inside
  · subst k
    have same : P302L1245S3O0.box = b := Option.some.inj (sourceP302L1245S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1245S3O0 p w inside
  · subst k
    have same : P302L1253S0O0.box = b := Option.some.inj (sourceP302L1253S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0006.rowP302L1253S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0006
