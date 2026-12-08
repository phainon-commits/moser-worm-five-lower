import Cloud.Route.Crop.AppliedLinksPart0113Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1306,0,0),P113L1306S0O0.box),((113,1306,1,0),P113L1306S1O0.box),((113,1306,2,0),P113L1306S2O0.box),((113,1306,3,0),P113L1306S3O0.box),((113,1306,4,0),P113L1306S4O0.box),((113,1306,5,0),P113L1306S5O0.box),((113,1308,0,0),P113L1308S0O0.box),((113,1308,1,0),P113L1308S1O0.box),((113,1314,0,0),P113L1314S0O0.box),((113,1314,1,0),P113L1314S1O0.box),((113,1332,2,0),P113L1332S2O0.box),((113,1332,3,0),P113L1332S3O0.box),((113,1333,2,0),P113L1333S2O0.box),((113,1333,3,0),P113L1333S3O0.box),((113,1334,1,0),P113L1334S1O0.box),((113,1348,2,0),P113L1348S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1306S0O0 : source (113,1306,0,0) = some P113L1306S0O0.box := by decide +kernel
theorem sourceP113L1306S1O0 : source (113,1306,1,0) = some P113L1306S1O0.box := by decide +kernel
theorem sourceP113L1306S2O0 : source (113,1306,2,0) = some P113L1306S2O0.box := by decide +kernel
theorem sourceP113L1306S3O0 : source (113,1306,3,0) = some P113L1306S3O0.box := by decide +kernel
theorem sourceP113L1306S4O0 : source (113,1306,4,0) = some P113L1306S4O0.box := by decide +kernel
theorem sourceP113L1306S5O0 : source (113,1306,5,0) = some P113L1306S5O0.box := by decide +kernel
theorem sourceP113L1308S0O0 : source (113,1308,0,0) = some P113L1308S0O0.box := by decide +kernel
theorem sourceP113L1308S1O0 : source (113,1308,1,0) = some P113L1308S1O0.box := by decide +kernel
theorem sourceP113L1314S0O0 : source (113,1314,0,0) = some P113L1314S0O0.box := by decide +kernel
theorem sourceP113L1314S1O0 : source (113,1314,1,0) = some P113L1314S1O0.box := by decide +kernel
theorem sourceP113L1332S2O0 : source (113,1332,2,0) = some P113L1332S2O0.box := by decide +kernel
theorem sourceP113L1332S3O0 : source (113,1332,3,0) = some P113L1332S3O0.box := by decide +kernel
theorem sourceP113L1333S2O0 : source (113,1333,2,0) = some P113L1333S2O0.box := by decide +kernel
theorem sourceP113L1333S3O0 : source (113,1333,3,0) = some P113L1333S3O0.box := by decide +kernel
theorem sourceP113L1334S1O0 : source (113,1334,1,0) = some P113L1334S1O0.box := by decide +kernel
theorem sourceP113L1348S2O0 : source (113,1348,2,0) = some P113L1348S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1306,0,0) ∨ k = (113,1306,1,0) ∨ k = (113,1306,2,0) ∨ k = (113,1306,3,0) ∨ k = (113,1306,4,0) ∨ k = (113,1306,5,0) ∨ k = (113,1308,0,0) ∨ k = (113,1308,1,0) ∨ k = (113,1314,0,0) ∨ k = (113,1314,1,0) ∨ k = (113,1332,2,0) ∨ k = (113,1332,3,0) ∨ k = (113,1333,2,0) ∨ k = (113,1333,3,0) ∨ k = (113,1334,1,0) ∨ k = (113,1348,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1306S0O0.box = b := Option.some.inj (sourceP113L1306S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S0O0 p w inside
  · subst k
    have same : P113L1306S1O0.box = b := Option.some.inj (sourceP113L1306S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S1O0 p w inside
  · subst k
    have same : P113L1306S2O0.box = b := Option.some.inj (sourceP113L1306S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S2O0 p w inside
  · subst k
    have same : P113L1306S3O0.box = b := Option.some.inj (sourceP113L1306S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S3O0 p w inside
  · subst k
    have same : P113L1306S4O0.box = b := Option.some.inj (sourceP113L1306S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S4O0 p w inside
  · subst k
    have same : P113L1306S5O0.box = b := Option.some.inj (sourceP113L1306S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1306S5O0 p w inside
  · subst k
    have same : P113L1308S0O0.box = b := Option.some.inj (sourceP113L1308S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1308S0O0 p w inside
  · subst k
    have same : P113L1308S1O0.box = b := Option.some.inj (sourceP113L1308S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1308S1O0 p w inside
  · subst k
    have same : P113L1314S0O0.box = b := Option.some.inj (sourceP113L1314S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1314S0O0 p w inside
  · subst k
    have same : P113L1314S1O0.box = b := Option.some.inj (sourceP113L1314S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1314S1O0 p w inside
  · subst k
    have same : P113L1332S2O0.box = b := Option.some.inj (sourceP113L1332S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1332S2O0 p w inside
  · subst k
    have same : P113L1332S3O0.box = b := Option.some.inj (sourceP113L1332S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1332S3O0 p w inside
  · subst k
    have same : P113L1333S2O0.box = b := Option.some.inj (sourceP113L1333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1333S2O0 p w inside
  · subst k
    have same : P113L1333S3O0.box = b := Option.some.inj (sourceP113L1333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1333S3O0 p w inside
  · subst k
    have same : P113L1334S1O0.box = b := Option.some.inj (sourceP113L1334S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1334S1O0 p w inside
  · subst k
    have same : P113L1348S2O0.box = b := Option.some.inj (sourceP113L1348S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0017.rowP113L1348S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0017
