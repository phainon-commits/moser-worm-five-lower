import Cloud.Route.Crop.AppliedLinksPart0302Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((302,1253,1,0),P302L1253S1O0.box),((302,1254,0,0),P302L1254S0O0.box),((302,1254,1,0),P302L1254S1O0.box),((302,1254,2,0),P302L1254S2O0.box),((302,1254,3,0),P302L1254S3O0.box),((302,1254,4,0),P302L1254S4O0.box),((302,1255,0,0),P302L1255S0O0.box),((302,1255,1,0),P302L1255S1O0.box),((302,1260,1,0),P302L1260S1O0.box),((302,1261,0,0),P302L1261S0O0.box),((302,1261,1,0),P302L1261S1O0.box),((302,1270,0,0),P302L1270S0O0.box),((302,1318,0,0),P302L1318S0O0.box),((302,1327,0,0),P302L1327S0O0.box),((302,1327,1,0),P302L1327S1O0.box),((302,1327,2,0),P302L1327S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP302L1253S1O0 : source (302,1253,1,0) = some P302L1253S1O0.box := by decide +kernel
theorem sourceP302L1254S0O0 : source (302,1254,0,0) = some P302L1254S0O0.box := by decide +kernel
theorem sourceP302L1254S1O0 : source (302,1254,1,0) = some P302L1254S1O0.box := by decide +kernel
theorem sourceP302L1254S2O0 : source (302,1254,2,0) = some P302L1254S2O0.box := by decide +kernel
theorem sourceP302L1254S3O0 : source (302,1254,3,0) = some P302L1254S3O0.box := by decide +kernel
theorem sourceP302L1254S4O0 : source (302,1254,4,0) = some P302L1254S4O0.box := by decide +kernel
theorem sourceP302L1255S0O0 : source (302,1255,0,0) = some P302L1255S0O0.box := by decide +kernel
theorem sourceP302L1255S1O0 : source (302,1255,1,0) = some P302L1255S1O0.box := by decide +kernel
theorem sourceP302L1260S1O0 : source (302,1260,1,0) = some P302L1260S1O0.box := by decide +kernel
theorem sourceP302L1261S0O0 : source (302,1261,0,0) = some P302L1261S0O0.box := by decide +kernel
theorem sourceP302L1261S1O0 : source (302,1261,1,0) = some P302L1261S1O0.box := by decide +kernel
theorem sourceP302L1270S0O0 : source (302,1270,0,0) = some P302L1270S0O0.box := by decide +kernel
theorem sourceP302L1318S0O0 : source (302,1318,0,0) = some P302L1318S0O0.box := by decide +kernel
theorem sourceP302L1327S0O0 : source (302,1327,0,0) = some P302L1327S0O0.box := by decide +kernel
theorem sourceP302L1327S1O0 : source (302,1327,1,0) = some P302L1327S1O0.box := by decide +kernel
theorem sourceP302L1327S2O0 : source (302,1327,2,0) = some P302L1327S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (302,1253,1,0) ∨ k = (302,1254,0,0) ∨ k = (302,1254,1,0) ∨ k = (302,1254,2,0) ∨ k = (302,1254,3,0) ∨ k = (302,1254,4,0) ∨ k = (302,1255,0,0) ∨ k = (302,1255,1,0) ∨ k = (302,1260,1,0) ∨ k = (302,1261,0,0) ∨ k = (302,1261,1,0) ∨ k = (302,1270,0,0) ∨ k = (302,1318,0,0) ∨ k = (302,1327,0,0) ∨ k = (302,1327,1,0) ∨ k = (302,1327,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0302.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P302L1253S1O0.box = b := Option.some.inj (sourceP302L1253S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1253S1O0 p w inside
  · subst k
    have same : P302L1254S0O0.box = b := Option.some.inj (sourceP302L1254S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1254S0O0 p w inside
  · subst k
    have same : P302L1254S1O0.box = b := Option.some.inj (sourceP302L1254S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1254S1O0 p w inside
  · subst k
    have same : P302L1254S2O0.box = b := Option.some.inj (sourceP302L1254S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1254S2O0 p w inside
  · subst k
    have same : P302L1254S3O0.box = b := Option.some.inj (sourceP302L1254S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1254S3O0 p w inside
  · subst k
    have same : P302L1254S4O0.box = b := Option.some.inj (sourceP302L1254S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1254S4O0 p w inside
  · subst k
    have same : P302L1255S0O0.box = b := Option.some.inj (sourceP302L1255S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1255S0O0 p w inside
  · subst k
    have same : P302L1255S1O0.box = b := Option.some.inj (sourceP302L1255S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1255S1O0 p w inside
  · subst k
    have same : P302L1260S1O0.box = b := Option.some.inj (sourceP302L1260S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1260S1O0 p w inside
  · subst k
    have same : P302L1261S0O0.box = b := Option.some.inj (sourceP302L1261S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1261S0O0 p w inside
  · subst k
    have same : P302L1261S1O0.box = b := Option.some.inj (sourceP302L1261S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1261S1O0 p w inside
  · subst k
    have same : P302L1270S0O0.box = b := Option.some.inj (sourceP302L1270S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1270S0O0 p w inside
  · subst k
    have same : P302L1318S0O0.box = b := Option.some.inj (sourceP302L1318S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1318S0O0 p w inside
  · subst k
    have same : P302L1327S0O0.box = b := Option.some.inj (sourceP302L1327S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1327S0O0 p w inside
  · subst k
    have same : P302L1327S1O0.box = b := Option.some.inj (sourceP302L1327S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1327S1O0 p w inside
  · subst k
    have same : P302L1327S2O0.box = b := Option.some.inj (sourceP302L1327S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0302Block0007.rowP302L1327S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0302Block0007
