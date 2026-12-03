import Cloud.Route.Crop.AppliedLinksPart0334Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,1145,2,0),P334L1145S2O0.box),((334,1177,0,0),P334L1177S0O0.box),((334,1177,3,0),P334L1177S3O0.box),((334,1178,0,0),P334L1178S0O0.box),((334,1178,1,0),P334L1178S1O0.box),((334,1198,1,0),P334L1198S1O0.box),((334,1251,0,0),P334L1251S0O0.box),((334,1259,1,0),P334L1259S1O0.box),((334,1280,0,0),P334L1280S0O0.box),((334,1280,1,0),P334L1280S1O0.box),((334,1292,0,0),P334L1292S0O0.box),((334,1292,1,0),P334L1292S1O0.box),((334,1292,2,0),P334L1292S2O0.box),((334,1295,0,0),P334L1295S0O0.box),((334,1295,1,0),P334L1295S1O0.box),((334,1295,2,0),P334L1295S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L1145S2O0 : source (334,1145,2,0) = some P334L1145S2O0.box := by decide +kernel
theorem sourceP334L1177S0O0 : source (334,1177,0,0) = some P334L1177S0O0.box := by decide +kernel
theorem sourceP334L1177S3O0 : source (334,1177,3,0) = some P334L1177S3O0.box := by decide +kernel
theorem sourceP334L1178S0O0 : source (334,1178,0,0) = some P334L1178S0O0.box := by decide +kernel
theorem sourceP334L1178S1O0 : source (334,1178,1,0) = some P334L1178S1O0.box := by decide +kernel
theorem sourceP334L1198S1O0 : source (334,1198,1,0) = some P334L1198S1O0.box := by decide +kernel
theorem sourceP334L1251S0O0 : source (334,1251,0,0) = some P334L1251S0O0.box := by decide +kernel
theorem sourceP334L1259S1O0 : source (334,1259,1,0) = some P334L1259S1O0.box := by decide +kernel
theorem sourceP334L1280S0O0 : source (334,1280,0,0) = some P334L1280S0O0.box := by decide +kernel
theorem sourceP334L1280S1O0 : source (334,1280,1,0) = some P334L1280S1O0.box := by decide +kernel
theorem sourceP334L1292S0O0 : source (334,1292,0,0) = some P334L1292S0O0.box := by decide +kernel
theorem sourceP334L1292S1O0 : source (334,1292,1,0) = some P334L1292S1O0.box := by decide +kernel
theorem sourceP334L1292S2O0 : source (334,1292,2,0) = some P334L1292S2O0.box := by decide +kernel
theorem sourceP334L1295S0O0 : source (334,1295,0,0) = some P334L1295S0O0.box := by decide +kernel
theorem sourceP334L1295S1O0 : source (334,1295,1,0) = some P334L1295S1O0.box := by decide +kernel
theorem sourceP334L1295S2O0 : source (334,1295,2,0) = some P334L1295S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,1145,2,0) ∨ k = (334,1177,0,0) ∨ k = (334,1177,3,0) ∨ k = (334,1178,0,0) ∨ k = (334,1178,1,0) ∨ k = (334,1198,1,0) ∨ k = (334,1251,0,0) ∨ k = (334,1259,1,0) ∨ k = (334,1280,0,0) ∨ k = (334,1280,1,0) ∨ k = (334,1292,0,0) ∨ k = (334,1292,1,0) ∨ k = (334,1292,2,0) ∨ k = (334,1295,0,0) ∨ k = (334,1295,1,0) ∨ k = (334,1295,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L1145S2O0.box = b := Option.some.inj (sourceP334L1145S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1145S2O0 p w inside
  · subst k
    have same : P334L1177S0O0.box = b := Option.some.inj (sourceP334L1177S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1177S0O0 p w inside
  · subst k
    have same : P334L1177S3O0.box = b := Option.some.inj (sourceP334L1177S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1177S3O0 p w inside
  · subst k
    have same : P334L1178S0O0.box = b := Option.some.inj (sourceP334L1178S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1178S0O0 p w inside
  · subst k
    have same : P334L1178S1O0.box = b := Option.some.inj (sourceP334L1178S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1178S1O0 p w inside
  · subst k
    have same : P334L1198S1O0.box = b := Option.some.inj (sourceP334L1198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1198S1O0 p w inside
  · subst k
    have same : P334L1251S0O0.box = b := Option.some.inj (sourceP334L1251S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1251S0O0 p w inside
  · subst k
    have same : P334L1259S1O0.box = b := Option.some.inj (sourceP334L1259S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1259S1O0 p w inside
  · subst k
    have same : P334L1280S0O0.box = b := Option.some.inj (sourceP334L1280S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1280S0O0 p w inside
  · subst k
    have same : P334L1280S1O0.box = b := Option.some.inj (sourceP334L1280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1280S1O0 p w inside
  · subst k
    have same : P334L1292S0O0.box = b := Option.some.inj (sourceP334L1292S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1292S0O0 p w inside
  · subst k
    have same : P334L1292S1O0.box = b := Option.some.inj (sourceP334L1292S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1292S1O0 p w inside
  · subst k
    have same : P334L1292S2O0.box = b := Option.some.inj (sourceP334L1292S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1292S2O0 p w inside
  · subst k
    have same : P334L1295S0O0.box = b := Option.some.inj (sourceP334L1295S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1295S0O0 p w inside
  · subst k
    have same : P334L1295S1O0.box = b := Option.some.inj (sourceP334L1295S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1295S1O0 p w inside
  · subst k
    have same : P334L1295S2O0.box = b := Option.some.inj (sourceP334L1295S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0003.rowP334L1295S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0003
