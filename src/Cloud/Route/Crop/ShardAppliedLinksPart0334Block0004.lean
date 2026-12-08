import Cloud.Route.Crop.AppliedLinksPart0334Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((334,1295,3,0),P334L1295S3O0.box),((334,1314,0,0),P334L1314S0O0.box),((334,1314,7,0),P334L1314S7O0.box),((334,1315,5,0),P334L1315S5O0.box),((334,1327,5,0),P334L1327S5O0.box),((334,1386,0,0),P334L1386S0O0.box),((334,1386,2,0),P334L1386S2O0.box),((334,1409,0,0),P334L1409S0O0.box),((334,1409,1,0),P334L1409S1O0.box),((334,1409,3,0),P334L1409S3O0.box),((334,1409,4,0),P334L1409S4O0.box),((334,1507,4,0),P334L1507S4O0.box),((334,1520,0,0),P334L1520S0O0.box),((334,1566,0,0),P334L1566S0O0.box),((334,1595,3,0),P334L1595S3O0.box),((334,1595,7,0),P334L1595S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP334L1295S3O0 : source (334,1295,3,0) = some P334L1295S3O0.box := by decide +kernel
theorem sourceP334L1314S0O0 : source (334,1314,0,0) = some P334L1314S0O0.box := by decide +kernel
theorem sourceP334L1314S7O0 : source (334,1314,7,0) = some P334L1314S7O0.box := by decide +kernel
theorem sourceP334L1315S5O0 : source (334,1315,5,0) = some P334L1315S5O0.box := by decide +kernel
theorem sourceP334L1327S5O0 : source (334,1327,5,0) = some P334L1327S5O0.box := by decide +kernel
theorem sourceP334L1386S0O0 : source (334,1386,0,0) = some P334L1386S0O0.box := by decide +kernel
theorem sourceP334L1386S2O0 : source (334,1386,2,0) = some P334L1386S2O0.box := by decide +kernel
theorem sourceP334L1409S0O0 : source (334,1409,0,0) = some P334L1409S0O0.box := by decide +kernel
theorem sourceP334L1409S1O0 : source (334,1409,1,0) = some P334L1409S1O0.box := by decide +kernel
theorem sourceP334L1409S3O0 : source (334,1409,3,0) = some P334L1409S3O0.box := by decide +kernel
theorem sourceP334L1409S4O0 : source (334,1409,4,0) = some P334L1409S4O0.box := by decide +kernel
theorem sourceP334L1507S4O0 : source (334,1507,4,0) = some P334L1507S4O0.box := by decide +kernel
theorem sourceP334L1520S0O0 : source (334,1520,0,0) = some P334L1520S0O0.box := by decide +kernel
theorem sourceP334L1566S0O0 : source (334,1566,0,0) = some P334L1566S0O0.box := by decide +kernel
theorem sourceP334L1595S3O0 : source (334,1595,3,0) = some P334L1595S3O0.box := by decide +kernel
theorem sourceP334L1595S7O0 : source (334,1595,7,0) = some P334L1595S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (334,1295,3,0) ∨ k = (334,1314,0,0) ∨ k = (334,1314,7,0) ∨ k = (334,1315,5,0) ∨ k = (334,1327,5,0) ∨ k = (334,1386,0,0) ∨ k = (334,1386,2,0) ∨ k = (334,1409,0,0) ∨ k = (334,1409,1,0) ∨ k = (334,1409,3,0) ∨ k = (334,1409,4,0) ∨ k = (334,1507,4,0) ∨ k = (334,1520,0,0) ∨ k = (334,1566,0,0) ∨ k = (334,1595,3,0) ∨ k = (334,1595,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0334.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P334L1295S3O0.box = b := Option.some.inj (sourceP334L1295S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1295S3O0 p w inside
  · subst k
    have same : P334L1314S0O0.box = b := Option.some.inj (sourceP334L1314S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1314S0O0 p w inside
  · subst k
    have same : P334L1314S7O0.box = b := Option.some.inj (sourceP334L1314S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1314S7O0 p w inside
  · subst k
    have same : P334L1315S5O0.box = b := Option.some.inj (sourceP334L1315S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1315S5O0 p w inside
  · subst k
    have same : P334L1327S5O0.box = b := Option.some.inj (sourceP334L1327S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1327S5O0 p w inside
  · subst k
    have same : P334L1386S0O0.box = b := Option.some.inj (sourceP334L1386S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1386S0O0 p w inside
  · subst k
    have same : P334L1386S2O0.box = b := Option.some.inj (sourceP334L1386S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1386S2O0 p w inside
  · subst k
    have same : P334L1409S0O0.box = b := Option.some.inj (sourceP334L1409S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1409S0O0 p w inside
  · subst k
    have same : P334L1409S1O0.box = b := Option.some.inj (sourceP334L1409S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1409S1O0 p w inside
  · subst k
    have same : P334L1409S3O0.box = b := Option.some.inj (sourceP334L1409S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1409S3O0 p w inside
  · subst k
    have same : P334L1409S4O0.box = b := Option.some.inj (sourceP334L1409S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1409S4O0 p w inside
  · subst k
    have same : P334L1507S4O0.box = b := Option.some.inj (sourceP334L1507S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1507S4O0 p w inside
  · subst k
    have same : P334L1520S0O0.box = b := Option.some.inj (sourceP334L1520S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1520S0O0 p w inside
  · subst k
    have same : P334L1566S0O0.box = b := Option.some.inj (sourceP334L1566S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1566S0O0 p w inside
  · subst k
    have same : P334L1595S3O0.box = b := Option.some.inj (sourceP334L1595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1595S3O0 p w inside
  · subst k
    have same : P334L1595S7O0.box = b := Option.some.inj (sourceP334L1595S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0334Block0004.rowP334L1595S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0334Block0004
