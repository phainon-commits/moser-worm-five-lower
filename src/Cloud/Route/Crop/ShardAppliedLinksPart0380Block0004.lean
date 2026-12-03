import Cloud.Route.Crop.AppliedLinksPart0380Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((380,1193,1,0),P380L1193S1O0.box),((380,1304,1,0),P380L1304S1O0.box),((380,1304,2,0),P380L1304S2O0.box),((380,1349,0,0),P380L1349S0O0.box),((380,1349,1,0),P380L1349S1O0.box),((380,1383,0,0),P380L1383S0O0.box),((380,1661,6,0),P380L1661S6O0.box),((380,1666,0,0),P380L1666S0O0.box),((380,1666,1,0),P380L1666S1O0.box),((380,2040,0,0),P380L2040S0O0.box),((380,2040,2,0),P380L2040S2O0.box),((380,2040,3,0),P380L2040S3O0.box),((380,2080,0,0),P380L2080S0O0.box),((380,2080,1,0),P380L2080S1O0.box),((380,2080,2,0),P380L2080S2O0.box),((380,2080,3,0),P380L2080S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP380L1193S1O0 : source (380,1193,1,0) = some P380L1193S1O0.box := by decide +kernel
theorem sourceP380L1304S1O0 : source (380,1304,1,0) = some P380L1304S1O0.box := by decide +kernel
theorem sourceP380L1304S2O0 : source (380,1304,2,0) = some P380L1304S2O0.box := by decide +kernel
theorem sourceP380L1349S0O0 : source (380,1349,0,0) = some P380L1349S0O0.box := by decide +kernel
theorem sourceP380L1349S1O0 : source (380,1349,1,0) = some P380L1349S1O0.box := by decide +kernel
theorem sourceP380L1383S0O0 : source (380,1383,0,0) = some P380L1383S0O0.box := by decide +kernel
theorem sourceP380L1661S6O0 : source (380,1661,6,0) = some P380L1661S6O0.box := by decide +kernel
theorem sourceP380L1666S0O0 : source (380,1666,0,0) = some P380L1666S0O0.box := by decide +kernel
theorem sourceP380L1666S1O0 : source (380,1666,1,0) = some P380L1666S1O0.box := by decide +kernel
theorem sourceP380L2040S0O0 : source (380,2040,0,0) = some P380L2040S0O0.box := by decide +kernel
theorem sourceP380L2040S2O0 : source (380,2040,2,0) = some P380L2040S2O0.box := by decide +kernel
theorem sourceP380L2040S3O0 : source (380,2040,3,0) = some P380L2040S3O0.box := by decide +kernel
theorem sourceP380L2080S0O0 : source (380,2080,0,0) = some P380L2080S0O0.box := by decide +kernel
theorem sourceP380L2080S1O0 : source (380,2080,1,0) = some P380L2080S1O0.box := by decide +kernel
theorem sourceP380L2080S2O0 : source (380,2080,2,0) = some P380L2080S2O0.box := by decide +kernel
theorem sourceP380L2080S3O0 : source (380,2080,3,0) = some P380L2080S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (380,1193,1,0) ∨ k = (380,1304,1,0) ∨ k = (380,1304,2,0) ∨ k = (380,1349,0,0) ∨ k = (380,1349,1,0) ∨ k = (380,1383,0,0) ∨ k = (380,1661,6,0) ∨ k = (380,1666,0,0) ∨ k = (380,1666,1,0) ∨ k = (380,2040,0,0) ∨ k = (380,2040,2,0) ∨ k = (380,2040,3,0) ∨ k = (380,2080,0,0) ∨ k = (380,2080,1,0) ∨ k = (380,2080,2,0) ∨ k = (380,2080,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0380.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P380L1193S1O0.box = b := Option.some.inj (sourceP380L1193S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1193S1O0 p w inside
  · subst k
    have same : P380L1304S1O0.box = b := Option.some.inj (sourceP380L1304S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1304S1O0 p w inside
  · subst k
    have same : P380L1304S2O0.box = b := Option.some.inj (sourceP380L1304S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1304S2O0 p w inside
  · subst k
    have same : P380L1349S0O0.box = b := Option.some.inj (sourceP380L1349S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1349S0O0 p w inside
  · subst k
    have same : P380L1349S1O0.box = b := Option.some.inj (sourceP380L1349S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1349S1O0 p w inside
  · subst k
    have same : P380L1383S0O0.box = b := Option.some.inj (sourceP380L1383S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1383S0O0 p w inside
  · subst k
    have same : P380L1661S6O0.box = b := Option.some.inj (sourceP380L1661S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1661S6O0 p w inside
  · subst k
    have same : P380L1666S0O0.box = b := Option.some.inj (sourceP380L1666S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1666S0O0 p w inside
  · subst k
    have same : P380L1666S1O0.box = b := Option.some.inj (sourceP380L1666S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L1666S1O0 p w inside
  · subst k
    have same : P380L2040S0O0.box = b := Option.some.inj (sourceP380L2040S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2040S0O0 p w inside
  · subst k
    have same : P380L2040S2O0.box = b := Option.some.inj (sourceP380L2040S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2040S2O0 p w inside
  · subst k
    have same : P380L2040S3O0.box = b := Option.some.inj (sourceP380L2040S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2040S3O0 p w inside
  · subst k
    have same : P380L2080S0O0.box = b := Option.some.inj (sourceP380L2080S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2080S0O0 p w inside
  · subst k
    have same : P380L2080S1O0.box = b := Option.some.inj (sourceP380L2080S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2080S1O0 p w inside
  · subst k
    have same : P380L2080S2O0.box = b := Option.some.inj (sourceP380L2080S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2080S2O0 p w inside
  · subst k
    have same : P380L2080S3O0.box = b := Option.some.inj (sourceP380L2080S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0380Block0004.rowP380L2080S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0380Block0004
