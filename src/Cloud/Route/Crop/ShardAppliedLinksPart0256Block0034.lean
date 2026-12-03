import Cloud.Route.Crop.AppliedLinksPart0256Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,11454,3,0),P256L11454S3O0.box),((256,11486,0,0),P256L11486S0O0.box),((256,11486,2,0),P256L11486S2O0.box),((256,11486,4,0),P256L11486S4O0.box),((256,11566,0,0),P256L11566S0O0.box),((256,11575,0,0),P256L11575S0O0.box),((256,11575,2,0),P256L11575S2O0.box),((256,11615,0,0),P256L11615S0O0.box),((256,11615,1,0),P256L11615S1O0.box),((256,11633,0,0),P256L11633S0O0.box),((256,11652,0,0),P256L11652S0O0.box),((256,11652,1,0),P256L11652S1O0.box),((256,11676,1,0),P256L11676S1O0.box),((256,11676,3,0),P256L11676S3O0.box),((256,11739,0,0),P256L11739S0O0.box),((256,11739,1,0),P256L11739S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L11454S3O0 : source (256,11454,3,0) = some P256L11454S3O0.box := by decide +kernel
theorem sourceP256L11486S0O0 : source (256,11486,0,0) = some P256L11486S0O0.box := by decide +kernel
theorem sourceP256L11486S2O0 : source (256,11486,2,0) = some P256L11486S2O0.box := by decide +kernel
theorem sourceP256L11486S4O0 : source (256,11486,4,0) = some P256L11486S4O0.box := by decide +kernel
theorem sourceP256L11566S0O0 : source (256,11566,0,0) = some P256L11566S0O0.box := by decide +kernel
theorem sourceP256L11575S0O0 : source (256,11575,0,0) = some P256L11575S0O0.box := by decide +kernel
theorem sourceP256L11575S2O0 : source (256,11575,2,0) = some P256L11575S2O0.box := by decide +kernel
theorem sourceP256L11615S0O0 : source (256,11615,0,0) = some P256L11615S0O0.box := by decide +kernel
theorem sourceP256L11615S1O0 : source (256,11615,1,0) = some P256L11615S1O0.box := by decide +kernel
theorem sourceP256L11633S0O0 : source (256,11633,0,0) = some P256L11633S0O0.box := by decide +kernel
theorem sourceP256L11652S0O0 : source (256,11652,0,0) = some P256L11652S0O0.box := by decide +kernel
theorem sourceP256L11652S1O0 : source (256,11652,1,0) = some P256L11652S1O0.box := by decide +kernel
theorem sourceP256L11676S1O0 : source (256,11676,1,0) = some P256L11676S1O0.box := by decide +kernel
theorem sourceP256L11676S3O0 : source (256,11676,3,0) = some P256L11676S3O0.box := by decide +kernel
theorem sourceP256L11739S0O0 : source (256,11739,0,0) = some P256L11739S0O0.box := by decide +kernel
theorem sourceP256L11739S1O0 : source (256,11739,1,0) = some P256L11739S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,11454,3,0) ∨ k = (256,11486,0,0) ∨ k = (256,11486,2,0) ∨ k = (256,11486,4,0) ∨ k = (256,11566,0,0) ∨ k = (256,11575,0,0) ∨ k = (256,11575,2,0) ∨ k = (256,11615,0,0) ∨ k = (256,11615,1,0) ∨ k = (256,11633,0,0) ∨ k = (256,11652,0,0) ∨ k = (256,11652,1,0) ∨ k = (256,11676,1,0) ∨ k = (256,11676,3,0) ∨ k = (256,11739,0,0) ∨ k = (256,11739,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L11454S3O0.box = b := Option.some.inj (sourceP256L11454S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11454S3O0 p w inside
  · subst k
    have same : P256L11486S0O0.box = b := Option.some.inj (sourceP256L11486S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11486S0O0 p w inside
  · subst k
    have same : P256L11486S2O0.box = b := Option.some.inj (sourceP256L11486S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11486S2O0 p w inside
  · subst k
    have same : P256L11486S4O0.box = b := Option.some.inj (sourceP256L11486S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11486S4O0 p w inside
  · subst k
    have same : P256L11566S0O0.box = b := Option.some.inj (sourceP256L11566S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11566S0O0 p w inside
  · subst k
    have same : P256L11575S0O0.box = b := Option.some.inj (sourceP256L11575S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11575S0O0 p w inside
  · subst k
    have same : P256L11575S2O0.box = b := Option.some.inj (sourceP256L11575S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11575S2O0 p w inside
  · subst k
    have same : P256L11615S0O0.box = b := Option.some.inj (sourceP256L11615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11615S0O0 p w inside
  · subst k
    have same : P256L11615S1O0.box = b := Option.some.inj (sourceP256L11615S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11615S1O0 p w inside
  · subst k
    have same : P256L11633S0O0.box = b := Option.some.inj (sourceP256L11633S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11633S0O0 p w inside
  · subst k
    have same : P256L11652S0O0.box = b := Option.some.inj (sourceP256L11652S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11652S0O0 p w inside
  · subst k
    have same : P256L11652S1O0.box = b := Option.some.inj (sourceP256L11652S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11652S1O0 p w inside
  · subst k
    have same : P256L11676S1O0.box = b := Option.some.inj (sourceP256L11676S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11676S1O0 p w inside
  · subst k
    have same : P256L11676S3O0.box = b := Option.some.inj (sourceP256L11676S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11676S3O0 p w inside
  · subst k
    have same : P256L11739S0O0.box = b := Option.some.inj (sourceP256L11739S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11739S0O0 p w inside
  · subst k
    have same : P256L11739S1O0.box = b := Option.some.inj (sourceP256L11739S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0034.rowP256L11739S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0034
