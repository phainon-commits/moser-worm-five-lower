import Cloud.Route.Crop.AppliedLinksPart0369Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,1567,3,0),P369L1567S3O0.box),((369,1605,0,0),P369L1605S0O0.box),((369,1605,1,0),P369L1605S1O0.box),((369,1605,2,0),P369L1605S2O0.box),((369,1605,3,0),P369L1605S3O0.box),((369,1605,4,0),P369L1605S4O0.box),((369,1610,0,0),P369L1610S0O0.box),((369,1610,1,0),P369L1610S1O0.box),((369,1616,2,0),P369L1616S2O0.box),((369,1616,3,0),P369L1616S3O0.box),((369,1622,0,0),P369L1622S0O0.box),((369,1622,1,0),P369L1622S1O0.box),((369,1626,0,0),P369L1626S0O0.box),((369,1626,1,0),P369L1626S1O0.box),((369,1626,2,0),P369L1626S2O0.box),((369,1659,1,0),P369L1659S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L1567S3O0 : source (369,1567,3,0) = some P369L1567S3O0.box := by decide +kernel
theorem sourceP369L1605S0O0 : source (369,1605,0,0) = some P369L1605S0O0.box := by decide +kernel
theorem sourceP369L1605S1O0 : source (369,1605,1,0) = some P369L1605S1O0.box := by decide +kernel
theorem sourceP369L1605S2O0 : source (369,1605,2,0) = some P369L1605S2O0.box := by decide +kernel
theorem sourceP369L1605S3O0 : source (369,1605,3,0) = some P369L1605S3O0.box := by decide +kernel
theorem sourceP369L1605S4O0 : source (369,1605,4,0) = some P369L1605S4O0.box := by decide +kernel
theorem sourceP369L1610S0O0 : source (369,1610,0,0) = some P369L1610S0O0.box := by decide +kernel
theorem sourceP369L1610S1O0 : source (369,1610,1,0) = some P369L1610S1O0.box := by decide +kernel
theorem sourceP369L1616S2O0 : source (369,1616,2,0) = some P369L1616S2O0.box := by decide +kernel
theorem sourceP369L1616S3O0 : source (369,1616,3,0) = some P369L1616S3O0.box := by decide +kernel
theorem sourceP369L1622S0O0 : source (369,1622,0,0) = some P369L1622S0O0.box := by decide +kernel
theorem sourceP369L1622S1O0 : source (369,1622,1,0) = some P369L1622S1O0.box := by decide +kernel
theorem sourceP369L1626S0O0 : source (369,1626,0,0) = some P369L1626S0O0.box := by decide +kernel
theorem sourceP369L1626S1O0 : source (369,1626,1,0) = some P369L1626S1O0.box := by decide +kernel
theorem sourceP369L1626S2O0 : source (369,1626,2,0) = some P369L1626S2O0.box := by decide +kernel
theorem sourceP369L1659S1O0 : source (369,1659,1,0) = some P369L1659S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,1567,3,0) ∨ k = (369,1605,0,0) ∨ k = (369,1605,1,0) ∨ k = (369,1605,2,0) ∨ k = (369,1605,3,0) ∨ k = (369,1605,4,0) ∨ k = (369,1610,0,0) ∨ k = (369,1610,1,0) ∨ k = (369,1616,2,0) ∨ k = (369,1616,3,0) ∨ k = (369,1622,0,0) ∨ k = (369,1622,1,0) ∨ k = (369,1626,0,0) ∨ k = (369,1626,1,0) ∨ k = (369,1626,2,0) ∨ k = (369,1659,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L1567S3O0.box = b := Option.some.inj (sourceP369L1567S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1567S3O0 p w inside
  · subst k
    have same : P369L1605S0O0.box = b := Option.some.inj (sourceP369L1605S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1605S0O0 p w inside
  · subst k
    have same : P369L1605S1O0.box = b := Option.some.inj (sourceP369L1605S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1605S1O0 p w inside
  · subst k
    have same : P369L1605S2O0.box = b := Option.some.inj (sourceP369L1605S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1605S2O0 p w inside
  · subst k
    have same : P369L1605S3O0.box = b := Option.some.inj (sourceP369L1605S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1605S3O0 p w inside
  · subst k
    have same : P369L1605S4O0.box = b := Option.some.inj (sourceP369L1605S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1605S4O0 p w inside
  · subst k
    have same : P369L1610S0O0.box = b := Option.some.inj (sourceP369L1610S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1610S0O0 p w inside
  · subst k
    have same : P369L1610S1O0.box = b := Option.some.inj (sourceP369L1610S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1610S1O0 p w inside
  · subst k
    have same : P369L1616S2O0.box = b := Option.some.inj (sourceP369L1616S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1616S2O0 p w inside
  · subst k
    have same : P369L1616S3O0.box = b := Option.some.inj (sourceP369L1616S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1616S3O0 p w inside
  · subst k
    have same : P369L1622S0O0.box = b := Option.some.inj (sourceP369L1622S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1622S0O0 p w inside
  · subst k
    have same : P369L1622S1O0.box = b := Option.some.inj (sourceP369L1622S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1622S1O0 p w inside
  · subst k
    have same : P369L1626S0O0.box = b := Option.some.inj (sourceP369L1626S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1626S0O0 p w inside
  · subst k
    have same : P369L1626S1O0.box = b := Option.some.inj (sourceP369L1626S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1626S1O0 p w inside
  · subst k
    have same : P369L1626S2O0.box = b := Option.some.inj (sourceP369L1626S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1626S2O0 p w inside
  · subst k
    have same : P369L1659S1O0.box = b := Option.some.inj (sourceP369L1659S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0011.rowP369L1659S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0011
