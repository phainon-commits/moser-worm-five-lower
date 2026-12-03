import Cloud.Route.Crop.AppliedLinksPart0000Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,7628,0,0),P0L7628S0O0.box),((0,7628,1,0),P0L7628S1O0.box),((0,7628,3,0),P0L7628S3O0.box),((0,7635,0,0),P0L7635S0O0.box),((0,7635,1,0),P0L7635S1O0.box),((0,7635,2,0),P0L7635S2O0.box),((0,7635,3,0),P0L7635S3O0.box),((0,7642,0,0),P0L7642S0O0.box),((0,7642,1,0),P0L7642S1O0.box),((0,7645,0,0),P0L7645S0O0.box),((0,7645,1,0),P0L7645S1O0.box),((0,7645,2,0),P0L7645S2O0.box),((0,7645,3,0),P0L7645S3O0.box),((0,7657,0,0),P0L7657S0O0.box),((0,7657,2,0),P0L7657S2O0.box),((0,7657,3,0),P0L7657S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L7628S0O0 : source (0,7628,0,0) = some P0L7628S0O0.box := by decide +kernel
theorem sourceP0L7628S1O0 : source (0,7628,1,0) = some P0L7628S1O0.box := by decide +kernel
theorem sourceP0L7628S3O0 : source (0,7628,3,0) = some P0L7628S3O0.box := by decide +kernel
theorem sourceP0L7635S0O0 : source (0,7635,0,0) = some P0L7635S0O0.box := by decide +kernel
theorem sourceP0L7635S1O0 : source (0,7635,1,0) = some P0L7635S1O0.box := by decide +kernel
theorem sourceP0L7635S2O0 : source (0,7635,2,0) = some P0L7635S2O0.box := by decide +kernel
theorem sourceP0L7635S3O0 : source (0,7635,3,0) = some P0L7635S3O0.box := by decide +kernel
theorem sourceP0L7642S0O0 : source (0,7642,0,0) = some P0L7642S0O0.box := by decide +kernel
theorem sourceP0L7642S1O0 : source (0,7642,1,0) = some P0L7642S1O0.box := by decide +kernel
theorem sourceP0L7645S0O0 : source (0,7645,0,0) = some P0L7645S0O0.box := by decide +kernel
theorem sourceP0L7645S1O0 : source (0,7645,1,0) = some P0L7645S1O0.box := by decide +kernel
theorem sourceP0L7645S2O0 : source (0,7645,2,0) = some P0L7645S2O0.box := by decide +kernel
theorem sourceP0L7645S3O0 : source (0,7645,3,0) = some P0L7645S3O0.box := by decide +kernel
theorem sourceP0L7657S0O0 : source (0,7657,0,0) = some P0L7657S0O0.box := by decide +kernel
theorem sourceP0L7657S2O0 : source (0,7657,2,0) = some P0L7657S2O0.box := by decide +kernel
theorem sourceP0L7657S3O0 : source (0,7657,3,0) = some P0L7657S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,7628,0,0) ∨ k = (0,7628,1,0) ∨ k = (0,7628,3,0) ∨ k = (0,7635,0,0) ∨ k = (0,7635,1,0) ∨ k = (0,7635,2,0) ∨ k = (0,7635,3,0) ∨ k = (0,7642,0,0) ∨ k = (0,7642,1,0) ∨ k = (0,7645,0,0) ∨ k = (0,7645,1,0) ∨ k = (0,7645,2,0) ∨ k = (0,7645,3,0) ∨ k = (0,7657,0,0) ∨ k = (0,7657,2,0) ∨ k = (0,7657,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L7628S0O0.box = b := Option.some.inj (sourceP0L7628S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7628S0O0 p w inside
  · subst k
    have same : P0L7628S1O0.box = b := Option.some.inj (sourceP0L7628S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7628S1O0 p w inside
  · subst k
    have same : P0L7628S3O0.box = b := Option.some.inj (sourceP0L7628S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7628S3O0 p w inside
  · subst k
    have same : P0L7635S0O0.box = b := Option.some.inj (sourceP0L7635S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7635S0O0 p w inside
  · subst k
    have same : P0L7635S1O0.box = b := Option.some.inj (sourceP0L7635S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7635S1O0 p w inside
  · subst k
    have same : P0L7635S2O0.box = b := Option.some.inj (sourceP0L7635S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7635S2O0 p w inside
  · subst k
    have same : P0L7635S3O0.box = b := Option.some.inj (sourceP0L7635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7635S3O0 p w inside
  · subst k
    have same : P0L7642S0O0.box = b := Option.some.inj (sourceP0L7642S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7642S0O0 p w inside
  · subst k
    have same : P0L7642S1O0.box = b := Option.some.inj (sourceP0L7642S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7642S1O0 p w inside
  · subst k
    have same : P0L7645S0O0.box = b := Option.some.inj (sourceP0L7645S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7645S0O0 p w inside
  · subst k
    have same : P0L7645S1O0.box = b := Option.some.inj (sourceP0L7645S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7645S1O0 p w inside
  · subst k
    have same : P0L7645S2O0.box = b := Option.some.inj (sourceP0L7645S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7645S2O0 p w inside
  · subst k
    have same : P0L7645S3O0.box = b := Option.some.inj (sourceP0L7645S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7645S3O0 p w inside
  · subst k
    have same : P0L7657S0O0.box = b := Option.some.inj (sourceP0L7657S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7657S0O0 p w inside
  · subst k
    have same : P0L7657S2O0.box = b := Option.some.inj (sourceP0L7657S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7657S2O0 p w inside
  · subst k
    have same : P0L7657S3O0.box = b := Option.some.inj (sourceP0L7657S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0015.rowP0L7657S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0015
