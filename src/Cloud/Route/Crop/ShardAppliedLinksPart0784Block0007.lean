import Cloud.Route.Crop.AppliedLinksPart0784Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,1944,9,0),P784L1944S9O0.box),((784,2063,1,0),P784L2063S1O0.box),((784,2203,6,0),P784L2203S6O0.box),((784,2203,7,0),P784L2203S7O0.box),((784,2203,8,0),P784L2203S8O0.box),((784,2207,2,0),P784L2207S2O0.box),((784,2207,3,0),P784L2207S3O0.box),((784,2232,3,0),P784L2232S3O0.box),((784,2232,4,0),P784L2232S4O0.box),((784,2232,5,0),P784L2232S5O0.box),((784,2232,6,0),P784L2232S6O0.box),((784,2233,1,0),P784L2233S1O0.box),((784,2233,2,0),P784L2233S2O0.box),((784,2233,3,0),P784L2233S3O0.box),((784,2233,4,0),P784L2233S4O0.box),((784,2233,5,0),P784L2233S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L1944S9O0 : source (784,1944,9,0) = some P784L1944S9O0.box := by decide +kernel
theorem sourceP784L2063S1O0 : source (784,2063,1,0) = some P784L2063S1O0.box := by decide +kernel
theorem sourceP784L2203S6O0 : source (784,2203,6,0) = some P784L2203S6O0.box := by decide +kernel
theorem sourceP784L2203S7O0 : source (784,2203,7,0) = some P784L2203S7O0.box := by decide +kernel
theorem sourceP784L2203S8O0 : source (784,2203,8,0) = some P784L2203S8O0.box := by decide +kernel
theorem sourceP784L2207S2O0 : source (784,2207,2,0) = some P784L2207S2O0.box := by decide +kernel
theorem sourceP784L2207S3O0 : source (784,2207,3,0) = some P784L2207S3O0.box := by decide +kernel
theorem sourceP784L2232S3O0 : source (784,2232,3,0) = some P784L2232S3O0.box := by decide +kernel
theorem sourceP784L2232S4O0 : source (784,2232,4,0) = some P784L2232S4O0.box := by decide +kernel
theorem sourceP784L2232S5O0 : source (784,2232,5,0) = some P784L2232S5O0.box := by decide +kernel
theorem sourceP784L2232S6O0 : source (784,2232,6,0) = some P784L2232S6O0.box := by decide +kernel
theorem sourceP784L2233S1O0 : source (784,2233,1,0) = some P784L2233S1O0.box := by decide +kernel
theorem sourceP784L2233S2O0 : source (784,2233,2,0) = some P784L2233S2O0.box := by decide +kernel
theorem sourceP784L2233S3O0 : source (784,2233,3,0) = some P784L2233S3O0.box := by decide +kernel
theorem sourceP784L2233S4O0 : source (784,2233,4,0) = some P784L2233S4O0.box := by decide +kernel
theorem sourceP784L2233S5O0 : source (784,2233,5,0) = some P784L2233S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,1944,9,0) ∨ k = (784,2063,1,0) ∨ k = (784,2203,6,0) ∨ k = (784,2203,7,0) ∨ k = (784,2203,8,0) ∨ k = (784,2207,2,0) ∨ k = (784,2207,3,0) ∨ k = (784,2232,3,0) ∨ k = (784,2232,4,0) ∨ k = (784,2232,5,0) ∨ k = (784,2232,6,0) ∨ k = (784,2233,1,0) ∨ k = (784,2233,2,0) ∨ k = (784,2233,3,0) ∨ k = (784,2233,4,0) ∨ k = (784,2233,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L1944S9O0.box = b := Option.some.inj (sourceP784L1944S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L1944S9O0 p w inside
  · subst k
    have same : P784L2063S1O0.box = b := Option.some.inj (sourceP784L2063S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2063S1O0 p w inside
  · subst k
    have same : P784L2203S6O0.box = b := Option.some.inj (sourceP784L2203S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2203S6O0 p w inside
  · subst k
    have same : P784L2203S7O0.box = b := Option.some.inj (sourceP784L2203S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2203S7O0 p w inside
  · subst k
    have same : P784L2203S8O0.box = b := Option.some.inj (sourceP784L2203S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2203S8O0 p w inside
  · subst k
    have same : P784L2207S2O0.box = b := Option.some.inj (sourceP784L2207S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2207S2O0 p w inside
  · subst k
    have same : P784L2207S3O0.box = b := Option.some.inj (sourceP784L2207S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2207S3O0 p w inside
  · subst k
    have same : P784L2232S3O0.box = b := Option.some.inj (sourceP784L2232S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2232S3O0 p w inside
  · subst k
    have same : P784L2232S4O0.box = b := Option.some.inj (sourceP784L2232S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2232S4O0 p w inside
  · subst k
    have same : P784L2232S5O0.box = b := Option.some.inj (sourceP784L2232S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2232S5O0 p w inside
  · subst k
    have same : P784L2232S6O0.box = b := Option.some.inj (sourceP784L2232S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2232S6O0 p w inside
  · subst k
    have same : P784L2233S1O0.box = b := Option.some.inj (sourceP784L2233S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2233S1O0 p w inside
  · subst k
    have same : P784L2233S2O0.box = b := Option.some.inj (sourceP784L2233S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2233S2O0 p w inside
  · subst k
    have same : P784L2233S3O0.box = b := Option.some.inj (sourceP784L2233S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2233S3O0 p w inside
  · subst k
    have same : P784L2233S4O0.box = b := Option.some.inj (sourceP784L2233S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2233S4O0 p w inside
  · subst k
    have same : P784L2233S5O0.box = b := Option.some.inj (sourceP784L2233S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0007.rowP784L2233S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0007
