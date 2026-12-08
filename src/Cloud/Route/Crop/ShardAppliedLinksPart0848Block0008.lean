import Cloud.Route.Crop.AppliedLinksPart0848Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,1890,5,0),P848L1890S5O0.box),((848,1890,6,0),P848L1890S6O0.box),((848,1893,6,0),P848L1893S6O0.box),((848,2011,2,0),P848L2011S2O0.box),((848,2154,3,0),P848L2154S3O0.box),((848,2306,5,0),P848L2306S5O0.box),((848,2306,6,0),P848L2306S6O0.box),((848,2329,2,0),P848L2329S2O0.box),((848,2329,5,0),P848L2329S5O0.box),((848,2333,2,0),P848L2333S2O0.box),((848,2337,0,0),P848L2337S0O0.box),((848,2337,4,0),P848L2337S4O0.box),((848,2337,5,0),P848L2337S5O0.box),((848,2420,0,0),P848L2420S0O0.box),((848,2779,5,0),P848L2779S5O0.box),((848,2780,3,0),P848L2780S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L1890S5O0 : source (848,1890,5,0) = some P848L1890S5O0.box := by decide +kernel
theorem sourceP848L1890S6O0 : source (848,1890,6,0) = some P848L1890S6O0.box := by decide +kernel
theorem sourceP848L1893S6O0 : source (848,1893,6,0) = some P848L1893S6O0.box := by decide +kernel
theorem sourceP848L2011S2O0 : source (848,2011,2,0) = some P848L2011S2O0.box := by decide +kernel
theorem sourceP848L2154S3O0 : source (848,2154,3,0) = some P848L2154S3O0.box := by decide +kernel
theorem sourceP848L2306S5O0 : source (848,2306,5,0) = some P848L2306S5O0.box := by decide +kernel
theorem sourceP848L2306S6O0 : source (848,2306,6,0) = some P848L2306S6O0.box := by decide +kernel
theorem sourceP848L2329S2O0 : source (848,2329,2,0) = some P848L2329S2O0.box := by decide +kernel
theorem sourceP848L2329S5O0 : source (848,2329,5,0) = some P848L2329S5O0.box := by decide +kernel
theorem sourceP848L2333S2O0 : source (848,2333,2,0) = some P848L2333S2O0.box := by decide +kernel
theorem sourceP848L2337S0O0 : source (848,2337,0,0) = some P848L2337S0O0.box := by decide +kernel
theorem sourceP848L2337S4O0 : source (848,2337,4,0) = some P848L2337S4O0.box := by decide +kernel
theorem sourceP848L2337S5O0 : source (848,2337,5,0) = some P848L2337S5O0.box := by decide +kernel
theorem sourceP848L2420S0O0 : source (848,2420,0,0) = some P848L2420S0O0.box := by decide +kernel
theorem sourceP848L2779S5O0 : source (848,2779,5,0) = some P848L2779S5O0.box := by decide +kernel
theorem sourceP848L2780S3O0 : source (848,2780,3,0) = some P848L2780S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,1890,5,0) ∨ k = (848,1890,6,0) ∨ k = (848,1893,6,0) ∨ k = (848,2011,2,0) ∨ k = (848,2154,3,0) ∨ k = (848,2306,5,0) ∨ k = (848,2306,6,0) ∨ k = (848,2329,2,0) ∨ k = (848,2329,5,0) ∨ k = (848,2333,2,0) ∨ k = (848,2337,0,0) ∨ k = (848,2337,4,0) ∨ k = (848,2337,5,0) ∨ k = (848,2420,0,0) ∨ k = (848,2779,5,0) ∨ k = (848,2780,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L1890S5O0.box = b := Option.some.inj (sourceP848L1890S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L1890S5O0 p w inside
  · subst k
    have same : P848L1890S6O0.box = b := Option.some.inj (sourceP848L1890S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L1890S6O0 p w inside
  · subst k
    have same : P848L1893S6O0.box = b := Option.some.inj (sourceP848L1893S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L1893S6O0 p w inside
  · subst k
    have same : P848L2011S2O0.box = b := Option.some.inj (sourceP848L2011S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2011S2O0 p w inside
  · subst k
    have same : P848L2154S3O0.box = b := Option.some.inj (sourceP848L2154S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2154S3O0 p w inside
  · subst k
    have same : P848L2306S5O0.box = b := Option.some.inj (sourceP848L2306S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2306S5O0 p w inside
  · subst k
    have same : P848L2306S6O0.box = b := Option.some.inj (sourceP848L2306S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2306S6O0 p w inside
  · subst k
    have same : P848L2329S2O0.box = b := Option.some.inj (sourceP848L2329S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2329S2O0 p w inside
  · subst k
    have same : P848L2329S5O0.box = b := Option.some.inj (sourceP848L2329S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2329S5O0 p w inside
  · subst k
    have same : P848L2333S2O0.box = b := Option.some.inj (sourceP848L2333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2333S2O0 p w inside
  · subst k
    have same : P848L2337S0O0.box = b := Option.some.inj (sourceP848L2337S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2337S0O0 p w inside
  · subst k
    have same : P848L2337S4O0.box = b := Option.some.inj (sourceP848L2337S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2337S4O0 p w inside
  · subst k
    have same : P848L2337S5O0.box = b := Option.some.inj (sourceP848L2337S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2337S5O0 p w inside
  · subst k
    have same : P848L2420S0O0.box = b := Option.some.inj (sourceP848L2420S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2420S0O0 p w inside
  · subst k
    have same : P848L2779S5O0.box = b := Option.some.inj (sourceP848L2779S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2779S5O0 p w inside
  · subst k
    have same : P848L2780S3O0.box = b := Option.some.inj (sourceP848L2780S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0008.rowP848L2780S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0008
