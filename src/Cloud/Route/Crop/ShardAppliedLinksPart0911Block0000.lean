import Cloud.Route.Crop.AppliedLinksPart0911Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((911,260,0,0),P911L260S0O0.box),((911,260,1,0),P911L260S1O0.box),((911,260,2,0),P911L260S2O0.box),((911,260,3,0),P911L260S3O0.box),((911,260,4,0),P911L260S4O0.box),((911,260,5,0),P911L260S5O0.box),((911,599,0,0),P911L599S0O0.box),((911,599,1,0),P911L599S1O0.box),((911,599,2,0),P911L599S2O0.box),((911,1464,0,0),P911L1464S0O0.box),((911,1464,1,0),P911L1464S1O0.box),((911,1464,2,0),P911L1464S2O0.box),((911,1704,0,0),P911L1704S0O0.box),((911,1704,1,0),P911L1704S1O0.box),((911,1704,3,0),P911L1704S3O0.box),((911,1704,4,0),P911L1704S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP911L260S0O0 : source (911,260,0,0) = some P911L260S0O0.box := by decide +kernel
theorem sourceP911L260S1O0 : source (911,260,1,0) = some P911L260S1O0.box := by decide +kernel
theorem sourceP911L260S2O0 : source (911,260,2,0) = some P911L260S2O0.box := by decide +kernel
theorem sourceP911L260S3O0 : source (911,260,3,0) = some P911L260S3O0.box := by decide +kernel
theorem sourceP911L260S4O0 : source (911,260,4,0) = some P911L260S4O0.box := by decide +kernel
theorem sourceP911L260S5O0 : source (911,260,5,0) = some P911L260S5O0.box := by decide +kernel
theorem sourceP911L599S0O0 : source (911,599,0,0) = some P911L599S0O0.box := by decide +kernel
theorem sourceP911L599S1O0 : source (911,599,1,0) = some P911L599S1O0.box := by decide +kernel
theorem sourceP911L599S2O0 : source (911,599,2,0) = some P911L599S2O0.box := by decide +kernel
theorem sourceP911L1464S0O0 : source (911,1464,0,0) = some P911L1464S0O0.box := by decide +kernel
theorem sourceP911L1464S1O0 : source (911,1464,1,0) = some P911L1464S1O0.box := by decide +kernel
theorem sourceP911L1464S2O0 : source (911,1464,2,0) = some P911L1464S2O0.box := by decide +kernel
theorem sourceP911L1704S0O0 : source (911,1704,0,0) = some P911L1704S0O0.box := by decide +kernel
theorem sourceP911L1704S1O0 : source (911,1704,1,0) = some P911L1704S1O0.box := by decide +kernel
theorem sourceP911L1704S3O0 : source (911,1704,3,0) = some P911L1704S3O0.box := by decide +kernel
theorem sourceP911L1704S4O0 : source (911,1704,4,0) = some P911L1704S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (911,260,0,0) ∨ k = (911,260,1,0) ∨ k = (911,260,2,0) ∨ k = (911,260,3,0) ∨ k = (911,260,4,0) ∨ k = (911,260,5,0) ∨ k = (911,599,0,0) ∨ k = (911,599,1,0) ∨ k = (911,599,2,0) ∨ k = (911,1464,0,0) ∨ k = (911,1464,1,0) ∨ k = (911,1464,2,0) ∨ k = (911,1704,0,0) ∨ k = (911,1704,1,0) ∨ k = (911,1704,3,0) ∨ k = (911,1704,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0911.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P911L260S0O0.box = b := Option.some.inj (sourceP911L260S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S0O0 p w inside
  · subst k
    have same : P911L260S1O0.box = b := Option.some.inj (sourceP911L260S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S1O0 p w inside
  · subst k
    have same : P911L260S2O0.box = b := Option.some.inj (sourceP911L260S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S2O0 p w inside
  · subst k
    have same : P911L260S3O0.box = b := Option.some.inj (sourceP911L260S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S3O0 p w inside
  · subst k
    have same : P911L260S4O0.box = b := Option.some.inj (sourceP911L260S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S4O0 p w inside
  · subst k
    have same : P911L260S5O0.box = b := Option.some.inj (sourceP911L260S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L260S5O0 p w inside
  · subst k
    have same : P911L599S0O0.box = b := Option.some.inj (sourceP911L599S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L599S0O0 p w inside
  · subst k
    have same : P911L599S1O0.box = b := Option.some.inj (sourceP911L599S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L599S1O0 p w inside
  · subst k
    have same : P911L599S2O0.box = b := Option.some.inj (sourceP911L599S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L599S2O0 p w inside
  · subst k
    have same : P911L1464S0O0.box = b := Option.some.inj (sourceP911L1464S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1464S0O0 p w inside
  · subst k
    have same : P911L1464S1O0.box = b := Option.some.inj (sourceP911L1464S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1464S1O0 p w inside
  · subst k
    have same : P911L1464S2O0.box = b := Option.some.inj (sourceP911L1464S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1464S2O0 p w inside
  · subst k
    have same : P911L1704S0O0.box = b := Option.some.inj (sourceP911L1704S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1704S0O0 p w inside
  · subst k
    have same : P911L1704S1O0.box = b := Option.some.inj (sourceP911L1704S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1704S1O0 p w inside
  · subst k
    have same : P911L1704S3O0.box = b := Option.some.inj (sourceP911L1704S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1704S3O0 p w inside
  · subst k
    have same : P911L1704S4O0.box = b := Option.some.inj (sourceP911L1704S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0911Block0000.rowP911L1704S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0911Block0000
