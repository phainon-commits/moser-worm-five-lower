import Cloud.Route.Crop.AppliedLinksPart0832Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,908,9,0),P832L908S9O0.box),((832,908,10,0),P832L908S10O0.box),((832,908,11,0),P832L908S11O0.box),((832,908,12,0),P832L908S12O0.box),((832,908,13,0),P832L908S13O0.box),((832,1554,0,0),P832L1554S0O0.box),((832,1554,1,0),P832L1554S1O0.box),((832,1571,0,0),P832L1571S0O0.box),((832,1571,1,0),P832L1571S1O0.box),((832,1599,0,0),P832L1599S0O0.box),((832,1599,1,0),P832L1599S1O0.box),((832,2461,0,0),P832L2461S0O0.box),((832,2461,3,0),P832L2461S3O0.box),((832,2493,0,0),P832L2493S0O0.box),((832,2493,1,0),P832L2493S1O0.box),((832,2493,4,0),P832L2493S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L908S9O0 : source (832,908,9,0) = some P832L908S9O0.box := by decide +kernel
theorem sourceP832L908S10O0 : source (832,908,10,0) = some P832L908S10O0.box := by decide +kernel
theorem sourceP832L908S11O0 : source (832,908,11,0) = some P832L908S11O0.box := by decide +kernel
theorem sourceP832L908S12O0 : source (832,908,12,0) = some P832L908S12O0.box := by decide +kernel
theorem sourceP832L908S13O0 : source (832,908,13,0) = some P832L908S13O0.box := by decide +kernel
theorem sourceP832L1554S0O0 : source (832,1554,0,0) = some P832L1554S0O0.box := by decide +kernel
theorem sourceP832L1554S1O0 : source (832,1554,1,0) = some P832L1554S1O0.box := by decide +kernel
theorem sourceP832L1571S0O0 : source (832,1571,0,0) = some P832L1571S0O0.box := by decide +kernel
theorem sourceP832L1571S1O0 : source (832,1571,1,0) = some P832L1571S1O0.box := by decide +kernel
theorem sourceP832L1599S0O0 : source (832,1599,0,0) = some P832L1599S0O0.box := by decide +kernel
theorem sourceP832L1599S1O0 : source (832,1599,1,0) = some P832L1599S1O0.box := by decide +kernel
theorem sourceP832L2461S0O0 : source (832,2461,0,0) = some P832L2461S0O0.box := by decide +kernel
theorem sourceP832L2461S3O0 : source (832,2461,3,0) = some P832L2461S3O0.box := by decide +kernel
theorem sourceP832L2493S0O0 : source (832,2493,0,0) = some P832L2493S0O0.box := by decide +kernel
theorem sourceP832L2493S1O0 : source (832,2493,1,0) = some P832L2493S1O0.box := by decide +kernel
theorem sourceP832L2493S4O0 : source (832,2493,4,0) = some P832L2493S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,908,9,0) ∨ k = (832,908,10,0) ∨ k = (832,908,11,0) ∨ k = (832,908,12,0) ∨ k = (832,908,13,0) ∨ k = (832,1554,0,0) ∨ k = (832,1554,1,0) ∨ k = (832,1571,0,0) ∨ k = (832,1571,1,0) ∨ k = (832,1599,0,0) ∨ k = (832,1599,1,0) ∨ k = (832,2461,0,0) ∨ k = (832,2461,3,0) ∨ k = (832,2493,0,0) ∨ k = (832,2493,1,0) ∨ k = (832,2493,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L908S9O0.box = b := Option.some.inj (sourceP832L908S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L908S9O0 p w inside
  · subst k
    have same : P832L908S10O0.box = b := Option.some.inj (sourceP832L908S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L908S10O0 p w inside
  · subst k
    have same : P832L908S11O0.box = b := Option.some.inj (sourceP832L908S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L908S11O0 p w inside
  · subst k
    have same : P832L908S12O0.box = b := Option.some.inj (sourceP832L908S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L908S12O0 p w inside
  · subst k
    have same : P832L908S13O0.box = b := Option.some.inj (sourceP832L908S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L908S13O0 p w inside
  · subst k
    have same : P832L1554S0O0.box = b := Option.some.inj (sourceP832L1554S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1554S0O0 p w inside
  · subst k
    have same : P832L1554S1O0.box = b := Option.some.inj (sourceP832L1554S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1554S1O0 p w inside
  · subst k
    have same : P832L1571S0O0.box = b := Option.some.inj (sourceP832L1571S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1571S0O0 p w inside
  · subst k
    have same : P832L1571S1O0.box = b := Option.some.inj (sourceP832L1571S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1571S1O0 p w inside
  · subst k
    have same : P832L1599S0O0.box = b := Option.some.inj (sourceP832L1599S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1599S0O0 p w inside
  · subst k
    have same : P832L1599S1O0.box = b := Option.some.inj (sourceP832L1599S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L1599S1O0 p w inside
  · subst k
    have same : P832L2461S0O0.box = b := Option.some.inj (sourceP832L2461S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L2461S0O0 p w inside
  · subst k
    have same : P832L2461S3O0.box = b := Option.some.inj (sourceP832L2461S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L2461S3O0 p w inside
  · subst k
    have same : P832L2493S0O0.box = b := Option.some.inj (sourceP832L2493S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L2493S0O0 p w inside
  · subst k
    have same : P832L2493S1O0.box = b := Option.some.inj (sourceP832L2493S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L2493S1O0 p w inside
  · subst k
    have same : P832L2493S4O0.box = b := Option.some.inj (sourceP832L2493S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0002.rowP832L2493S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0002
