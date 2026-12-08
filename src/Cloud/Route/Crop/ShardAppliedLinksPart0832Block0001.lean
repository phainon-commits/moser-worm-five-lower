import Cloud.Route.Crop.AppliedLinksPart0832Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,869,9,0),P832L869S9O0.box),((832,869,11,0),P832L869S11O0.box),((832,869,12,0),P832L869S12O0.box),((832,869,14,0),P832L869S14O0.box),((832,869,16,0),P832L869S16O0.box),((832,869,17,0),P832L869S17O0.box),((832,869,18,0),P832L869S18O0.box),((832,875,0,0),P832L875S0O0.box),((832,875,1,0),P832L875S1O0.box),((832,908,2,0),P832L908S2O0.box),((832,908,3,0),P832L908S3O0.box),((832,908,4,0),P832L908S4O0.box),((832,908,5,0),P832L908S5O0.box),((832,908,6,0),P832L908S6O0.box),((832,908,7,0),P832L908S7O0.box),((832,908,8,0),P832L908S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L869S9O0 : source (832,869,9,0) = some P832L869S9O0.box := by decide +kernel
theorem sourceP832L869S11O0 : source (832,869,11,0) = some P832L869S11O0.box := by decide +kernel
theorem sourceP832L869S12O0 : source (832,869,12,0) = some P832L869S12O0.box := by decide +kernel
theorem sourceP832L869S14O0 : source (832,869,14,0) = some P832L869S14O0.box := by decide +kernel
theorem sourceP832L869S16O0 : source (832,869,16,0) = some P832L869S16O0.box := by decide +kernel
theorem sourceP832L869S17O0 : source (832,869,17,0) = some P832L869S17O0.box := by decide +kernel
theorem sourceP832L869S18O0 : source (832,869,18,0) = some P832L869S18O0.box := by decide +kernel
theorem sourceP832L875S0O0 : source (832,875,0,0) = some P832L875S0O0.box := by decide +kernel
theorem sourceP832L875S1O0 : source (832,875,1,0) = some P832L875S1O0.box := by decide +kernel
theorem sourceP832L908S2O0 : source (832,908,2,0) = some P832L908S2O0.box := by decide +kernel
theorem sourceP832L908S3O0 : source (832,908,3,0) = some P832L908S3O0.box := by decide +kernel
theorem sourceP832L908S4O0 : source (832,908,4,0) = some P832L908S4O0.box := by decide +kernel
theorem sourceP832L908S5O0 : source (832,908,5,0) = some P832L908S5O0.box := by decide +kernel
theorem sourceP832L908S6O0 : source (832,908,6,0) = some P832L908S6O0.box := by decide +kernel
theorem sourceP832L908S7O0 : source (832,908,7,0) = some P832L908S7O0.box := by decide +kernel
theorem sourceP832L908S8O0 : source (832,908,8,0) = some P832L908S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,869,9,0) ∨ k = (832,869,11,0) ∨ k = (832,869,12,0) ∨ k = (832,869,14,0) ∨ k = (832,869,16,0) ∨ k = (832,869,17,0) ∨ k = (832,869,18,0) ∨ k = (832,875,0,0) ∨ k = (832,875,1,0) ∨ k = (832,908,2,0) ∨ k = (832,908,3,0) ∨ k = (832,908,4,0) ∨ k = (832,908,5,0) ∨ k = (832,908,6,0) ∨ k = (832,908,7,0) ∨ k = (832,908,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L869S9O0.box = b := Option.some.inj (sourceP832L869S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S9O0 p w inside
  · subst k
    have same : P832L869S11O0.box = b := Option.some.inj (sourceP832L869S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S11O0 p w inside
  · subst k
    have same : P832L869S12O0.box = b := Option.some.inj (sourceP832L869S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S12O0 p w inside
  · subst k
    have same : P832L869S14O0.box = b := Option.some.inj (sourceP832L869S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S14O0 p w inside
  · subst k
    have same : P832L869S16O0.box = b := Option.some.inj (sourceP832L869S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S16O0 p w inside
  · subst k
    have same : P832L869S17O0.box = b := Option.some.inj (sourceP832L869S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S17O0 p w inside
  · subst k
    have same : P832L869S18O0.box = b := Option.some.inj (sourceP832L869S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L869S18O0 p w inside
  · subst k
    have same : P832L875S0O0.box = b := Option.some.inj (sourceP832L875S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L875S0O0 p w inside
  · subst k
    have same : P832L875S1O0.box = b := Option.some.inj (sourceP832L875S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L875S1O0 p w inside
  · subst k
    have same : P832L908S2O0.box = b := Option.some.inj (sourceP832L908S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S2O0 p w inside
  · subst k
    have same : P832L908S3O0.box = b := Option.some.inj (sourceP832L908S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S3O0 p w inside
  · subst k
    have same : P832L908S4O0.box = b := Option.some.inj (sourceP832L908S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S4O0 p w inside
  · subst k
    have same : P832L908S5O0.box = b := Option.some.inj (sourceP832L908S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S5O0 p w inside
  · subst k
    have same : P832L908S6O0.box = b := Option.some.inj (sourceP832L908S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S6O0 p w inside
  · subst k
    have same : P832L908S7O0.box = b := Option.some.inj (sourceP832L908S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S7O0 p w inside
  · subst k
    have same : P832L908S8O0.box = b := Option.some.inj (sourceP832L908S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0001.rowP832L908S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0001
