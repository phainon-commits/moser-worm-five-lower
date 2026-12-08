import Cloud.Route.Crop.AppliedLinksPart0832Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((832,159,0,0),P832L159S0O0.box),((832,159,3,0),P832L159S3O0.box),((832,159,4,0),P832L159S4O0.box),((832,159,7,0),P832L159S7O0.box),((832,159,8,0),P832L159S8O0.box),((832,159,9,0),P832L159S9O0.box),((832,231,2,0),P832L231S2O0.box),((832,231,3,0),P832L231S3O0.box),((832,231,4,0),P832L231S4O0.box),((832,312,0,0),P832L312S0O0.box),((832,312,1,0),P832L312S1O0.box),((832,828,0,0),P832L828S0O0.box),((832,828,1,0),P832L828S1O0.box),((832,828,3,0),P832L828S3O0.box),((832,828,4,0),P832L828S4O0.box),((832,869,1,0),P832L869S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP832L159S0O0 : source (832,159,0,0) = some P832L159S0O0.box := by decide +kernel
theorem sourceP832L159S3O0 : source (832,159,3,0) = some P832L159S3O0.box := by decide +kernel
theorem sourceP832L159S4O0 : source (832,159,4,0) = some P832L159S4O0.box := by decide +kernel
theorem sourceP832L159S7O0 : source (832,159,7,0) = some P832L159S7O0.box := by decide +kernel
theorem sourceP832L159S8O0 : source (832,159,8,0) = some P832L159S8O0.box := by decide +kernel
theorem sourceP832L159S9O0 : source (832,159,9,0) = some P832L159S9O0.box := by decide +kernel
theorem sourceP832L231S2O0 : source (832,231,2,0) = some P832L231S2O0.box := by decide +kernel
theorem sourceP832L231S3O0 : source (832,231,3,0) = some P832L231S3O0.box := by decide +kernel
theorem sourceP832L231S4O0 : source (832,231,4,0) = some P832L231S4O0.box := by decide +kernel
theorem sourceP832L312S0O0 : source (832,312,0,0) = some P832L312S0O0.box := by decide +kernel
theorem sourceP832L312S1O0 : source (832,312,1,0) = some P832L312S1O0.box := by decide +kernel
theorem sourceP832L828S0O0 : source (832,828,0,0) = some P832L828S0O0.box := by decide +kernel
theorem sourceP832L828S1O0 : source (832,828,1,0) = some P832L828S1O0.box := by decide +kernel
theorem sourceP832L828S3O0 : source (832,828,3,0) = some P832L828S3O0.box := by decide +kernel
theorem sourceP832L828S4O0 : source (832,828,4,0) = some P832L828S4O0.box := by decide +kernel
theorem sourceP832L869S1O0 : source (832,869,1,0) = some P832L869S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (832,159,0,0) ∨ k = (832,159,3,0) ∨ k = (832,159,4,0) ∨ k = (832,159,7,0) ∨ k = (832,159,8,0) ∨ k = (832,159,9,0) ∨ k = (832,231,2,0) ∨ k = (832,231,3,0) ∨ k = (832,231,4,0) ∨ k = (832,312,0,0) ∨ k = (832,312,1,0) ∨ k = (832,828,0,0) ∨ k = (832,828,1,0) ∨ k = (832,828,3,0) ∨ k = (832,828,4,0) ∨ k = (832,869,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0832.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P832L159S0O0.box = b := Option.some.inj (sourceP832L159S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S0O0 p w inside
  · subst k
    have same : P832L159S3O0.box = b := Option.some.inj (sourceP832L159S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S3O0 p w inside
  · subst k
    have same : P832L159S4O0.box = b := Option.some.inj (sourceP832L159S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S4O0 p w inside
  · subst k
    have same : P832L159S7O0.box = b := Option.some.inj (sourceP832L159S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S7O0 p w inside
  · subst k
    have same : P832L159S8O0.box = b := Option.some.inj (sourceP832L159S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S8O0 p w inside
  · subst k
    have same : P832L159S9O0.box = b := Option.some.inj (sourceP832L159S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L159S9O0 p w inside
  · subst k
    have same : P832L231S2O0.box = b := Option.some.inj (sourceP832L231S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L231S2O0 p w inside
  · subst k
    have same : P832L231S3O0.box = b := Option.some.inj (sourceP832L231S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L231S3O0 p w inside
  · subst k
    have same : P832L231S4O0.box = b := Option.some.inj (sourceP832L231S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L231S4O0 p w inside
  · subst k
    have same : P832L312S0O0.box = b := Option.some.inj (sourceP832L312S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L312S0O0 p w inside
  · subst k
    have same : P832L312S1O0.box = b := Option.some.inj (sourceP832L312S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L312S1O0 p w inside
  · subst k
    have same : P832L828S0O0.box = b := Option.some.inj (sourceP832L828S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L828S0O0 p w inside
  · subst k
    have same : P832L828S1O0.box = b := Option.some.inj (sourceP832L828S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L828S1O0 p w inside
  · subst k
    have same : P832L828S3O0.box = b := Option.some.inj (sourceP832L828S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L828S3O0 p w inside
  · subst k
    have same : P832L828S4O0.box = b := Option.some.inj (sourceP832L828S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L828S4O0 p w inside
  · subst k
    have same : P832L869S1O0.box = b := Option.some.inj (sourceP832L869S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0832Block0000.rowP832L869S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0832Block0000
