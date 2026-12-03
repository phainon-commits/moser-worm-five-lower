import Cloud.Route.Crop.AppliedLinksPart0525Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,118,1,0),P525L118S1O0.box),((525,118,2,0),P525L118S2O0.box),((525,118,3,0),P525L118S3O0.box),((525,118,4,0),P525L118S4O0.box),((525,410,0,0),P525L410S0O0.box),((525,410,1,0),P525L410S1O0.box),((525,410,2,0),P525L410S2O0.box),((525,410,3,0),P525L410S3O0.box),((525,410,4,0),P525L410S4O0.box),((525,410,5,0),P525L410S5O0.box),((525,410,6,0),P525L410S6O0.box),((525,410,7,0),P525L410S7O0.box),((525,410,9,0),P525L410S9O0.box),((525,410,12,0),P525L410S12O0.box),((525,410,13,0),P525L410S13O0.box),((525,457,0,0),P525L457S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L118S1O0 : source (525,118,1,0) = some P525L118S1O0.box := by decide +kernel
theorem sourceP525L118S2O0 : source (525,118,2,0) = some P525L118S2O0.box := by decide +kernel
theorem sourceP525L118S3O0 : source (525,118,3,0) = some P525L118S3O0.box := by decide +kernel
theorem sourceP525L118S4O0 : source (525,118,4,0) = some P525L118S4O0.box := by decide +kernel
theorem sourceP525L410S0O0 : source (525,410,0,0) = some P525L410S0O0.box := by decide +kernel
theorem sourceP525L410S1O0 : source (525,410,1,0) = some P525L410S1O0.box := by decide +kernel
theorem sourceP525L410S2O0 : source (525,410,2,0) = some P525L410S2O0.box := by decide +kernel
theorem sourceP525L410S3O0 : source (525,410,3,0) = some P525L410S3O0.box := by decide +kernel
theorem sourceP525L410S4O0 : source (525,410,4,0) = some P525L410S4O0.box := by decide +kernel
theorem sourceP525L410S5O0 : source (525,410,5,0) = some P525L410S5O0.box := by decide +kernel
theorem sourceP525L410S6O0 : source (525,410,6,0) = some P525L410S6O0.box := by decide +kernel
theorem sourceP525L410S7O0 : source (525,410,7,0) = some P525L410S7O0.box := by decide +kernel
theorem sourceP525L410S9O0 : source (525,410,9,0) = some P525L410S9O0.box := by decide +kernel
theorem sourceP525L410S12O0 : source (525,410,12,0) = some P525L410S12O0.box := by decide +kernel
theorem sourceP525L410S13O0 : source (525,410,13,0) = some P525L410S13O0.box := by decide +kernel
theorem sourceP525L457S0O0 : source (525,457,0,0) = some P525L457S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,118,1,0) ∨ k = (525,118,2,0) ∨ k = (525,118,3,0) ∨ k = (525,118,4,0) ∨ k = (525,410,0,0) ∨ k = (525,410,1,0) ∨ k = (525,410,2,0) ∨ k = (525,410,3,0) ∨ k = (525,410,4,0) ∨ k = (525,410,5,0) ∨ k = (525,410,6,0) ∨ k = (525,410,7,0) ∨ k = (525,410,9,0) ∨ k = (525,410,12,0) ∨ k = (525,410,13,0) ∨ k = (525,457,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L118S1O0.box = b := Option.some.inj (sourceP525L118S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L118S1O0 p w inside
  · subst k
    have same : P525L118S2O0.box = b := Option.some.inj (sourceP525L118S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L118S2O0 p w inside
  · subst k
    have same : P525L118S3O0.box = b := Option.some.inj (sourceP525L118S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L118S3O0 p w inside
  · subst k
    have same : P525L118S4O0.box = b := Option.some.inj (sourceP525L118S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L118S4O0 p w inside
  · subst k
    have same : P525L410S0O0.box = b := Option.some.inj (sourceP525L410S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S0O0 p w inside
  · subst k
    have same : P525L410S1O0.box = b := Option.some.inj (sourceP525L410S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S1O0 p w inside
  · subst k
    have same : P525L410S2O0.box = b := Option.some.inj (sourceP525L410S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S2O0 p w inside
  · subst k
    have same : P525L410S3O0.box = b := Option.some.inj (sourceP525L410S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S3O0 p w inside
  · subst k
    have same : P525L410S4O0.box = b := Option.some.inj (sourceP525L410S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S4O0 p w inside
  · subst k
    have same : P525L410S5O0.box = b := Option.some.inj (sourceP525L410S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S5O0 p w inside
  · subst k
    have same : P525L410S6O0.box = b := Option.some.inj (sourceP525L410S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S6O0 p w inside
  · subst k
    have same : P525L410S7O0.box = b := Option.some.inj (sourceP525L410S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S7O0 p w inside
  · subst k
    have same : P525L410S9O0.box = b := Option.some.inj (sourceP525L410S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S9O0 p w inside
  · subst k
    have same : P525L410S12O0.box = b := Option.some.inj (sourceP525L410S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S12O0 p w inside
  · subst k
    have same : P525L410S13O0.box = b := Option.some.inj (sourceP525L410S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L410S13O0 p w inside
  · subst k
    have same : P525L457S0O0.box = b := Option.some.inj (sourceP525L457S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0000.rowP525L457S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0000
