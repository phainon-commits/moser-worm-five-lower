import Cloud.Route.Crop.AppliedLinksPart0525Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,1666,9,0),P525L1666S9O0.box),((525,1666,12,0),P525L1666S12O0.box),((525,1666,13,0),P525L1666S13O0.box),((525,1666,14,0),P525L1666S14O0.box),((525,1666,15,0),P525L1666S15O0.box),((525,1785,0,0),P525L1785S0O0.box),((525,1785,1,0),P525L1785S1O0.box),((525,1785,2,0),P525L1785S2O0.box),((525,1785,3,0),P525L1785S3O0.box),((525,1785,4,0),P525L1785S4O0.box),((525,1785,5,0),P525L1785S5O0.box),((525,1785,6,0),P525L1785S6O0.box),((525,1785,7,0),P525L1785S7O0.box),((525,1785,8,0),P525L1785S8O0.box),((525,1797,0,0),P525L1797S0O0.box),((525,1797,1,0),P525L1797S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L1666S9O0 : source (525,1666,9,0) = some P525L1666S9O0.box := by decide +kernel
theorem sourceP525L1666S12O0 : source (525,1666,12,0) = some P525L1666S12O0.box := by decide +kernel
theorem sourceP525L1666S13O0 : source (525,1666,13,0) = some P525L1666S13O0.box := by decide +kernel
theorem sourceP525L1666S14O0 : source (525,1666,14,0) = some P525L1666S14O0.box := by decide +kernel
theorem sourceP525L1666S15O0 : source (525,1666,15,0) = some P525L1666S15O0.box := by decide +kernel
theorem sourceP525L1785S0O0 : source (525,1785,0,0) = some P525L1785S0O0.box := by decide +kernel
theorem sourceP525L1785S1O0 : source (525,1785,1,0) = some P525L1785S1O0.box := by decide +kernel
theorem sourceP525L1785S2O0 : source (525,1785,2,0) = some P525L1785S2O0.box := by decide +kernel
theorem sourceP525L1785S3O0 : source (525,1785,3,0) = some P525L1785S3O0.box := by decide +kernel
theorem sourceP525L1785S4O0 : source (525,1785,4,0) = some P525L1785S4O0.box := by decide +kernel
theorem sourceP525L1785S5O0 : source (525,1785,5,0) = some P525L1785S5O0.box := by decide +kernel
theorem sourceP525L1785S6O0 : source (525,1785,6,0) = some P525L1785S6O0.box := by decide +kernel
theorem sourceP525L1785S7O0 : source (525,1785,7,0) = some P525L1785S7O0.box := by decide +kernel
theorem sourceP525L1785S8O0 : source (525,1785,8,0) = some P525L1785S8O0.box := by decide +kernel
theorem sourceP525L1797S0O0 : source (525,1797,0,0) = some P525L1797S0O0.box := by decide +kernel
theorem sourceP525L1797S1O0 : source (525,1797,1,0) = some P525L1797S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,1666,9,0) ∨ k = (525,1666,12,0) ∨ k = (525,1666,13,0) ∨ k = (525,1666,14,0) ∨ k = (525,1666,15,0) ∨ k = (525,1785,0,0) ∨ k = (525,1785,1,0) ∨ k = (525,1785,2,0) ∨ k = (525,1785,3,0) ∨ k = (525,1785,4,0) ∨ k = (525,1785,5,0) ∨ k = (525,1785,6,0) ∨ k = (525,1785,7,0) ∨ k = (525,1785,8,0) ∨ k = (525,1797,0,0) ∨ k = (525,1797,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L1666S9O0.box = b := Option.some.inj (sourceP525L1666S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1666S9O0 p w inside
  · subst k
    have same : P525L1666S12O0.box = b := Option.some.inj (sourceP525L1666S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1666S12O0 p w inside
  · subst k
    have same : P525L1666S13O0.box = b := Option.some.inj (sourceP525L1666S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1666S13O0 p w inside
  · subst k
    have same : P525L1666S14O0.box = b := Option.some.inj (sourceP525L1666S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1666S14O0 p w inside
  · subst k
    have same : P525L1666S15O0.box = b := Option.some.inj (sourceP525L1666S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1666S15O0 p w inside
  · subst k
    have same : P525L1785S0O0.box = b := Option.some.inj (sourceP525L1785S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S0O0 p w inside
  · subst k
    have same : P525L1785S1O0.box = b := Option.some.inj (sourceP525L1785S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S1O0 p w inside
  · subst k
    have same : P525L1785S2O0.box = b := Option.some.inj (sourceP525L1785S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S2O0 p w inside
  · subst k
    have same : P525L1785S3O0.box = b := Option.some.inj (sourceP525L1785S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S3O0 p w inside
  · subst k
    have same : P525L1785S4O0.box = b := Option.some.inj (sourceP525L1785S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S4O0 p w inside
  · subst k
    have same : P525L1785S5O0.box = b := Option.some.inj (sourceP525L1785S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S5O0 p w inside
  · subst k
    have same : P525L1785S6O0.box = b := Option.some.inj (sourceP525L1785S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S6O0 p w inside
  · subst k
    have same : P525L1785S7O0.box = b := Option.some.inj (sourceP525L1785S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S7O0 p w inside
  · subst k
    have same : P525L1785S8O0.box = b := Option.some.inj (sourceP525L1785S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1785S8O0 p w inside
  · subst k
    have same : P525L1797S0O0.box = b := Option.some.inj (sourceP525L1797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1797S0O0 p w inside
  · subst k
    have same : P525L1797S1O0.box = b := Option.some.inj (sourceP525L1797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0005.rowP525L1797S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0005
