import Cloud.Route.Crop.AppliedLinksPart0525Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,457,1,0),P525L457S1O0.box),((525,522,0,0),P525L522S0O0.box),((525,522,1,0),P525L522S1O0.box),((525,534,0,0),P525L534S0O0.box),((525,693,0,0),P525L693S0O0.box),((525,693,4,0),P525L693S4O0.box),((525,1163,2,0),P525L1163S2O0.box),((525,1163,3,0),P525L1163S3O0.box),((525,1229,1,0),P525L1229S1O0.box),((525,1229,2,0),P525L1229S2O0.box),((525,1229,3,0),P525L1229S3O0.box),((525,1229,4,0),P525L1229S4O0.box),((525,1229,5,0),P525L1229S5O0.box),((525,1229,12,0),P525L1229S12O0.box),((525,1229,13,0),P525L1229S13O0.box),((525,1229,14,0),P525L1229S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L457S1O0 : source (525,457,1,0) = some P525L457S1O0.box := by decide +kernel
theorem sourceP525L522S0O0 : source (525,522,0,0) = some P525L522S0O0.box := by decide +kernel
theorem sourceP525L522S1O0 : source (525,522,1,0) = some P525L522S1O0.box := by decide +kernel
theorem sourceP525L534S0O0 : source (525,534,0,0) = some P525L534S0O0.box := by decide +kernel
theorem sourceP525L693S0O0 : source (525,693,0,0) = some P525L693S0O0.box := by decide +kernel
theorem sourceP525L693S4O0 : source (525,693,4,0) = some P525L693S4O0.box := by decide +kernel
theorem sourceP525L1163S2O0 : source (525,1163,2,0) = some P525L1163S2O0.box := by decide +kernel
theorem sourceP525L1163S3O0 : source (525,1163,3,0) = some P525L1163S3O0.box := by decide +kernel
theorem sourceP525L1229S1O0 : source (525,1229,1,0) = some P525L1229S1O0.box := by decide +kernel
theorem sourceP525L1229S2O0 : source (525,1229,2,0) = some P525L1229S2O0.box := by decide +kernel
theorem sourceP525L1229S3O0 : source (525,1229,3,0) = some P525L1229S3O0.box := by decide +kernel
theorem sourceP525L1229S4O0 : source (525,1229,4,0) = some P525L1229S4O0.box := by decide +kernel
theorem sourceP525L1229S5O0 : source (525,1229,5,0) = some P525L1229S5O0.box := by decide +kernel
theorem sourceP525L1229S12O0 : source (525,1229,12,0) = some P525L1229S12O0.box := by decide +kernel
theorem sourceP525L1229S13O0 : source (525,1229,13,0) = some P525L1229S13O0.box := by decide +kernel
theorem sourceP525L1229S14O0 : source (525,1229,14,0) = some P525L1229S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,457,1,0) ∨ k = (525,522,0,0) ∨ k = (525,522,1,0) ∨ k = (525,534,0,0) ∨ k = (525,693,0,0) ∨ k = (525,693,4,0) ∨ k = (525,1163,2,0) ∨ k = (525,1163,3,0) ∨ k = (525,1229,1,0) ∨ k = (525,1229,2,0) ∨ k = (525,1229,3,0) ∨ k = (525,1229,4,0) ∨ k = (525,1229,5,0) ∨ k = (525,1229,12,0) ∨ k = (525,1229,13,0) ∨ k = (525,1229,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L457S1O0.box = b := Option.some.inj (sourceP525L457S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L457S1O0 p w inside
  · subst k
    have same : P525L522S0O0.box = b := Option.some.inj (sourceP525L522S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L522S0O0 p w inside
  · subst k
    have same : P525L522S1O0.box = b := Option.some.inj (sourceP525L522S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L522S1O0 p w inside
  · subst k
    have same : P525L534S0O0.box = b := Option.some.inj (sourceP525L534S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L534S0O0 p w inside
  · subst k
    have same : P525L693S0O0.box = b := Option.some.inj (sourceP525L693S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L693S0O0 p w inside
  · subst k
    have same : P525L693S4O0.box = b := Option.some.inj (sourceP525L693S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L693S4O0 p w inside
  · subst k
    have same : P525L1163S2O0.box = b := Option.some.inj (sourceP525L1163S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1163S2O0 p w inside
  · subst k
    have same : P525L1163S3O0.box = b := Option.some.inj (sourceP525L1163S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1163S3O0 p w inside
  · subst k
    have same : P525L1229S1O0.box = b := Option.some.inj (sourceP525L1229S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S1O0 p w inside
  · subst k
    have same : P525L1229S2O0.box = b := Option.some.inj (sourceP525L1229S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S2O0 p w inside
  · subst k
    have same : P525L1229S3O0.box = b := Option.some.inj (sourceP525L1229S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S3O0 p w inside
  · subst k
    have same : P525L1229S4O0.box = b := Option.some.inj (sourceP525L1229S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S4O0 p w inside
  · subst k
    have same : P525L1229S5O0.box = b := Option.some.inj (sourceP525L1229S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S5O0 p w inside
  · subst k
    have same : P525L1229S12O0.box = b := Option.some.inj (sourceP525L1229S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S12O0 p w inside
  · subst k
    have same : P525L1229S13O0.box = b := Option.some.inj (sourceP525L1229S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S13O0 p w inside
  · subst k
    have same : P525L1229S14O0.box = b := Option.some.inj (sourceP525L1229S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0001.rowP525L1229S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0001
