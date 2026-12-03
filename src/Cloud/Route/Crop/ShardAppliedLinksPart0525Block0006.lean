import Cloud.Route.Crop.AppliedLinksPart0525Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,1797,2,0),P525L1797S2O0.box),((525,1797,3,0),P525L1797S3O0.box),((525,1797,4,0),P525L1797S4O0.box),((525,1883,0,0),P525L1883S0O0.box),((525,1883,1,0),P525L1883S1O0.box),((525,1883,2,0),P525L1883S2O0.box),((525,1883,3,0),P525L1883S3O0.box),((525,1883,4,0),P525L1883S4O0.box),((525,1883,5,0),P525L1883S5O0.box),((525,1884,0,0),P525L1884S0O0.box),((525,1884,1,0),P525L1884S1O0.box),((525,1884,2,0),P525L1884S2O0.box),((525,1884,3,0),P525L1884S3O0.box),((525,1884,4,0),P525L1884S4O0.box),((525,1884,5,0),P525L1884S5O0.box),((525,1884,6,0),P525L1884S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L1797S2O0 : source (525,1797,2,0) = some P525L1797S2O0.box := by decide +kernel
theorem sourceP525L1797S3O0 : source (525,1797,3,0) = some P525L1797S3O0.box := by decide +kernel
theorem sourceP525L1797S4O0 : source (525,1797,4,0) = some P525L1797S4O0.box := by decide +kernel
theorem sourceP525L1883S0O0 : source (525,1883,0,0) = some P525L1883S0O0.box := by decide +kernel
theorem sourceP525L1883S1O0 : source (525,1883,1,0) = some P525L1883S1O0.box := by decide +kernel
theorem sourceP525L1883S2O0 : source (525,1883,2,0) = some P525L1883S2O0.box := by decide +kernel
theorem sourceP525L1883S3O0 : source (525,1883,3,0) = some P525L1883S3O0.box := by decide +kernel
theorem sourceP525L1883S4O0 : source (525,1883,4,0) = some P525L1883S4O0.box := by decide +kernel
theorem sourceP525L1883S5O0 : source (525,1883,5,0) = some P525L1883S5O0.box := by decide +kernel
theorem sourceP525L1884S0O0 : source (525,1884,0,0) = some P525L1884S0O0.box := by decide +kernel
theorem sourceP525L1884S1O0 : source (525,1884,1,0) = some P525L1884S1O0.box := by decide +kernel
theorem sourceP525L1884S2O0 : source (525,1884,2,0) = some P525L1884S2O0.box := by decide +kernel
theorem sourceP525L1884S3O0 : source (525,1884,3,0) = some P525L1884S3O0.box := by decide +kernel
theorem sourceP525L1884S4O0 : source (525,1884,4,0) = some P525L1884S4O0.box := by decide +kernel
theorem sourceP525L1884S5O0 : source (525,1884,5,0) = some P525L1884S5O0.box := by decide +kernel
theorem sourceP525L1884S6O0 : source (525,1884,6,0) = some P525L1884S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,1797,2,0) ∨ k = (525,1797,3,0) ∨ k = (525,1797,4,0) ∨ k = (525,1883,0,0) ∨ k = (525,1883,1,0) ∨ k = (525,1883,2,0) ∨ k = (525,1883,3,0) ∨ k = (525,1883,4,0) ∨ k = (525,1883,5,0) ∨ k = (525,1884,0,0) ∨ k = (525,1884,1,0) ∨ k = (525,1884,2,0) ∨ k = (525,1884,3,0) ∨ k = (525,1884,4,0) ∨ k = (525,1884,5,0) ∨ k = (525,1884,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L1797S2O0.box = b := Option.some.inj (sourceP525L1797S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1797S2O0 p w inside
  · subst k
    have same : P525L1797S3O0.box = b := Option.some.inj (sourceP525L1797S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1797S3O0 p w inside
  · subst k
    have same : P525L1797S4O0.box = b := Option.some.inj (sourceP525L1797S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1797S4O0 p w inside
  · subst k
    have same : P525L1883S0O0.box = b := Option.some.inj (sourceP525L1883S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S0O0 p w inside
  · subst k
    have same : P525L1883S1O0.box = b := Option.some.inj (sourceP525L1883S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S1O0 p w inside
  · subst k
    have same : P525L1883S2O0.box = b := Option.some.inj (sourceP525L1883S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S2O0 p w inside
  · subst k
    have same : P525L1883S3O0.box = b := Option.some.inj (sourceP525L1883S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S3O0 p w inside
  · subst k
    have same : P525L1883S4O0.box = b := Option.some.inj (sourceP525L1883S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S4O0 p w inside
  · subst k
    have same : P525L1883S5O0.box = b := Option.some.inj (sourceP525L1883S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1883S5O0 p w inside
  · subst k
    have same : P525L1884S0O0.box = b := Option.some.inj (sourceP525L1884S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S0O0 p w inside
  · subst k
    have same : P525L1884S1O0.box = b := Option.some.inj (sourceP525L1884S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S1O0 p w inside
  · subst k
    have same : P525L1884S2O0.box = b := Option.some.inj (sourceP525L1884S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S2O0 p w inside
  · subst k
    have same : P525L1884S3O0.box = b := Option.some.inj (sourceP525L1884S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S3O0 p w inside
  · subst k
    have same : P525L1884S4O0.box = b := Option.some.inj (sourceP525L1884S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S4O0 p w inside
  · subst k
    have same : P525L1884S5O0.box = b := Option.some.inj (sourceP525L1884S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S5O0 p w inside
  · subst k
    have same : P525L1884S6O0.box = b := Option.some.inj (sourceP525L1884S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0006.rowP525L1884S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0006
