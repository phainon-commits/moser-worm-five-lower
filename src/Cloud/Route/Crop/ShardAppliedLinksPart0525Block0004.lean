import Cloud.Route.Crop.AppliedLinksPart0525Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,1615,1,0),P525L1615S1O0.box),((525,1615,2,0),P525L1615S2O0.box),((525,1624,0,0),P525L1624S0O0.box),((525,1624,1,0),P525L1624S1O0.box),((525,1624,2,0),P525L1624S2O0.box),((525,1624,3,0),P525L1624S3O0.box),((525,1624,4,0),P525L1624S4O0.box),((525,1636,0,0),P525L1636S0O0.box),((525,1636,1,0),P525L1636S1O0.box),((525,1666,0,0),P525L1666S0O0.box),((525,1666,1,0),P525L1666S1O0.box),((525,1666,2,0),P525L1666S2O0.box),((525,1666,3,0),P525L1666S3O0.box),((525,1666,4,0),P525L1666S4O0.box),((525,1666,5,0),P525L1666S5O0.box),((525,1666,6,0),P525L1666S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L1615S1O0 : source (525,1615,1,0) = some P525L1615S1O0.box := by decide +kernel
theorem sourceP525L1615S2O0 : source (525,1615,2,0) = some P525L1615S2O0.box := by decide +kernel
theorem sourceP525L1624S0O0 : source (525,1624,0,0) = some P525L1624S0O0.box := by decide +kernel
theorem sourceP525L1624S1O0 : source (525,1624,1,0) = some P525L1624S1O0.box := by decide +kernel
theorem sourceP525L1624S2O0 : source (525,1624,2,0) = some P525L1624S2O0.box := by decide +kernel
theorem sourceP525L1624S3O0 : source (525,1624,3,0) = some P525L1624S3O0.box := by decide +kernel
theorem sourceP525L1624S4O0 : source (525,1624,4,0) = some P525L1624S4O0.box := by decide +kernel
theorem sourceP525L1636S0O0 : source (525,1636,0,0) = some P525L1636S0O0.box := by decide +kernel
theorem sourceP525L1636S1O0 : source (525,1636,1,0) = some P525L1636S1O0.box := by decide +kernel
theorem sourceP525L1666S0O0 : source (525,1666,0,0) = some P525L1666S0O0.box := by decide +kernel
theorem sourceP525L1666S1O0 : source (525,1666,1,0) = some P525L1666S1O0.box := by decide +kernel
theorem sourceP525L1666S2O0 : source (525,1666,2,0) = some P525L1666S2O0.box := by decide +kernel
theorem sourceP525L1666S3O0 : source (525,1666,3,0) = some P525L1666S3O0.box := by decide +kernel
theorem sourceP525L1666S4O0 : source (525,1666,4,0) = some P525L1666S4O0.box := by decide +kernel
theorem sourceP525L1666S5O0 : source (525,1666,5,0) = some P525L1666S5O0.box := by decide +kernel
theorem sourceP525L1666S6O0 : source (525,1666,6,0) = some P525L1666S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,1615,1,0) ∨ k = (525,1615,2,0) ∨ k = (525,1624,0,0) ∨ k = (525,1624,1,0) ∨ k = (525,1624,2,0) ∨ k = (525,1624,3,0) ∨ k = (525,1624,4,0) ∨ k = (525,1636,0,0) ∨ k = (525,1636,1,0) ∨ k = (525,1666,0,0) ∨ k = (525,1666,1,0) ∨ k = (525,1666,2,0) ∨ k = (525,1666,3,0) ∨ k = (525,1666,4,0) ∨ k = (525,1666,5,0) ∨ k = (525,1666,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L1615S1O0.box = b := Option.some.inj (sourceP525L1615S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1615S1O0 p w inside
  · subst k
    have same : P525L1615S2O0.box = b := Option.some.inj (sourceP525L1615S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1615S2O0 p w inside
  · subst k
    have same : P525L1624S0O0.box = b := Option.some.inj (sourceP525L1624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1624S0O0 p w inside
  · subst k
    have same : P525L1624S1O0.box = b := Option.some.inj (sourceP525L1624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1624S1O0 p w inside
  · subst k
    have same : P525L1624S2O0.box = b := Option.some.inj (sourceP525L1624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1624S2O0 p w inside
  · subst k
    have same : P525L1624S3O0.box = b := Option.some.inj (sourceP525L1624S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1624S3O0 p w inside
  · subst k
    have same : P525L1624S4O0.box = b := Option.some.inj (sourceP525L1624S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1624S4O0 p w inside
  · subst k
    have same : P525L1636S0O0.box = b := Option.some.inj (sourceP525L1636S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1636S0O0 p w inside
  · subst k
    have same : P525L1636S1O0.box = b := Option.some.inj (sourceP525L1636S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1636S1O0 p w inside
  · subst k
    have same : P525L1666S0O0.box = b := Option.some.inj (sourceP525L1666S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S0O0 p w inside
  · subst k
    have same : P525L1666S1O0.box = b := Option.some.inj (sourceP525L1666S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S1O0 p w inside
  · subst k
    have same : P525L1666S2O0.box = b := Option.some.inj (sourceP525L1666S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S2O0 p w inside
  · subst k
    have same : P525L1666S3O0.box = b := Option.some.inj (sourceP525L1666S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S3O0 p w inside
  · subst k
    have same : P525L1666S4O0.box = b := Option.some.inj (sourceP525L1666S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S4O0 p w inside
  · subst k
    have same : P525L1666S5O0.box = b := Option.some.inj (sourceP525L1666S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S5O0 p w inside
  · subst k
    have same : P525L1666S6O0.box = b := Option.some.inj (sourceP525L1666S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0004.rowP525L1666S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0004
