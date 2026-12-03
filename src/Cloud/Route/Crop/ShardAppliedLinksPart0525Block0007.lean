import Cloud.Route.Crop.AppliedLinksPart0525Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((525,1884,7,0),P525L1884S7O0.box),((525,1884,8,0),P525L1884S8O0.box),((525,1908,0,0),P525L1908S0O0.box),((525,1908,1,0),P525L1908S1O0.box),((525,1908,2,0),P525L1908S2O0.box),((525,1908,3,0),P525L1908S3O0.box),((525,1908,7,0),P525L1908S7O0.box),((525,1908,11,0),P525L1908S11O0.box),((525,1908,14,0),P525L1908S14O0.box),((525,1908,16,0),P525L1908S16O0.box),((525,2102,0,0),P525L2102S0O0.box),((525,2102,1,0),P525L2102S1O0.box),((525,2102,2,0),P525L2102S2O0.box),((525,2103,0,0),P525L2103S0O0.box),((525,2103,1,0),P525L2103S1O0.box),((525,2103,2,0),P525L2103S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP525L1884S7O0 : source (525,1884,7,0) = some P525L1884S7O0.box := by decide +kernel
theorem sourceP525L1884S8O0 : source (525,1884,8,0) = some P525L1884S8O0.box := by decide +kernel
theorem sourceP525L1908S0O0 : source (525,1908,0,0) = some P525L1908S0O0.box := by decide +kernel
theorem sourceP525L1908S1O0 : source (525,1908,1,0) = some P525L1908S1O0.box := by decide +kernel
theorem sourceP525L1908S2O0 : source (525,1908,2,0) = some P525L1908S2O0.box := by decide +kernel
theorem sourceP525L1908S3O0 : source (525,1908,3,0) = some P525L1908S3O0.box := by decide +kernel
theorem sourceP525L1908S7O0 : source (525,1908,7,0) = some P525L1908S7O0.box := by decide +kernel
theorem sourceP525L1908S11O0 : source (525,1908,11,0) = some P525L1908S11O0.box := by decide +kernel
theorem sourceP525L1908S14O0 : source (525,1908,14,0) = some P525L1908S14O0.box := by decide +kernel
theorem sourceP525L1908S16O0 : source (525,1908,16,0) = some P525L1908S16O0.box := by decide +kernel
theorem sourceP525L2102S0O0 : source (525,2102,0,0) = some P525L2102S0O0.box := by decide +kernel
theorem sourceP525L2102S1O0 : source (525,2102,1,0) = some P525L2102S1O0.box := by decide +kernel
theorem sourceP525L2102S2O0 : source (525,2102,2,0) = some P525L2102S2O0.box := by decide +kernel
theorem sourceP525L2103S0O0 : source (525,2103,0,0) = some P525L2103S0O0.box := by decide +kernel
theorem sourceP525L2103S1O0 : source (525,2103,1,0) = some P525L2103S1O0.box := by decide +kernel
theorem sourceP525L2103S2O0 : source (525,2103,2,0) = some P525L2103S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (525,1884,7,0) ∨ k = (525,1884,8,0) ∨ k = (525,1908,0,0) ∨ k = (525,1908,1,0) ∨ k = (525,1908,2,0) ∨ k = (525,1908,3,0) ∨ k = (525,1908,7,0) ∨ k = (525,1908,11,0) ∨ k = (525,1908,14,0) ∨ k = (525,1908,16,0) ∨ k = (525,2102,0,0) ∨ k = (525,2102,1,0) ∨ k = (525,2102,2,0) ∨ k = (525,2103,0,0) ∨ k = (525,2103,1,0) ∨ k = (525,2103,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0525.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P525L1884S7O0.box = b := Option.some.inj (sourceP525L1884S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1884S7O0 p w inside
  · subst k
    have same : P525L1884S8O0.box = b := Option.some.inj (sourceP525L1884S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1884S8O0 p w inside
  · subst k
    have same : P525L1908S0O0.box = b := Option.some.inj (sourceP525L1908S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S0O0 p w inside
  · subst k
    have same : P525L1908S1O0.box = b := Option.some.inj (sourceP525L1908S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S1O0 p w inside
  · subst k
    have same : P525L1908S2O0.box = b := Option.some.inj (sourceP525L1908S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S2O0 p w inside
  · subst k
    have same : P525L1908S3O0.box = b := Option.some.inj (sourceP525L1908S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S3O0 p w inside
  · subst k
    have same : P525L1908S7O0.box = b := Option.some.inj (sourceP525L1908S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S7O0 p w inside
  · subst k
    have same : P525L1908S11O0.box = b := Option.some.inj (sourceP525L1908S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S11O0 p w inside
  · subst k
    have same : P525L1908S14O0.box = b := Option.some.inj (sourceP525L1908S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S14O0 p w inside
  · subst k
    have same : P525L1908S16O0.box = b := Option.some.inj (sourceP525L1908S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L1908S16O0 p w inside
  · subst k
    have same : P525L2102S0O0.box = b := Option.some.inj (sourceP525L2102S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2102S0O0 p w inside
  · subst k
    have same : P525L2102S1O0.box = b := Option.some.inj (sourceP525L2102S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2102S1O0 p w inside
  · subst k
    have same : P525L2102S2O0.box = b := Option.some.inj (sourceP525L2102S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2102S2O0 p w inside
  · subst k
    have same : P525L2103S0O0.box = b := Option.some.inj (sourceP525L2103S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2103S0O0 p w inside
  · subst k
    have same : P525L2103S1O0.box = b := Option.some.inj (sourceP525L2103S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2103S1O0 p w inside
  · subst k
    have same : P525L2103S2O0.box = b := Option.some.inj (sourceP525L2103S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0525Block0007.rowP525L2103S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0525Block0007
