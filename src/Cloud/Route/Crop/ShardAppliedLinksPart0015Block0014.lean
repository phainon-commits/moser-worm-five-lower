import Cloud.Route.Crop.AppliedLinksPart0015Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,6198,0,0),P15L6198S0O0.box),((15,6198,1,0),P15L6198S1O0.box),((15,6198,3,0),P15L6198S3O0.box),((15,6281,0,0),P15L6281S0O0.box),((15,6281,2,0),P15L6281S2O0.box),((15,6636,0,0),P15L6636S0O0.box),((15,6636,1,0),P15L6636S1O0.box),((15,6636,2,0),P15L6636S2O0.box),((15,6636,3,0),P15L6636S3O0.box),((15,6636,4,0),P15L6636S4O0.box),((15,6636,6,0),P15L6636S6O0.box),((15,6636,8,0),P15L6636S8O0.box),((15,6636,9,0),P15L6636S9O0.box),((15,6636,10,0),P15L6636S10O0.box),((15,6636,11,0),P15L6636S11O0.box),((15,7404,0,0),P15L7404S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L6198S0O0 : source (15,6198,0,0) = some P15L6198S0O0.box := by decide +kernel
theorem sourceP15L6198S1O0 : source (15,6198,1,0) = some P15L6198S1O0.box := by decide +kernel
theorem sourceP15L6198S3O0 : source (15,6198,3,0) = some P15L6198S3O0.box := by decide +kernel
theorem sourceP15L6281S0O0 : source (15,6281,0,0) = some P15L6281S0O0.box := by decide +kernel
theorem sourceP15L6281S2O0 : source (15,6281,2,0) = some P15L6281S2O0.box := by decide +kernel
theorem sourceP15L6636S0O0 : source (15,6636,0,0) = some P15L6636S0O0.box := by decide +kernel
theorem sourceP15L6636S1O0 : source (15,6636,1,0) = some P15L6636S1O0.box := by decide +kernel
theorem sourceP15L6636S2O0 : source (15,6636,2,0) = some P15L6636S2O0.box := by decide +kernel
theorem sourceP15L6636S3O0 : source (15,6636,3,0) = some P15L6636S3O0.box := by decide +kernel
theorem sourceP15L6636S4O0 : source (15,6636,4,0) = some P15L6636S4O0.box := by decide +kernel
theorem sourceP15L6636S6O0 : source (15,6636,6,0) = some P15L6636S6O0.box := by decide +kernel
theorem sourceP15L6636S8O0 : source (15,6636,8,0) = some P15L6636S8O0.box := by decide +kernel
theorem sourceP15L6636S9O0 : source (15,6636,9,0) = some P15L6636S9O0.box := by decide +kernel
theorem sourceP15L6636S10O0 : source (15,6636,10,0) = some P15L6636S10O0.box := by decide +kernel
theorem sourceP15L6636S11O0 : source (15,6636,11,0) = some P15L6636S11O0.box := by decide +kernel
theorem sourceP15L7404S0O0 : source (15,7404,0,0) = some P15L7404S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,6198,0,0) ∨ k = (15,6198,1,0) ∨ k = (15,6198,3,0) ∨ k = (15,6281,0,0) ∨ k = (15,6281,2,0) ∨ k = (15,6636,0,0) ∨ k = (15,6636,1,0) ∨ k = (15,6636,2,0) ∨ k = (15,6636,3,0) ∨ k = (15,6636,4,0) ∨ k = (15,6636,6,0) ∨ k = (15,6636,8,0) ∨ k = (15,6636,9,0) ∨ k = (15,6636,10,0) ∨ k = (15,6636,11,0) ∨ k = (15,7404,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L6198S0O0.box = b := Option.some.inj (sourceP15L6198S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6198S0O0 p w inside
  · subst k
    have same : P15L6198S1O0.box = b := Option.some.inj (sourceP15L6198S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6198S1O0 p w inside
  · subst k
    have same : P15L6198S3O0.box = b := Option.some.inj (sourceP15L6198S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6198S3O0 p w inside
  · subst k
    have same : P15L6281S0O0.box = b := Option.some.inj (sourceP15L6281S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6281S0O0 p w inside
  · subst k
    have same : P15L6281S2O0.box = b := Option.some.inj (sourceP15L6281S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6281S2O0 p w inside
  · subst k
    have same : P15L6636S0O0.box = b := Option.some.inj (sourceP15L6636S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S0O0 p w inside
  · subst k
    have same : P15L6636S1O0.box = b := Option.some.inj (sourceP15L6636S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S1O0 p w inside
  · subst k
    have same : P15L6636S2O0.box = b := Option.some.inj (sourceP15L6636S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S2O0 p w inside
  · subst k
    have same : P15L6636S3O0.box = b := Option.some.inj (sourceP15L6636S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S3O0 p w inside
  · subst k
    have same : P15L6636S4O0.box = b := Option.some.inj (sourceP15L6636S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S4O0 p w inside
  · subst k
    have same : P15L6636S6O0.box = b := Option.some.inj (sourceP15L6636S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S6O0 p w inside
  · subst k
    have same : P15L6636S8O0.box = b := Option.some.inj (sourceP15L6636S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S8O0 p w inside
  · subst k
    have same : P15L6636S9O0.box = b := Option.some.inj (sourceP15L6636S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S9O0 p w inside
  · subst k
    have same : P15L6636S10O0.box = b := Option.some.inj (sourceP15L6636S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S10O0 p w inside
  · subst k
    have same : P15L6636S11O0.box = b := Option.some.inj (sourceP15L6636S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L6636S11O0 p w inside
  · subst k
    have same : P15L7404S0O0.box = b := Option.some.inj (sourceP15L7404S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0014.rowP15L7404S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0014
