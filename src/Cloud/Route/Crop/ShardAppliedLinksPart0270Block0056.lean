import Cloud.Route.Crop.AppliedLinksPart0270Block0056
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17301,1,0),P270L17301S1O0.box),((270,17480,0,0),P270L17480S0O0.box),((270,17505,0,0),P270L17505S0O0.box),((270,17514,0,0),P270L17514S0O0.box),((270,17524,0,0),P270L17524S0O0.box),((270,17524,1,0),P270L17524S1O0.box),((270,17828,1,0),P270L17828S1O0.box),((270,17828,2,0),P270L17828S2O0.box),((270,17828,3,0),P270L17828S3O0.box),((270,17846,0,0),P270L17846S0O0.box),((270,17846,9,0),P270L17846S9O0.box),((270,17846,10,0),P270L17846S10O0.box),((270,17846,11,0),P270L17846S11O0.box),((270,17846,12,0),P270L17846S12O0.box),((270,17846,13,0),P270L17846S13O0.box),((270,17846,14,0),P270L17846S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17301S1O0 : source (270,17301,1,0) = some P270L17301S1O0.box := by decide +kernel
theorem sourceP270L17480S0O0 : source (270,17480,0,0) = some P270L17480S0O0.box := by decide +kernel
theorem sourceP270L17505S0O0 : source (270,17505,0,0) = some P270L17505S0O0.box := by decide +kernel
theorem sourceP270L17514S0O0 : source (270,17514,0,0) = some P270L17514S0O0.box := by decide +kernel
theorem sourceP270L17524S0O0 : source (270,17524,0,0) = some P270L17524S0O0.box := by decide +kernel
theorem sourceP270L17524S1O0 : source (270,17524,1,0) = some P270L17524S1O0.box := by decide +kernel
theorem sourceP270L17828S1O0 : source (270,17828,1,0) = some P270L17828S1O0.box := by decide +kernel
theorem sourceP270L17828S2O0 : source (270,17828,2,0) = some P270L17828S2O0.box := by decide +kernel
theorem sourceP270L17828S3O0 : source (270,17828,3,0) = some P270L17828S3O0.box := by decide +kernel
theorem sourceP270L17846S0O0 : source (270,17846,0,0) = some P270L17846S0O0.box := by decide +kernel
theorem sourceP270L17846S9O0 : source (270,17846,9,0) = some P270L17846S9O0.box := by decide +kernel
theorem sourceP270L17846S10O0 : source (270,17846,10,0) = some P270L17846S10O0.box := by decide +kernel
theorem sourceP270L17846S11O0 : source (270,17846,11,0) = some P270L17846S11O0.box := by decide +kernel
theorem sourceP270L17846S12O0 : source (270,17846,12,0) = some P270L17846S12O0.box := by decide +kernel
theorem sourceP270L17846S13O0 : source (270,17846,13,0) = some P270L17846S13O0.box := by decide +kernel
theorem sourceP270L17846S14O0 : source (270,17846,14,0) = some P270L17846S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17301,1,0) ∨ k = (270,17480,0,0) ∨ k = (270,17505,0,0) ∨ k = (270,17514,0,0) ∨ k = (270,17524,0,0) ∨ k = (270,17524,1,0) ∨ k = (270,17828,1,0) ∨ k = (270,17828,2,0) ∨ k = (270,17828,3,0) ∨ k = (270,17846,0,0) ∨ k = (270,17846,9,0) ∨ k = (270,17846,10,0) ∨ k = (270,17846,11,0) ∨ k = (270,17846,12,0) ∨ k = (270,17846,13,0) ∨ k = (270,17846,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17301S1O0.box = b := Option.some.inj (sourceP270L17301S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17301S1O0 p w inside
  · subst k
    have same : P270L17480S0O0.box = b := Option.some.inj (sourceP270L17480S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17480S0O0 p w inside
  · subst k
    have same : P270L17505S0O0.box = b := Option.some.inj (sourceP270L17505S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17505S0O0 p w inside
  · subst k
    have same : P270L17514S0O0.box = b := Option.some.inj (sourceP270L17514S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17514S0O0 p w inside
  · subst k
    have same : P270L17524S0O0.box = b := Option.some.inj (sourceP270L17524S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17524S0O0 p w inside
  · subst k
    have same : P270L17524S1O0.box = b := Option.some.inj (sourceP270L17524S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17524S1O0 p w inside
  · subst k
    have same : P270L17828S1O0.box = b := Option.some.inj (sourceP270L17828S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17828S1O0 p w inside
  · subst k
    have same : P270L17828S2O0.box = b := Option.some.inj (sourceP270L17828S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17828S2O0 p w inside
  · subst k
    have same : P270L17828S3O0.box = b := Option.some.inj (sourceP270L17828S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17828S3O0 p w inside
  · subst k
    have same : P270L17846S0O0.box = b := Option.some.inj (sourceP270L17846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S0O0 p w inside
  · subst k
    have same : P270L17846S9O0.box = b := Option.some.inj (sourceP270L17846S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S9O0 p w inside
  · subst k
    have same : P270L17846S10O0.box = b := Option.some.inj (sourceP270L17846S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S10O0 p w inside
  · subst k
    have same : P270L17846S11O0.box = b := Option.some.inj (sourceP270L17846S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S11O0 p w inside
  · subst k
    have same : P270L17846S12O0.box = b := Option.some.inj (sourceP270L17846S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S12O0 p w inside
  · subst k
    have same : P270L17846S13O0.box = b := Option.some.inj (sourceP270L17846S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S13O0 p w inside
  · subst k
    have same : P270L17846S14O0.box = b := Option.some.inj (sourceP270L17846S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0056.rowP270L17846S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0056
