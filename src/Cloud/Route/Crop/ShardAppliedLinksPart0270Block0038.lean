import Cloud.Route.Crop.AppliedLinksPart0270Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8697,0,0),P270L8697S0O0.box),((270,8749,0,0),P270L8749S0O0.box),((270,8813,0,0),P270L8813S0O0.box),((270,8845,0,0),P270L8845S0O0.box),((270,8853,1,0),P270L8853S1O0.box),((270,8873,4,0),P270L8873S4O0.box),((270,8942,3,0),P270L8942S3O0.box),((270,8942,6,0),P270L8942S6O0.box),((270,8963,0,0),P270L8963S0O0.box),((270,9033,2,0),P270L9033S2O0.box),((270,9034,2,0),P270L9034S2O0.box),((270,9043,0,0),P270L9043S0O0.box),((270,9068,0,0),P270L9068S0O0.box),((270,9068,8,0),P270L9068S8O0.box),((270,9068,10,0),P270L9068S10O0.box),((270,9068,11,0),P270L9068S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8697S0O0 : source (270,8697,0,0) = some P270L8697S0O0.box := by decide +kernel
theorem sourceP270L8749S0O0 : source (270,8749,0,0) = some P270L8749S0O0.box := by decide +kernel
theorem sourceP270L8813S0O0 : source (270,8813,0,0) = some P270L8813S0O0.box := by decide +kernel
theorem sourceP270L8845S0O0 : source (270,8845,0,0) = some P270L8845S0O0.box := by decide +kernel
theorem sourceP270L8853S1O0 : source (270,8853,1,0) = some P270L8853S1O0.box := by decide +kernel
theorem sourceP270L8873S4O0 : source (270,8873,4,0) = some P270L8873S4O0.box := by decide +kernel
theorem sourceP270L8942S3O0 : source (270,8942,3,0) = some P270L8942S3O0.box := by decide +kernel
theorem sourceP270L8942S6O0 : source (270,8942,6,0) = some P270L8942S6O0.box := by decide +kernel
theorem sourceP270L8963S0O0 : source (270,8963,0,0) = some P270L8963S0O0.box := by decide +kernel
theorem sourceP270L9033S2O0 : source (270,9033,2,0) = some P270L9033S2O0.box := by decide +kernel
theorem sourceP270L9034S2O0 : source (270,9034,2,0) = some P270L9034S2O0.box := by decide +kernel
theorem sourceP270L9043S0O0 : source (270,9043,0,0) = some P270L9043S0O0.box := by decide +kernel
theorem sourceP270L9068S0O0 : source (270,9068,0,0) = some P270L9068S0O0.box := by decide +kernel
theorem sourceP270L9068S8O0 : source (270,9068,8,0) = some P270L9068S8O0.box := by decide +kernel
theorem sourceP270L9068S10O0 : source (270,9068,10,0) = some P270L9068S10O0.box := by decide +kernel
theorem sourceP270L9068S11O0 : source (270,9068,11,0) = some P270L9068S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8697,0,0) ∨ k = (270,8749,0,0) ∨ k = (270,8813,0,0) ∨ k = (270,8845,0,0) ∨ k = (270,8853,1,0) ∨ k = (270,8873,4,0) ∨ k = (270,8942,3,0) ∨ k = (270,8942,6,0) ∨ k = (270,8963,0,0) ∨ k = (270,9033,2,0) ∨ k = (270,9034,2,0) ∨ k = (270,9043,0,0) ∨ k = (270,9068,0,0) ∨ k = (270,9068,8,0) ∨ k = (270,9068,10,0) ∨ k = (270,9068,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8697S0O0.box = b := Option.some.inj (sourceP270L8697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8697S0O0 p w inside
  · subst k
    have same : P270L8749S0O0.box = b := Option.some.inj (sourceP270L8749S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8749S0O0 p w inside
  · subst k
    have same : P270L8813S0O0.box = b := Option.some.inj (sourceP270L8813S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8813S0O0 p w inside
  · subst k
    have same : P270L8845S0O0.box = b := Option.some.inj (sourceP270L8845S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8845S0O0 p w inside
  · subst k
    have same : P270L8853S1O0.box = b := Option.some.inj (sourceP270L8853S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8853S1O0 p w inside
  · subst k
    have same : P270L8873S4O0.box = b := Option.some.inj (sourceP270L8873S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8873S4O0 p w inside
  · subst k
    have same : P270L8942S3O0.box = b := Option.some.inj (sourceP270L8942S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8942S3O0 p w inside
  · subst k
    have same : P270L8942S6O0.box = b := Option.some.inj (sourceP270L8942S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8942S6O0 p w inside
  · subst k
    have same : P270L8963S0O0.box = b := Option.some.inj (sourceP270L8963S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L8963S0O0 p w inside
  · subst k
    have same : P270L9033S2O0.box = b := Option.some.inj (sourceP270L9033S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9033S2O0 p w inside
  · subst k
    have same : P270L9034S2O0.box = b := Option.some.inj (sourceP270L9034S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9034S2O0 p w inside
  · subst k
    have same : P270L9043S0O0.box = b := Option.some.inj (sourceP270L9043S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9043S0O0 p w inside
  · subst k
    have same : P270L9068S0O0.box = b := Option.some.inj (sourceP270L9068S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9068S0O0 p w inside
  · subst k
    have same : P270L9068S8O0.box = b := Option.some.inj (sourceP270L9068S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9068S8O0 p w inside
  · subst k
    have same : P270L9068S10O0.box = b := Option.some.inj (sourceP270L9068S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9068S10O0 p w inside
  · subst k
    have same : P270L9068S11O0.box = b := Option.some.inj (sourceP270L9068S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0038.rowP270L9068S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0038
