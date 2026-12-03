import Cloud.Route.Crop.AppliedLinksPart0270Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,3619,0,0),P270L3619S0O0.box),((270,4175,2,0),P270L4175S2O0.box),((270,4175,3,0),P270L4175S3O0.box),((270,4448,0,0),P270L4448S0O0.box),((270,4448,1,0),P270L4448S1O0.box),((270,4462,0,0),P270L4462S0O0.box),((270,4462,1,0),P270L4462S1O0.box),((270,4492,0,0),P270L4492S0O0.box),((270,4492,1,0),P270L4492S1O0.box),((270,4492,2,0),P270L4492S2O0.box),((270,4492,3,0),P270L4492S3O0.box),((270,4761,0,0),P270L4761S0O0.box),((270,4761,1,0),P270L4761S1O0.box),((270,4761,6,0),P270L4761S6O0.box),((270,4761,7,0),P270L4761S7O0.box),((270,4761,8,0),P270L4761S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L3619S0O0 : source (270,3619,0,0) = some P270L3619S0O0.box := by decide +kernel
theorem sourceP270L4175S2O0 : source (270,4175,2,0) = some P270L4175S2O0.box := by decide +kernel
theorem sourceP270L4175S3O0 : source (270,4175,3,0) = some P270L4175S3O0.box := by decide +kernel
theorem sourceP270L4448S0O0 : source (270,4448,0,0) = some P270L4448S0O0.box := by decide +kernel
theorem sourceP270L4448S1O0 : source (270,4448,1,0) = some P270L4448S1O0.box := by decide +kernel
theorem sourceP270L4462S0O0 : source (270,4462,0,0) = some P270L4462S0O0.box := by decide +kernel
theorem sourceP270L4462S1O0 : source (270,4462,1,0) = some P270L4462S1O0.box := by decide +kernel
theorem sourceP270L4492S0O0 : source (270,4492,0,0) = some P270L4492S0O0.box := by decide +kernel
theorem sourceP270L4492S1O0 : source (270,4492,1,0) = some P270L4492S1O0.box := by decide +kernel
theorem sourceP270L4492S2O0 : source (270,4492,2,0) = some P270L4492S2O0.box := by decide +kernel
theorem sourceP270L4492S3O0 : source (270,4492,3,0) = some P270L4492S3O0.box := by decide +kernel
theorem sourceP270L4761S0O0 : source (270,4761,0,0) = some P270L4761S0O0.box := by decide +kernel
theorem sourceP270L4761S1O0 : source (270,4761,1,0) = some P270L4761S1O0.box := by decide +kernel
theorem sourceP270L4761S6O0 : source (270,4761,6,0) = some P270L4761S6O0.box := by decide +kernel
theorem sourceP270L4761S7O0 : source (270,4761,7,0) = some P270L4761S7O0.box := by decide +kernel
theorem sourceP270L4761S8O0 : source (270,4761,8,0) = some P270L4761S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,3619,0,0) ∨ k = (270,4175,2,0) ∨ k = (270,4175,3,0) ∨ k = (270,4448,0,0) ∨ k = (270,4448,1,0) ∨ k = (270,4462,0,0) ∨ k = (270,4462,1,0) ∨ k = (270,4492,0,0) ∨ k = (270,4492,1,0) ∨ k = (270,4492,2,0) ∨ k = (270,4492,3,0) ∨ k = (270,4761,0,0) ∨ k = (270,4761,1,0) ∨ k = (270,4761,6,0) ∨ k = (270,4761,7,0) ∨ k = (270,4761,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L3619S0O0.box = b := Option.some.inj (sourceP270L3619S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L3619S0O0 p w inside
  · subst k
    have same : P270L4175S2O0.box = b := Option.some.inj (sourceP270L4175S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4175S2O0 p w inside
  · subst k
    have same : P270L4175S3O0.box = b := Option.some.inj (sourceP270L4175S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4175S3O0 p w inside
  · subst k
    have same : P270L4448S0O0.box = b := Option.some.inj (sourceP270L4448S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4448S0O0 p w inside
  · subst k
    have same : P270L4448S1O0.box = b := Option.some.inj (sourceP270L4448S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4448S1O0 p w inside
  · subst k
    have same : P270L4462S0O0.box = b := Option.some.inj (sourceP270L4462S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4462S0O0 p w inside
  · subst k
    have same : P270L4462S1O0.box = b := Option.some.inj (sourceP270L4462S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4462S1O0 p w inside
  · subst k
    have same : P270L4492S0O0.box = b := Option.some.inj (sourceP270L4492S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4492S0O0 p w inside
  · subst k
    have same : P270L4492S1O0.box = b := Option.some.inj (sourceP270L4492S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4492S1O0 p w inside
  · subst k
    have same : P270L4492S2O0.box = b := Option.some.inj (sourceP270L4492S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4492S2O0 p w inside
  · subst k
    have same : P270L4492S3O0.box = b := Option.some.inj (sourceP270L4492S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4492S3O0 p w inside
  · subst k
    have same : P270L4761S0O0.box = b := Option.some.inj (sourceP270L4761S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4761S0O0 p w inside
  · subst k
    have same : P270L4761S1O0.box = b := Option.some.inj (sourceP270L4761S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4761S1O0 p w inside
  · subst k
    have same : P270L4761S6O0.box = b := Option.some.inj (sourceP270L4761S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4761S6O0 p w inside
  · subst k
    have same : P270L4761S7O0.box = b := Option.some.inj (sourceP270L4761S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4761S7O0 p w inside
  · subst k
    have same : P270L4761S8O0.box = b := Option.some.inj (sourceP270L4761S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0004.rowP270L4761S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0004
