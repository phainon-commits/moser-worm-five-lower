import Cloud.Route.Crop.AppliedLinksPart0270Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7867,4,0),P270L7867S4O0.box),((270,7868,0,0),P270L7868S0O0.box),((270,7868,1,0),P270L7868S1O0.box),((270,7868,2,0),P270L7868S2O0.box),((270,7868,6,0),P270L7868S6O0.box),((270,7868,7,0),P270L7868S7O0.box),((270,7870,4,0),P270L7870S4O0.box),((270,7872,2,0),P270L7872S2O0.box),((270,7872,3,0),P270L7872S3O0.box),((270,7872,7,0),P270L7872S7O0.box),((270,7872,30,0),P270L7872S30O0.box),((270,7874,3,0),P270L7874S3O0.box),((270,7874,6,0),P270L7874S6O0.box),((270,7874,7,0),P270L7874S7O0.box),((270,7874,9,0),P270L7874S9O0.box),((270,7874,11,0),P270L7874S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7867S4O0 : source (270,7867,4,0) = some P270L7867S4O0.box := by decide +kernel
theorem sourceP270L7868S0O0 : source (270,7868,0,0) = some P270L7868S0O0.box := by decide +kernel
theorem sourceP270L7868S1O0 : source (270,7868,1,0) = some P270L7868S1O0.box := by decide +kernel
theorem sourceP270L7868S2O0 : source (270,7868,2,0) = some P270L7868S2O0.box := by decide +kernel
theorem sourceP270L7868S6O0 : source (270,7868,6,0) = some P270L7868S6O0.box := by decide +kernel
theorem sourceP270L7868S7O0 : source (270,7868,7,0) = some P270L7868S7O0.box := by decide +kernel
theorem sourceP270L7870S4O0 : source (270,7870,4,0) = some P270L7870S4O0.box := by decide +kernel
theorem sourceP270L7872S2O0 : source (270,7872,2,0) = some P270L7872S2O0.box := by decide +kernel
theorem sourceP270L7872S3O0 : source (270,7872,3,0) = some P270L7872S3O0.box := by decide +kernel
theorem sourceP270L7872S7O0 : source (270,7872,7,0) = some P270L7872S7O0.box := by decide +kernel
theorem sourceP270L7872S30O0 : source (270,7872,30,0) = some P270L7872S30O0.box := by decide +kernel
theorem sourceP270L7874S3O0 : source (270,7874,3,0) = some P270L7874S3O0.box := by decide +kernel
theorem sourceP270L7874S6O0 : source (270,7874,6,0) = some P270L7874S6O0.box := by decide +kernel
theorem sourceP270L7874S7O0 : source (270,7874,7,0) = some P270L7874S7O0.box := by decide +kernel
theorem sourceP270L7874S9O0 : source (270,7874,9,0) = some P270L7874S9O0.box := by decide +kernel
theorem sourceP270L7874S11O0 : source (270,7874,11,0) = some P270L7874S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7867,4,0) ∨ k = (270,7868,0,0) ∨ k = (270,7868,1,0) ∨ k = (270,7868,2,0) ∨ k = (270,7868,6,0) ∨ k = (270,7868,7,0) ∨ k = (270,7870,4,0) ∨ k = (270,7872,2,0) ∨ k = (270,7872,3,0) ∨ k = (270,7872,7,0) ∨ k = (270,7872,30,0) ∨ k = (270,7874,3,0) ∨ k = (270,7874,6,0) ∨ k = (270,7874,7,0) ∨ k = (270,7874,9,0) ∨ k = (270,7874,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7867S4O0.box = b := Option.some.inj (sourceP270L7867S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7867S4O0 p w inside
  · subst k
    have same : P270L7868S0O0.box = b := Option.some.inj (sourceP270L7868S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7868S0O0 p w inside
  · subst k
    have same : P270L7868S1O0.box = b := Option.some.inj (sourceP270L7868S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7868S1O0 p w inside
  · subst k
    have same : P270L7868S2O0.box = b := Option.some.inj (sourceP270L7868S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7868S2O0 p w inside
  · subst k
    have same : P270L7868S6O0.box = b := Option.some.inj (sourceP270L7868S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7868S6O0 p w inside
  · subst k
    have same : P270L7868S7O0.box = b := Option.some.inj (sourceP270L7868S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7868S7O0 p w inside
  · subst k
    have same : P270L7870S4O0.box = b := Option.some.inj (sourceP270L7870S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7870S4O0 p w inside
  · subst k
    have same : P270L7872S2O0.box = b := Option.some.inj (sourceP270L7872S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7872S2O0 p w inside
  · subst k
    have same : P270L7872S3O0.box = b := Option.some.inj (sourceP270L7872S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7872S3O0 p w inside
  · subst k
    have same : P270L7872S7O0.box = b := Option.some.inj (sourceP270L7872S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7872S7O0 p w inside
  · subst k
    have same : P270L7872S30O0.box = b := Option.some.inj (sourceP270L7872S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7872S30O0 p w inside
  · subst k
    have same : P270L7874S3O0.box = b := Option.some.inj (sourceP270L7874S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7874S3O0 p w inside
  · subst k
    have same : P270L7874S6O0.box = b := Option.some.inj (sourceP270L7874S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7874S6O0 p w inside
  · subst k
    have same : P270L7874S7O0.box = b := Option.some.inj (sourceP270L7874S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7874S7O0 p w inside
  · subst k
    have same : P270L7874S9O0.box = b := Option.some.inj (sourceP270L7874S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7874S9O0 p w inside
  · subst k
    have same : P270L7874S11O0.box = b := Option.some.inj (sourceP270L7874S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0014.rowP270L7874S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0014
