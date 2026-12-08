import Cloud.Route.Crop.AppliedLinksPart0784Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,7419,3,0),P784L7419S3O0.box),((784,7426,0,0),P784L7426S0O0.box),((784,7426,2,0),P784L7426S2O0.box),((784,7426,3,0),P784L7426S3O0.box),((784,7705,0,0),P784L7705S0O0.box),((784,7705,2,0),P784L7705S2O0.box),((784,7770,4,0),P784L7770S4O0.box),((784,8096,0,0),P784L8096S0O0.box),((784,9800,0,0),P784L9800S0O0.box),((784,10005,0,0),P784L10005S0O0.box),((784,10049,0,0),P784L10049S0O0.box),((784,10098,0,0),P784L10098S0O0.box),((784,10098,1,0),P784L10098S1O0.box),((784,10098,2,0),P784L10098S2O0.box),((784,10137,1,0),P784L10137S1O0.box),((784,10242,0,0),P784L10242S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L7419S3O0 : source (784,7419,3,0) = some P784L7419S3O0.box := by decide +kernel
theorem sourceP784L7426S0O0 : source (784,7426,0,0) = some P784L7426S0O0.box := by decide +kernel
theorem sourceP784L7426S2O0 : source (784,7426,2,0) = some P784L7426S2O0.box := by decide +kernel
theorem sourceP784L7426S3O0 : source (784,7426,3,0) = some P784L7426S3O0.box := by decide +kernel
theorem sourceP784L7705S0O0 : source (784,7705,0,0) = some P784L7705S0O0.box := by decide +kernel
theorem sourceP784L7705S2O0 : source (784,7705,2,0) = some P784L7705S2O0.box := by decide +kernel
theorem sourceP784L7770S4O0 : source (784,7770,4,0) = some P784L7770S4O0.box := by decide +kernel
theorem sourceP784L8096S0O0 : source (784,8096,0,0) = some P784L8096S0O0.box := by decide +kernel
theorem sourceP784L9800S0O0 : source (784,9800,0,0) = some P784L9800S0O0.box := by decide +kernel
theorem sourceP784L10005S0O0 : source (784,10005,0,0) = some P784L10005S0O0.box := by decide +kernel
theorem sourceP784L10049S0O0 : source (784,10049,0,0) = some P784L10049S0O0.box := by decide +kernel
theorem sourceP784L10098S0O0 : source (784,10098,0,0) = some P784L10098S0O0.box := by decide +kernel
theorem sourceP784L10098S1O0 : source (784,10098,1,0) = some P784L10098S1O0.box := by decide +kernel
theorem sourceP784L10098S2O0 : source (784,10098,2,0) = some P784L10098S2O0.box := by decide +kernel
theorem sourceP784L10137S1O0 : source (784,10137,1,0) = some P784L10137S1O0.box := by decide +kernel
theorem sourceP784L10242S0O0 : source (784,10242,0,0) = some P784L10242S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,7419,3,0) ∨ k = (784,7426,0,0) ∨ k = (784,7426,2,0) ∨ k = (784,7426,3,0) ∨ k = (784,7705,0,0) ∨ k = (784,7705,2,0) ∨ k = (784,7770,4,0) ∨ k = (784,8096,0,0) ∨ k = (784,9800,0,0) ∨ k = (784,10005,0,0) ∨ k = (784,10049,0,0) ∨ k = (784,10098,0,0) ∨ k = (784,10098,1,0) ∨ k = (784,10098,2,0) ∨ k = (784,10137,1,0) ∨ k = (784,10242,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L7419S3O0.box = b := Option.some.inj (sourceP784L7419S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7419S3O0 p w inside
  · subst k
    have same : P784L7426S0O0.box = b := Option.some.inj (sourceP784L7426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7426S0O0 p w inside
  · subst k
    have same : P784L7426S2O0.box = b := Option.some.inj (sourceP784L7426S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7426S2O0 p w inside
  · subst k
    have same : P784L7426S3O0.box = b := Option.some.inj (sourceP784L7426S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7426S3O0 p w inside
  · subst k
    have same : P784L7705S0O0.box = b := Option.some.inj (sourceP784L7705S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7705S0O0 p w inside
  · subst k
    have same : P784L7705S2O0.box = b := Option.some.inj (sourceP784L7705S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7705S2O0 p w inside
  · subst k
    have same : P784L7770S4O0.box = b := Option.some.inj (sourceP784L7770S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L7770S4O0 p w inside
  · subst k
    have same : P784L8096S0O0.box = b := Option.some.inj (sourceP784L8096S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L8096S0O0 p w inside
  · subst k
    have same : P784L9800S0O0.box = b := Option.some.inj (sourceP784L9800S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L9800S0O0 p w inside
  · subst k
    have same : P784L10005S0O0.box = b := Option.some.inj (sourceP784L10005S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10005S0O0 p w inside
  · subst k
    have same : P784L10049S0O0.box = b := Option.some.inj (sourceP784L10049S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10049S0O0 p w inside
  · subst k
    have same : P784L10098S0O0.box = b := Option.some.inj (sourceP784L10098S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10098S0O0 p w inside
  · subst k
    have same : P784L10098S1O0.box = b := Option.some.inj (sourceP784L10098S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10098S1O0 p w inside
  · subst k
    have same : P784L10098S2O0.box = b := Option.some.inj (sourceP784L10098S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10098S2O0 p w inside
  · subst k
    have same : P784L10137S1O0.box = b := Option.some.inj (sourceP784L10137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10137S1O0 p w inside
  · subst k
    have same : P784L10242S0O0.box = b := Option.some.inj (sourceP784L10242S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0011.rowP784L10242S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0011
