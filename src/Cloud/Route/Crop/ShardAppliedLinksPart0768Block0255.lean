import Cloud.Route.Crop.AppliedLinksPart0768Block0255
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0255
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34632,4,0),P768L34632S4O0.box),((768,34632,6,0),P768L34632S6O0.box),((768,34632,13,0),P768L34632S13O0.box),((768,34632,15,0),P768L34632S15O0.box),((768,34633,0,0),P768L34633S0O0.box),((768,34634,0,0),P768L34634S0O0.box),((768,34634,2,0),P768L34634S2O0.box),((768,34634,7,0),P768L34634S7O0.box),((768,34636,3,0),P768L34636S3O0.box),((768,34636,12,0),P768L34636S12O0.box),((768,34638,26,0),P768L34638S26O0.box),((768,34641,9,0),P768L34641S9O0.box),((768,34641,11,0),P768L34641S11O0.box),((768,34641,23,0),P768L34641S23O0.box),((768,34643,10,0),P768L34643S10O0.box),((768,34645,9,0),P768L34645S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34632S4O0 : source (768,34632,4,0) = some P768L34632S4O0.box := by decide +kernel
theorem sourceP768L34632S6O0 : source (768,34632,6,0) = some P768L34632S6O0.box := by decide +kernel
theorem sourceP768L34632S13O0 : source (768,34632,13,0) = some P768L34632S13O0.box := by decide +kernel
theorem sourceP768L34632S15O0 : source (768,34632,15,0) = some P768L34632S15O0.box := by decide +kernel
theorem sourceP768L34633S0O0 : source (768,34633,0,0) = some P768L34633S0O0.box := by decide +kernel
theorem sourceP768L34634S0O0 : source (768,34634,0,0) = some P768L34634S0O0.box := by decide +kernel
theorem sourceP768L34634S2O0 : source (768,34634,2,0) = some P768L34634S2O0.box := by decide +kernel
theorem sourceP768L34634S7O0 : source (768,34634,7,0) = some P768L34634S7O0.box := by decide +kernel
theorem sourceP768L34636S3O0 : source (768,34636,3,0) = some P768L34636S3O0.box := by decide +kernel
theorem sourceP768L34636S12O0 : source (768,34636,12,0) = some P768L34636S12O0.box := by decide +kernel
theorem sourceP768L34638S26O0 : source (768,34638,26,0) = some P768L34638S26O0.box := by decide +kernel
theorem sourceP768L34641S9O0 : source (768,34641,9,0) = some P768L34641S9O0.box := by decide +kernel
theorem sourceP768L34641S11O0 : source (768,34641,11,0) = some P768L34641S11O0.box := by decide +kernel
theorem sourceP768L34641S23O0 : source (768,34641,23,0) = some P768L34641S23O0.box := by decide +kernel
theorem sourceP768L34643S10O0 : source (768,34643,10,0) = some P768L34643S10O0.box := by decide +kernel
theorem sourceP768L34645S9O0 : source (768,34645,9,0) = some P768L34645S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34632,4,0) ∨ k = (768,34632,6,0) ∨ k = (768,34632,13,0) ∨ k = (768,34632,15,0) ∨ k = (768,34633,0,0) ∨ k = (768,34634,0,0) ∨ k = (768,34634,2,0) ∨ k = (768,34634,7,0) ∨ k = (768,34636,3,0) ∨ k = (768,34636,12,0) ∨ k = (768,34638,26,0) ∨ k = (768,34641,9,0) ∨ k = (768,34641,11,0) ∨ k = (768,34641,23,0) ∨ k = (768,34643,10,0) ∨ k = (768,34645,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34632S4O0.box = b := Option.some.inj (sourceP768L34632S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34632S4O0 p w inside
  · subst k
    have same : P768L34632S6O0.box = b := Option.some.inj (sourceP768L34632S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34632S6O0 p w inside
  · subst k
    have same : P768L34632S13O0.box = b := Option.some.inj (sourceP768L34632S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34632S13O0 p w inside
  · subst k
    have same : P768L34632S15O0.box = b := Option.some.inj (sourceP768L34632S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34632S15O0 p w inside
  · subst k
    have same : P768L34633S0O0.box = b := Option.some.inj (sourceP768L34633S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34633S0O0 p w inside
  · subst k
    have same : P768L34634S0O0.box = b := Option.some.inj (sourceP768L34634S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34634S0O0 p w inside
  · subst k
    have same : P768L34634S2O0.box = b := Option.some.inj (sourceP768L34634S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34634S2O0 p w inside
  · subst k
    have same : P768L34634S7O0.box = b := Option.some.inj (sourceP768L34634S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34634S7O0 p w inside
  · subst k
    have same : P768L34636S3O0.box = b := Option.some.inj (sourceP768L34636S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34636S3O0 p w inside
  · subst k
    have same : P768L34636S12O0.box = b := Option.some.inj (sourceP768L34636S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34636S12O0 p w inside
  · subst k
    have same : P768L34638S26O0.box = b := Option.some.inj (sourceP768L34638S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34638S26O0 p w inside
  · subst k
    have same : P768L34641S9O0.box = b := Option.some.inj (sourceP768L34641S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34641S9O0 p w inside
  · subst k
    have same : P768L34641S11O0.box = b := Option.some.inj (sourceP768L34641S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34641S11O0 p w inside
  · subst k
    have same : P768L34641S23O0.box = b := Option.some.inj (sourceP768L34641S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34641S23O0 p w inside
  · subst k
    have same : P768L34643S10O0.box = b := Option.some.inj (sourceP768L34643S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34643S10O0 p w inside
  · subst k
    have same : P768L34645S9O0.box = b := Option.some.inj (sourceP768L34645S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0255.rowP768L34645S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0255
