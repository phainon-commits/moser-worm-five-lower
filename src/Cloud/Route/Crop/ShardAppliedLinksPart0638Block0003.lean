import Cloud.Route.Crop.AppliedLinksPart0638Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((638,2919,0,0),P638L2919S0O0.box),((638,2919,3,0),P638L2919S3O0.box),((638,2919,4,0),P638L2919S4O0.box),((638,2925,0,0),P638L2925S0O0.box),((638,2948,0,0),P638L2948S0O0.box),((638,2948,1,0),P638L2948S1O0.box),((638,2948,2,0),P638L2948S2O0.box),((638,2950,0,0),P638L2950S0O0.box),((638,2950,3,0),P638L2950S3O0.box),((638,2950,4,0),P638L2950S4O0.box),((638,2973,0,0),P638L2973S0O0.box),((638,2973,7,0),P638L2973S7O0.box),((638,2998,0,0),P638L2998S0O0.box),((638,3022,0,0),P638L3022S0O0.box),((638,3250,0,0),P638L3250S0O0.box),((638,3256,0,0),P638L3256S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP638L2919S0O0 : source (638,2919,0,0) = some P638L2919S0O0.box := by decide +kernel
theorem sourceP638L2919S3O0 : source (638,2919,3,0) = some P638L2919S3O0.box := by decide +kernel
theorem sourceP638L2919S4O0 : source (638,2919,4,0) = some P638L2919S4O0.box := by decide +kernel
theorem sourceP638L2925S0O0 : source (638,2925,0,0) = some P638L2925S0O0.box := by decide +kernel
theorem sourceP638L2948S0O0 : source (638,2948,0,0) = some P638L2948S0O0.box := by decide +kernel
theorem sourceP638L2948S1O0 : source (638,2948,1,0) = some P638L2948S1O0.box := by decide +kernel
theorem sourceP638L2948S2O0 : source (638,2948,2,0) = some P638L2948S2O0.box := by decide +kernel
theorem sourceP638L2950S0O0 : source (638,2950,0,0) = some P638L2950S0O0.box := by decide +kernel
theorem sourceP638L2950S3O0 : source (638,2950,3,0) = some P638L2950S3O0.box := by decide +kernel
theorem sourceP638L2950S4O0 : source (638,2950,4,0) = some P638L2950S4O0.box := by decide +kernel
theorem sourceP638L2973S0O0 : source (638,2973,0,0) = some P638L2973S0O0.box := by decide +kernel
theorem sourceP638L2973S7O0 : source (638,2973,7,0) = some P638L2973S7O0.box := by decide +kernel
theorem sourceP638L2998S0O0 : source (638,2998,0,0) = some P638L2998S0O0.box := by decide +kernel
theorem sourceP638L3022S0O0 : source (638,3022,0,0) = some P638L3022S0O0.box := by decide +kernel
theorem sourceP638L3250S0O0 : source (638,3250,0,0) = some P638L3250S0O0.box := by decide +kernel
theorem sourceP638L3256S0O0 : source (638,3256,0,0) = some P638L3256S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (638,2919,0,0) ∨ k = (638,2919,3,0) ∨ k = (638,2919,4,0) ∨ k = (638,2925,0,0) ∨ k = (638,2948,0,0) ∨ k = (638,2948,1,0) ∨ k = (638,2948,2,0) ∨ k = (638,2950,0,0) ∨ k = (638,2950,3,0) ∨ k = (638,2950,4,0) ∨ k = (638,2973,0,0) ∨ k = (638,2973,7,0) ∨ k = (638,2998,0,0) ∨ k = (638,3022,0,0) ∨ k = (638,3250,0,0) ∨ k = (638,3256,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0638.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P638L2919S0O0.box = b := Option.some.inj (sourceP638L2919S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2919S0O0 p w inside
  · subst k
    have same : P638L2919S3O0.box = b := Option.some.inj (sourceP638L2919S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2919S3O0 p w inside
  · subst k
    have same : P638L2919S4O0.box = b := Option.some.inj (sourceP638L2919S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2919S4O0 p w inside
  · subst k
    have same : P638L2925S0O0.box = b := Option.some.inj (sourceP638L2925S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2925S0O0 p w inside
  · subst k
    have same : P638L2948S0O0.box = b := Option.some.inj (sourceP638L2948S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2948S0O0 p w inside
  · subst k
    have same : P638L2948S1O0.box = b := Option.some.inj (sourceP638L2948S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2948S1O0 p w inside
  · subst k
    have same : P638L2948S2O0.box = b := Option.some.inj (sourceP638L2948S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2948S2O0 p w inside
  · subst k
    have same : P638L2950S0O0.box = b := Option.some.inj (sourceP638L2950S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2950S0O0 p w inside
  · subst k
    have same : P638L2950S3O0.box = b := Option.some.inj (sourceP638L2950S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2950S3O0 p w inside
  · subst k
    have same : P638L2950S4O0.box = b := Option.some.inj (sourceP638L2950S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2950S4O0 p w inside
  · subst k
    have same : P638L2973S0O0.box = b := Option.some.inj (sourceP638L2973S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2973S0O0 p w inside
  · subst k
    have same : P638L2973S7O0.box = b := Option.some.inj (sourceP638L2973S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2973S7O0 p w inside
  · subst k
    have same : P638L2998S0O0.box = b := Option.some.inj (sourceP638L2998S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L2998S0O0 p w inside
  · subst k
    have same : P638L3022S0O0.box = b := Option.some.inj (sourceP638L3022S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L3022S0O0 p w inside
  · subst k
    have same : P638L3250S0O0.box = b := Option.some.inj (sourceP638L3250S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L3250S0O0 p w inside
  · subst k
    have same : P638L3256S0O0.box = b := Option.some.inj (sourceP638L3256S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0638Block0003.rowP638L3256S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0638Block0003
