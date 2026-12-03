import Cloud.Route.Crop.AppliedLinksPart0513Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,2834,1,0),P513L2834S1O0.box),((513,2834,2,0),P513L2834S2O0.box),((513,2834,3,0),P513L2834S3O0.box),((513,2846,0,0),P513L2846S0O0.box),((513,2846,1,0),P513L2846S1O0.box),((513,2847,0,0),P513L2847S0O0.box),((513,2847,2,0),P513L2847S2O0.box),((513,2847,3,0),P513L2847S3O0.box),((513,2847,4,0),P513L2847S4O0.box),((513,2887,3,0),P513L2887S3O0.box),((513,2913,1,0),P513L2913S1O0.box),((513,2919,0,0),P513L2919S0O0.box),((513,2919,1,0),P513L2919S1O0.box),((513,2927,0,0),P513L2927S0O0.box),((513,2927,2,0),P513L2927S2O0.box),((513,2972,0,0),P513L2972S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L2834S1O0 : source (513,2834,1,0) = some P513L2834S1O0.box := by decide +kernel
theorem sourceP513L2834S2O0 : source (513,2834,2,0) = some P513L2834S2O0.box := by decide +kernel
theorem sourceP513L2834S3O0 : source (513,2834,3,0) = some P513L2834S3O0.box := by decide +kernel
theorem sourceP513L2846S0O0 : source (513,2846,0,0) = some P513L2846S0O0.box := by decide +kernel
theorem sourceP513L2846S1O0 : source (513,2846,1,0) = some P513L2846S1O0.box := by decide +kernel
theorem sourceP513L2847S0O0 : source (513,2847,0,0) = some P513L2847S0O0.box := by decide +kernel
theorem sourceP513L2847S2O0 : source (513,2847,2,0) = some P513L2847S2O0.box := by decide +kernel
theorem sourceP513L2847S3O0 : source (513,2847,3,0) = some P513L2847S3O0.box := by decide +kernel
theorem sourceP513L2847S4O0 : source (513,2847,4,0) = some P513L2847S4O0.box := by decide +kernel
theorem sourceP513L2887S3O0 : source (513,2887,3,0) = some P513L2887S3O0.box := by decide +kernel
theorem sourceP513L2913S1O0 : source (513,2913,1,0) = some P513L2913S1O0.box := by decide +kernel
theorem sourceP513L2919S0O0 : source (513,2919,0,0) = some P513L2919S0O0.box := by decide +kernel
theorem sourceP513L2919S1O0 : source (513,2919,1,0) = some P513L2919S1O0.box := by decide +kernel
theorem sourceP513L2927S0O0 : source (513,2927,0,0) = some P513L2927S0O0.box := by decide +kernel
theorem sourceP513L2927S2O0 : source (513,2927,2,0) = some P513L2927S2O0.box := by decide +kernel
theorem sourceP513L2972S0O0 : source (513,2972,0,0) = some P513L2972S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,2834,1,0) ∨ k = (513,2834,2,0) ∨ k = (513,2834,3,0) ∨ k = (513,2846,0,0) ∨ k = (513,2846,1,0) ∨ k = (513,2847,0,0) ∨ k = (513,2847,2,0) ∨ k = (513,2847,3,0) ∨ k = (513,2847,4,0) ∨ k = (513,2887,3,0) ∨ k = (513,2913,1,0) ∨ k = (513,2919,0,0) ∨ k = (513,2919,1,0) ∨ k = (513,2927,0,0) ∨ k = (513,2927,2,0) ∨ k = (513,2972,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L2834S1O0.box = b := Option.some.inj (sourceP513L2834S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2834S1O0 p w inside
  · subst k
    have same : P513L2834S2O0.box = b := Option.some.inj (sourceP513L2834S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2834S2O0 p w inside
  · subst k
    have same : P513L2834S3O0.box = b := Option.some.inj (sourceP513L2834S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2834S3O0 p w inside
  · subst k
    have same : P513L2846S0O0.box = b := Option.some.inj (sourceP513L2846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2846S0O0 p w inside
  · subst k
    have same : P513L2846S1O0.box = b := Option.some.inj (sourceP513L2846S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2846S1O0 p w inside
  · subst k
    have same : P513L2847S0O0.box = b := Option.some.inj (sourceP513L2847S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2847S0O0 p w inside
  · subst k
    have same : P513L2847S2O0.box = b := Option.some.inj (sourceP513L2847S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2847S2O0 p w inside
  · subst k
    have same : P513L2847S3O0.box = b := Option.some.inj (sourceP513L2847S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2847S3O0 p w inside
  · subst k
    have same : P513L2847S4O0.box = b := Option.some.inj (sourceP513L2847S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2847S4O0 p w inside
  · subst k
    have same : P513L2887S3O0.box = b := Option.some.inj (sourceP513L2887S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2887S3O0 p w inside
  · subst k
    have same : P513L2913S1O0.box = b := Option.some.inj (sourceP513L2913S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2913S1O0 p w inside
  · subst k
    have same : P513L2919S0O0.box = b := Option.some.inj (sourceP513L2919S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2919S0O0 p w inside
  · subst k
    have same : P513L2919S1O0.box = b := Option.some.inj (sourceP513L2919S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2919S1O0 p w inside
  · subst k
    have same : P513L2927S0O0.box = b := Option.some.inj (sourceP513L2927S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2927S0O0 p w inside
  · subst k
    have same : P513L2927S2O0.box = b := Option.some.inj (sourceP513L2927S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2927S2O0 p w inside
  · subst k
    have same : P513L2972S0O0.box = b := Option.some.inj (sourceP513L2972S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0002.rowP513L2972S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0002
